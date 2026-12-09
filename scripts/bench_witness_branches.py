#!/usr/bin/env python3
"""Compare recursive XMSS leaf and root timings on this tree and local master."""

import argparse
import hashlib
import json
import math
import os
import random
import shutil
import statistics
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = "aggregate_scale"
METRICS = (
    ("leaf_prepare_ms", "Leaf witness"),
    ("leaf_pack_ms", "Leaf packing"),
    ("leaf_prove_ms", "Leaf proof"),
    ("leaf_ms", "Leaf total"),
    ("prepare_ms", "Root witness"),
    ("root_pack_ms", "Root packing"),
    ("root_prove_ms", "Root proof"),
    ("root_ms", "Root total"),
)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def build(source, target, output, args, env):
    codegen = source / "xtask" / "Cargo.toml"
    if codegen.is_file():
        cmd = ["cargo", "xtask", "codegen"]
        if args.offline:
            cmd.append("--offline")
        subprocess.run(cmd, cwd=source, env=env, check=True)
    cmd = [
        "cargo", "build", "--release", "--locked", "--features", "bench",
        "--example", EXAMPLE, "--target-dir", str(target),
    ]
    if args.offline:
        cmd.append("--offline")
    if args.jobs is not None:
        cmd.extend(["--jobs", str(args.jobs)])
    subprocess.run(cmd, cwd=source, env=env, check=True)
    shutil.copy2(target / "release" / "examples" / EXAMPLE, output)


def summarize(samples, threads):
    for label in ("master", "current"):
        for workers in threads:
            rows = [row for row in samples if (row["branch"], row["threads"]) == (label, workers)]
            group = {"branch": label, "threads": workers, "samples": len(rows)}
            for key, _ in METRICS:
                seconds = [row[key] / 1000 for row in rows]
                group[key.removesuffix("_ms")] = {
                    "median_s": statistics.median(seconds),
                    "mean_s": statistics.mean(seconds),
                    "stdev_s": statistics.stdev(seconds) if len(seconds) > 1 else None,
                }
            yield group


def report(summary):
    lines = [
        "Median wall time in seconds.",
        "",
        "| Branch | Workers | Samples | " + " | ".join(label for _, label in METRICS) + " |",
        "|---|---:|---:|" + "---:|" * len(METRICS),
    ]
    for group in summary:
        fields = [group["branch"], str(group["threads"]), str(group["samples"])]
        for key, _ in METRICS:
            values = group[key.removesuffix("_ms")]
            fields.append(f"{values['median_s']:.3f}")
        lines.append("| " + " | ".join(fields) + " |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="empty directory for logs and results")
    parser.add_argument("--baseline", default="master", help="local Git ref to compare")
    parser.add_argument("--fixtures", type=int, help="distinct fixture sets (default 10 synthetic or 1 from a file)")
    parser.add_argument("--repeats", type=int, default=1, help="paired measurements on each staged fixture set")
    parser.add_argument("--signer-records", type=Path, help="binary records, each public key + message + XMSS signature")
    parser.add_argument("--cooldown-ms", type=int, default=0, help="pause before timing each warmed leaf or root")
    parser.add_argument("--threads", type=int, nargs="+", default=[1, 8])
    parser.add_argument("--leaf-size", type=int, default=1300)
    parser.add_argument("--fanout", type=int, default=16)
    parser.add_argument("--first-offset", type=int, help="first record (default 51 synthetic or 0 from a file)")
    parser.add_argument("--jobs", type=int, help="Cargo build concurrency")
    parser.add_argument("--offline", action="store_true", help="build using Cargo's local cache")
    args = parser.parse_args()
    if args.signer_records is not None:
        args.signer_records = args.signer_records.resolve()
        if not args.signer_records.is_file():
            parser.error("--signer-records must be an existing file")
    if args.fixtures is None:
        args.fixtures = 1 if args.signer_records else 10
    if args.first_offset is None:
        args.first_offset = 0 if args.signer_records else 51
    cpus = sorted(os.sched_getaffinity(0))
    if (
        min(args.fixtures, args.repeats) < 1 or args.leaf_size < 2 or args.fanout < 2
        or args.first_offset < 0 or args.cooldown_ms < 0
        or (args.jobs is not None and args.jobs < 1)
        or len(set(args.threads)) != len(args.threads)
        or any(n < 1 or n > len(cpus) for n in args.threads)
    ):
        parser.error(f"expected valid dimensions and distinct worker counts within {len(cpus)} available CPUs")

    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        parser.error("--output must be empty")

    master = git("rev-parse", "--verify", f"{args.baseline}^{{commit}}")
    env = os.environ.copy()
    env.setdefault("RUSTFLAGS", "-C target-cpu=native")
    env["RCS_BENCH_COOLDOWN_MS"] = str(args.cooldown_ms)
    build_parent = env.get("CARGO_TARGET_DIR")
    if build_parent:
        build_parent = (ROOT / build_parent).resolve()
        build_parent.mkdir(parents=True, exist_ok=True)
    masks = {threads: cpus[:threads] for threads in args.threads}
    metadata = {
        "baseline_commit": master,
        "working_tree_head": git("rev-parse", "HEAD"),
        "working_tree_status": git("status", "--short"),
        "fixtures": args.fixtures,
        "repeats": args.repeats,
        "cooldown_ms": args.cooldown_ms,
        "signer_records_sha256": digest(args.signer_records) if args.signer_records else None,
        "leaf_size": args.leaf_size,
        "fanout": args.fanout,
        "first_offset": args.first_offset,
        "cpu_masks": masks,
        "rustflags": env["RUSTFLAGS"],
        "rustc": subprocess.check_output(["rustc", "-Vv"], text=True),
        "driver_sha256": digest(ROOT / "examples" / EXAMPLE / "harness.rs"),
    }
    with tempfile.TemporaryDirectory(prefix="aggregate-compare-", dir=build_parent) as temp:
        work = Path(temp)
        binaries = {name: work / name for name in ("master", "current")}
        baseline = work / "baseline"
        baseline.mkdir()
        archive = work / "baseline.tar"
        subprocess.run(["git", "archive", "--output", str(archive), master], cwd=ROOT, check=True)
        subprocess.run(["tar", "-xf", str(archive), "-C", str(baseline)], check=True)
        for name, source in (("master", baseline), ("current", ROOT)):
            print(f"Building {name}", flush=True)
            build(source, work / f"target-{name}", binaries[name], args, env)
        metadata["binaries_sha256"] = {name: digest(path) for name, path in binaries.items()}
        (output / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")

        def run(name, mode, threads, offset, cache, log_name):
            cmd = [
                "taskset", "-c", ",".join(map(str, masks[threads])),
                str(binaries[name]), mode, str(threads), str(offset),
                str(args.leaf_size), str(args.fanout), str(cache),
            ]
            if args.signer_records is not None:
                cmd.append(str(args.signer_records))
            log_path = output / f"{log_name}.stderr"
            with log_path.open("w") as log:
                try:
                    return subprocess.check_output(cmd, cwd=ROOT, text=True, stderr=log)
                except subprocess.CalledProcessError as error:
                    raise RuntimeError(f"{log_name} failed; see {log_path}") from error

        configs = [(name, n) for n in args.threads for name in binaries]
        random.Random(57).shuffle(configs)
        samples = []
        stride = args.leaf_size * args.fanout
        with (output / "samples.jsonl").open("w") as raw:
            for fixture in range(args.fixtures):
                offset = args.first_offset + fixture * stride
                print(f"Fixture {fixture + 1}/{args.fixtures}: preparing child proofs", flush=True)
                with tempfile.TemporaryDirectory(dir=work, prefix="fixture-") as cache:
                    run("master", "stage", max(args.threads), offset, cache, f"{fixture}-stage")
                    paired = []
                    for repeat in range(args.repeats):
                        order = configs if (fixture + repeat) % 2 == 0 else reversed(configs)
                        for name, threads in order:
                            print(f"Fixture {fixture + 1}/{args.fixtures}, repeat {repeat + 1}: {name}, {threads} workers", flush=True)
                            log_name = f"{fixture}-{repeat}-{name}-{threads}"
                            row = json.loads(run(name, "measure", threads, offset, cache, log_name))
                            if (row["offset"], row["threads"]) != (offset, threads):
                                raise RuntimeError(f"benchmark returned the wrong configuration for {log_name}")
                            if any(not math.isfinite(row[key]) or row[key] < 0 for key, _ in METRICS):
                                raise RuntimeError(f"invalid timing for {log_name}")
                            row.update(branch=name, fixture=fixture, repeat=repeat)
                            raw.write(json.dumps(row) + "\n")
                            raw.flush()
                            paired.append(row)
                    for key in ("leaf_id", "root_id"):
                        if len({row[key] for row in paired}) != 1:
                            raise RuntimeError(f"{key} differs across configurations for fixture {fixture}")
                    samples.extend(paired)

    summary = list(summarize(samples, args.threads))
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    table = report(summary)
    (output / "summary.md").write_text(table)
    print(table, end="")


if __name__ == "__main__":
    main()
