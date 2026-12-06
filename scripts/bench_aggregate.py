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
    ("leaf_ms", "Leaf"),
    ("prepare_ms", "Root witness prep"),
    ("root_ms", "Root total"),
)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def build(source, target, output, args, env):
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
                    "mean_s": statistics.mean(seconds),
                    "stdev_s": statistics.stdev(seconds) if len(seconds) > 1 else None,
                }
            yield group


def report(summary):
    lines = [
        "| Branch | Workers | " + " | ".join(label + " (s)" for _, label in METRICS) + " |",
        "|---|---:|" + "---:|" * len(METRICS),
    ]
    for group in summary:
        fields = [group["branch"], str(group["threads"])]
        for key, _ in METRICS:
            values = group[key.removesuffix("_ms")]
            deviation = values["stdev_s"]
            mean = values["mean_s"]
            fields.append(f"{mean:.3f} ± {deviation:.3f}" if deviation is not None else f"{mean:.3f}")
        lines.append("| " + " | ".join(fields) + " |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="empty directory for logs and results")
    parser.add_argument("--baseline", default="master", help="local Git ref to compare")
    parser.add_argument("--fixtures", type=int, default=10)
    parser.add_argument("--threads", type=int, nargs="+", default=[1, 8])
    parser.add_argument("--leaf-size", type=int, default=1400)
    parser.add_argument("--fanout", type=int, default=16)
    parser.add_argument("--first-offset", type=int, default=51)
    parser.add_argument("--jobs", type=int, help="Cargo build concurrency")
    parser.add_argument("--offline", action="store_true", help="build using Cargo's local cache")
    args = parser.parse_args()
    cpus = sorted(os.sched_getaffinity(0))
    if (
        args.fixtures < 1 or args.leaf_size < 2 or args.fanout < 2 or args.first_offset < 0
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
    target = (ROOT / env.get("CARGO_TARGET_DIR", "target")).resolve()
    masks = {threads: cpus[:threads] for threads in args.threads}
    metadata = {
        "baseline_commit": master,
        "working_tree_head": git("rev-parse", "HEAD"),
        "working_tree_status": git("status", "--short"),
        "fixtures": args.fixtures,
        "leaf_size": args.leaf_size,
        "fanout": args.fanout,
        "first_offset": args.first_offset,
        "cpu_masks": masks,
        "rustflags": env["RUSTFLAGS"],
        "rustc": subprocess.check_output(["rustc", "-Vv"], text=True),
        "driver_sha256": digest(ROOT / "examples" / f"{EXAMPLE}.rs"),
    }
    with tempfile.TemporaryDirectory(prefix="aggregate-compare-") as temp:
        work = Path(temp)
        binaries = {name: work / name for name in ("master", "current")}
        baseline = work / "baseline"
        baseline.mkdir()
        archive = work / "baseline.tar"
        subprocess.run(["git", "archive", "--output", str(archive), master], cwd=ROOT, check=True)
        subprocess.run(["tar", "-xf", str(archive), "-C", str(baseline)], check=True)
        shutil.copyfile(ROOT / "examples" / f"{EXAMPLE}.rs", baseline / "examples" / f"{EXAMPLE}.rs")

        for name, source in (("master", baseline), ("current", ROOT)):
            print(f"Building {name}", flush=True)
            build(source, target, binaries[name], args, env)
        metadata["binaries_sha256"] = {name: digest(path) for name, path in binaries.items()}
        (output / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")

        def run(name, mode, threads, offset, cache, log_name):
            cmd = [
                "taskset", "-c", ",".join(map(str, masks[threads])),
                str(binaries[name]), mode, str(threads), str(offset),
                str(args.leaf_size), str(args.fanout), str(cache),
            ]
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
                    order = configs if fixture % 2 == 0 else reversed(configs)
                    for name, threads in order:
                        print(f"Fixture {fixture + 1}/{args.fixtures}: {name}, {threads} workers", flush=True)
                        log_name = f"{fixture}-{name}-{threads}"
                        row = json.loads(run(name, "measure", threads, offset, cache, log_name))
                        if (row["offset"], row["threads"]) != (offset, threads):
                            raise RuntimeError(f"benchmark returned the wrong configuration for {log_name}")
                        if any(not math.isfinite(row[key]) or row[key] < 0 for key, _ in METRICS):
                            raise RuntimeError(f"invalid timing for {log_name}")
                        row.update(branch=name, fixture=fixture)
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
