#!/usr/bin/env python3
"""Compare the compiled RCS XMSS leaf and recursive root with two stock leanVM revisions."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = "https://github.com/leanEthereum/leanVM.git"
REVISIONS = {
    "website": "2af6d8f490ec198bed25d87948c89bd896b87832",
    "latest": "5e77be1c5fc2d4dbade2092993260b10bae593ae",
}
RECORD_SIZE = 32 + 32 + 1556


def build(work, repo, offline, jobs):
    env = dict(os.environ, RUSTFLAGS="-C target-cpu=native")
    env["RUSTUP_TOOLCHAIN"] = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    args = ["cargo", "build", "--release", "--locked", "-j", str(jobs)]
    if offline:
        args.append("--offline")
    rcs_target = work / "rcs-target"
    codegen = ["cargo", "xtask", "codegen"]
    if offline:
        codegen.append("--offline")
    subprocess.run(codegen, cwd=ROOT, env=env, check=True)
    subprocess.run(args + ["--features", "bench", "--example", "aggregate_scale"],
                   cwd=ROOT, env=dict(env, CARGO_TARGET_DIR=str(rcs_target)), check=True)
    bins = {"rcs": rcs_target / "release/examples/aggregate_scale"}
    for label, rev in REVISIONS.items():
        src = work / label
        subprocess.run(["git", "clone", "--quiet", "--no-checkout", str(repo), src], check=True)
        subprocess.run(["git", "checkout", "--quiet", "--detach", rev], cwd=src, check=True)
        example = src / "bench/examples/rcs_xmss_scale.rs"
        example.parent.mkdir(exist_ok=True)
        shutil.copyfile(ROOT / "scripts/leanvm/xmss_scale.rs", example)
        target = work / (label + "-target")
        subprocess.run(args + ["-p", "leanvm-bench", "--example", "rcs_xmss_scale"],
                       cwd=src, env=dict(env, CARGO_TARGET_DIR=str(target),
                                         RUSTC_WRAPPER=str(src / "scripts/tier-rustc")), check=True)
        bins[label] = target / "release/examples/rcs_xmss_scale"
    return bins


def campaign(output, bins, records, leaf, fanout, workers, repeats):
    cpus = sorted(os.sched_getaffinity(0))[:workers]
    if len(cpus) != workers:
        raise ValueError("not enough available CPUs for the requested worker count")
    mask = ",".join(map(str, cpus))
    stages = output / "children"
    stages.mkdir()
    log = output / "run.log"
    def run(label, mode):
        cmd = ["taskset", "-c", mask, str(bins[label]), mode, str(workers), "0", str(leaf),
               str(fanout), str(stages / label), str(records)]
        with log.open("ab") as out:
            result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=out)
            out.write(result.stdout)
        if result.returncode:
            raise RuntimeError(f"{label} {mode} exited {result.returncode}. See {log}")
        if mode == "measure":
            return json.loads(result.stdout.splitlines()[-1])

    if not records.exists():
        print(f"Generating {leaf * fanout:,} signers using the website revision", flush=True)
        run("website", "export")
    if records.stat().st_size % RECORD_SIZE or records.stat().st_size < leaf * fanout * RECORD_SIZE:
        raise ValueError("signer file must contain complete one-layer records for all leaves")
    with records.open("rb") as stream:
        signer_digest = hashlib.sha256(stream.read(leaf * fanout * RECORD_SIZE)).hexdigest()
    labels = ["rcs", *REVISIONS]
    for label in labels:
        print(f"Staging and verifying {fanout} distinct {label} leaves", flush=True)
        run(label, "stage")
    rows = {label: [] for label in labels}
    with (output / "samples.jsonl").open("w") as raw:
        for i in range(repeats):
            # Rotate first position; never time two provers concurrently.
            for label in labels[i % len(labels):] + labels[:i % len(labels)]:
                print(f"Measuring {label}, pass {i+1}/{repeats}", flush=True)
                row = run(label, "measure")
                if (row["threads"], row["leaf_rows"], row["root_rows"], row["leaf_log_inv_rate"], row["root_log_inv_rate"]) != (workers, leaf, leaf * fanout, 2, 1):
                    raise ValueError(f"{label} reported a different workload")
                if any(not math.isfinite(row[k]) or row[k] <= 0 for k in ("leaf_ms", "root_ms")):
                    raise ValueError(f"{label} returned an invalid timing")
                row.update(backend=label, repeat=i+1)
                rows[label].append(row)
                raw.write(json.dumps(row)+"\n")
                raw.flush()
    meta = dict(revisions=REVISIONS, signer_sha256=signer_digest, workers=workers, cpus=cpus,
                binary_sha256={name: hashlib.sha256(binary.read_bytes()).hexdigest() for name, binary in bins.items()},
                repeats=repeats, signatures_per_leaf=leaf, children=fanout, log_inv_rates=[2, 1],
                rustc=subprocess.check_output(["rustc", "-V"], cwd=ROOT, text=True).strip(),
                rcs_donor=tomllib.loads((ROOT / "Cargo.toml").read_text())["dependencies"]["donor"]["rev"])
    (output / "metadata.json").write_text(json.dumps(meta, indent=2)+"\n")
    summary = [f"{workers} pinned workers, {leaf:,} signatures per leaf, {fanout} leaves, {repeats} measured passes.",
               "", "| Prover | Leaf (s) | Root (s) | One leaf + root (s) | Leaf bytes | Root bytes |",
               "|---|---:|---:|---:|---:|---:|"]
    for label in labels:
        group = rows[label]
        def median(key):
            return statistics.median(r[key] for r in group)
        leaf_s, root_s = median("leaf_ms") / 1000, median("root_ms") / 1000
        summary.append(f"| {label} | {leaf_s:.3f} | {root_s:.3f} | {leaf_s + root_s:.3f} | {median('leaf_bytes'):,.0f} | {median('root_bytes'):,.0f} |")
    summary.extend(["", "RCS phase medians in milliseconds", "",
                    "| Stage | Witness | Packing | Proof |", "|---|---:|---:|---:|"])
    for stage, keys in [("Leaf", ("leaf_prepare_ms", "leaf_pack_ms", "leaf_prove_ms")),
                        ("Root", ("prepare_ms", "root_pack_ms", "root_prove_ms"))]:
        times = [statistics.median(r[k] for r in rows["rcs"]) for k in keys]
        summary.append(f"| {stage} | " + " | ".join(f"{t:.1f}" for t in times) + " |")
    table = "\n".join(summary)+"\n"
    (output / "summary.md").write_text(table)
    print(table)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", required=True, type=Path)
    p.add_argument("--leanvm-repo", help="local clone with both upstream revisions, or a Git URL")
    p.add_argument("--signer-records", type=Path, help="existing upstream one-layer signer records")
    p.add_argument("--leaf-size", type=int, default=1300)
    p.add_argument("--fanout", type=int, default=16)
    p.add_argument("--threads", type=int, default=16)
    p.add_argument("--repeats", type=int, default=5)
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument("--offline", action="store_true", help="use a local clone and cached Cargo dependencies")
    args = p.parse_args()
    if args.leaf_size < 2 or not 2 <= args.fanout <= 16 or min(args.jobs, args.threads, args.repeats) < 1:
        p.error("invalid tree, worker count or repeats")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        p.error("--output must be empty")
    local = ROOT / "leanVM"
    has_sources = local.is_dir() and all(
        subprocess.run(["git", "-C", local, "cat-file", "-e", rev + "^{commit}"],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
        for rev in REVISIONS.values()
    )
    repo = args.leanvm_repo or (local if has_sources else UPSTREAM)
    if args.offline and not Path(repo).is_dir():
        p.error("--offline requires a local LeanVM checkout")
    records = args.signer_records.resolve() if args.signer_records else out / "signers.bin"
    if args.signer_records and not records.is_file():
        p.error("--signer-records must exist")
    with tempfile.TemporaryDirectory(prefix="rcs-xmss-") as build_dir:
        bins = build(Path(build_dir), repo, args.offline, args.jobs)
        campaign(out, bins, records, args.leaf_size, args.fanout, args.threads, args.repeats)


if __name__ == "__main__":
    main()
