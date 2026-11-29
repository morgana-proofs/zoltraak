#!/usr/bin/env python3
"""Run paired, single-thread Keccak reductions; keep every sample and its provenance."""

import argparse
import csv
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess


ROOT = Path(__file__).resolve().parents[2]


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def command(*args):
    return subprocess.run(args, cwd=ROOT, check=True, text=True, capture_output=True).stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "target/release/keccak-layout")
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--cpu", type=int, default=2)
    parser.add_argument("--repeats", type=int, default=9)
    parser.add_argument("--depth", type=int, default=24)
    parser.add_argument("--counts", type=int, nargs="+", default=[1, 2, 3, 8, 9, 10, 11, 16, 32, 64, 128, 256, 511, 512, 513, 768, 1024, 1536, 4096])
    parser.add_argument("--profile", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        parser.error("output directory must be empty; preserve prior measurements")
    if args.cpu not in os.sched_getaffinity(0):
        parser.error("requested CPU is outside the allowed affinity set")
    if args.repeats < 3 or any(n < 1 for n in args.counts):
        parser.error("use at least three repetitions and positive counts")

    sources = list((ROOT / "experiments/keccak_layout/src").rglob("*.rs"))
    sources += list((ROOT / "experiments/keccak_layout/tests").rglob("*.rs"))
    sources += [Path(__file__).resolve(), ROOT / "experiments/keccak_layout/Cargo.toml", ROOT / "experiments/keccak_layout/Cargo.lock", ROOT / "experiments/keccak_layout/DESIGN.txt", ROOT / "examples/validation/profile.rs", ROOT / "src/prover/gkr/clmul.rs"]
    cargo_metadata = json.loads(command("cargo", "metadata", "--manifest-path", "experiments/keccak_layout/Cargo.toml", "--format-version", "1", "--locked", "--offline"))
    donor = next(p for p in cargo_metadata["packages"] if p["name"] == "experimental_keccak_gkr")
    donor_root = Path(donor["manifest_path"]).parents[3]
    donor_sources = []
    for name in ["experimental_prover/keccak_gkr", "experimental_prover/primitives", "experimental_prover/pcs", "experimental_prover/parallel", "verifier", "keccak256", "fiat_shamir_prover", "allocator"]:
        donor_sources += list((donor_root / "crates" / name / "src").rglob("*.rs"))
        donor_sources.append(donor_root / "crates" / name / "Cargo.toml")
    cpuinfo = Path("/proc/cpuinfo").read_text().split("\n\n")[0]
    metadata = {
        "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "platform": platform.platform(),
        "cpuinfo": cpuinfo,
        "affinity_before_pinning": sorted(os.sched_getaffinity(0)),
        "pinned_cpu": args.cpu,
        "load_before": os.getloadavg(),
        "rustc": command("rustc", "-Vv"),
        "cargo": command("cargo", "-V"),
        "build_flags": os.environ.get("RUSTFLAGS", "not supplied to runner; inspect build command"),
        "binary": str(binary),
        "binary_sha256": sha256(binary),
        "donor_source": donor["source"],
        "donor_head": donor["source"].rsplit("#", 1)[1],
        "donor_checkout": str(donor_root),
        "donor_source_sha256": {str(p.relative_to(donor_root)): sha256(p) for p in sorted(set(donor_sources))},
        "source_sha256": {str(p.relative_to(ROOT)): sha256(p) for p in sorted(set(sources))},
        "depth": args.depth,
        "counts": args.counts,
        "repeats": args.repeats,
        "commands": [],
    }
    (output / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    rows = []
    for n in args.counts:
        cmd = ["taskset", "-c", str(args.cpu), str(binary), "--count", str(n), "--depth", str(args.depth), "--repeats", str(args.repeats)]
        if args.profile:
            cmd.append("--profile")
        metadata["commands"].append(cmd)
        completed = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
        (output / f"n{n}.json").write_text(completed.stdout)
        (output / f"n{n}.stderr").write_text(completed.stderr)
        completed.check_returncode()
        data = json.loads(completed.stdout)
        row = {"count": n, "logical_instances": data["logical_instances"], "reference_depth": args.depth, "flat_over_leanvm": data["flat_over_leanvm"]}
        for backend in ["flat", "leanvm"]:
            item = data[backend]
            assert item["verified"] and len(item["samples"]) == args.repeats
            for phase, value in item["medians"].items():
                row[f"{backend}_{phase}"] = value
            totals = [s["total_ms"] for s in item["samples"]]
            row[f"{backend}_min_ms"] = min(totals)
            row[f"{backend}_max_ms"] = max(totals)
            row[f"{backend}_total_mad_ms"] = statistics.median(abs(t - item["medians"]["total_ms"]) for t in totals)
            row[f"{backend}_us_per_instance"] = 1000 * item["medians"]["total_ms"] / n
            row[f"{backend}_proof_bytes"] = item["proof_bytes"]
        rows.append(row)
        with (output / "summary.csv").open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
        print(f"n={n:5d} flat={row['flat_total_ms']:.3f}ms leanvm={row['leanvm_total_ms']:.3f}ms ratio={row['flat_over_leanvm']:.3f}", flush=True)
    assert metadata["binary_sha256"] == sha256(binary), "binary changed during measurements"
    for path, expected in metadata["source_sha256"].items():
        assert sha256(ROOT / path) == expected, f"source changed during measurements: {path}"
    for path, expected in metadata["donor_source_sha256"].items():
        assert sha256(donor_root / path) == expected, f"dependency source changed during measurements: {path}"
    metadata["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    metadata["load_after"] = os.getloadavg()
    (output / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")


if __name__ == "__main__":
    main()
