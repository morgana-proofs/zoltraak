#!/usr/bin/env python3
"""Compare full RCS and experimental LeanVM XMSS proving on matched fixtures."""

import argparse
import csv
import datetime
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
import statistics
import subprocess
import sys
import time
import tomllib


ROOT = Path(__file__).resolve().parents[1]


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def command_output(command):
    return subprocess.check_output(command, cwd=ROOT, text=True).strip()


def measurement(row):
    if row["backend"] == "rcs":
        data = row["layout"]
        verify_ms = data["verification_once_ms"]
    else:
        data = row["stats"]
        verify_ms = row["verification_once_ms"]
    return data, verify_ms


def summarize(rows, counts, threads):
    result = []
    for count in counts:
        for workers in threads:
            entry = {"count": count, "threads": workers}
            for backend in ("rcs", "leanvm"):
                selected = [r for r in rows if r["count"] == count
                            and r["threads"] == workers and r["backend"] == backend]
                medians = [statistics.median(s["total_ms"] for s in r["samples"])
                           for r in selected]
                entry[backend] = {
                    "mean_fixture_median_ms": statistics.mean(medians),
                    "median_fixture_median_ms": statistics.median(medians),
                    "fixture_medians_ms": {str(r["fixture_offset"]): m
                                           for r, m in zip(selected, medians)},
                    "fixture_min_ms": min(medians),
                    "fixture_max_ms": max(medians),
                    "fixture_stdev_ms": statistics.stdev(medians),
                    "median_verify_ms": statistics.median(measurement(r)[1] for r in selected),
                    "proof_bytes": sorted({measurement(r)[0]["proof_bytes"] for r in selected}),
                    "signatures_per_second": 1000 * count / statistics.mean(medians),
                }
            entry["rcs_speedup"] = (entry["leanvm"]["mean_fixture_median_ms"]
                                    / entry["rcs"]["mean_fixture_median_ms"])
            result.append(entry)
    for entry in result:
        for backend in ("rcs", "leanvm"):
            serial = next(r for r in result if r["count"] == entry["count"] and r["threads"] == 1)
            entry[backend]["speedup_from_one_thread"] = (
                serial[backend]["mean_fixture_median_ms"]
                / entry[backend]["mean_fixture_median_ms"])
            ratios = [serial[backend]["fixture_medians_ms"][key] / value
                      for key, value in entry[backend]["fixture_medians_ms"].items()]
            entry[backend]["mean_paired_fixture_scaling"] = statistics.mean(ratios)
            entry[backend]["median_paired_fixture_scaling"] = statistics.median(ratios)
    return result


def write_csv(path, summary):
    with path.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["signatures", "threads", "rcs_ms", "leanvm_ms", "rcs_speedup",
                         "rcs_scaling", "leanvm_scaling"])
        for row in summary:
            writer.writerow([row["count"], row["threads"],
                             row["rcs"]["mean_fixture_median_ms"],
                             row["leanvm"]["mean_fixture_median_ms"], row["rcs_speedup"],
                             row["rcs"]["speedup_from_one_thread"],
                             row["leanvm"]["speedup_from_one_thread"]])


def cpu_list(cpus):
    if cpus == list(range(cpus[0], cpus[-1] + 1)):
        return str(cpus[0]) if len(cpus) == 1 else f"{cpus[0]}-{cpus[-1]}"
    return ",".join(map(str, cpus))


def report_text(summary, metadata):
    lines = [
        f"RCS v{metadata['rcs_protocol_version']} versus experimental LeanVM XMSS",
        "=====================================",
        "",
        "Full witness generation/execution plus proof, in milliseconds.",
        "Each cell is the mean across fixture medians; compilation, fixture",
        "creation, final proof serialization and verification are excluded.",
        "",
        "signatures threads   RCS ms   LeanVM ms   RCS speedup   RCS scaling   LeanVM scaling",
    ]
    for row in summary:
        rcs, lean = row["rcs"], row["leanvm"]
        lines.append(f'{row["count"]:10d} {row["threads"]:7d} '
                     f'{rcs["mean_fixture_median_ms"]:8.2f} '
                     f'{lean["mean_fixture_median_ms"]:11.2f} '
                     f'{row["rcs_speedup"]:12.2f}x '
                     f'{rcs["speedup_from_one_thread"]:12.2f}x '
                     f'{lean["speedup_from_one_thread"]:15.2f}x')
    lines += [
        "",
        "RCS speedup = LeanVM time / RCS time. Scaling uses the same backend",
        "and signature count at one thread as its baseline.",
        "",
        "Verification medians and proof-size ranges (single-thread verification):",
        "signatures   RCS verify ms   LeanVM verify ms   RCS proof bytes   LeanVM proof bytes",
    ]
    for row in summary:
        if row["threads"] == 1:
            rcs, lean = row["rcs"], row["leanvm"]
            def size(values):
                return f"{values[0]}-{values[-1]}"
            lines.append(f'{row["count"]:10d} {rcs["median_verify_ms"]:15.2f} '
                         f'{lean["median_verify_ms"]:18.2f} '
                         f'{size(rcs["proof_bytes"]):>17} {size(lean["proof_bytes"]):>20}')
    masks = "; ".join(f"pool {n}: CPUs {cpu_list(cpus)}"
                      for n, cpus in metadata["cpu_masks"].items())
    lines += [
        "",
        "Method",
        "------",
        f'Fixture offsets: {metadata["fixture_offsets"]}.',
        f'One warmup and {metadata["repeats"]} measured proofs per fixture/backend/thread count.',
        "Pairs run sequentially in a shuffled order; each configuration has balanced",
        "backend order across fixtures. There are no concurrent benchmark processes.",
        "The warmup proof is fully verified. Every timed proof must be byte-identical",
        "to it. Each backend's proof hashes also match across all thread counts.",
        "Both backends have identical hashes of public keys, messages and private",
        "signatures. All input claims are distinct, so LeanVM cannot deduplicate them.",
        "The fixtures alter the last path sibling of the one-layer known-answer",
        "signatures and recompute the public root. Signing is not benchmarked.",
        "",
        "RCS uses one callable Keccak-f component with a committed round-12 midpoint.",
        "Both backends use one native release binary, LeanVM Jemalloc, 125-bit",
        "security parameters and log_inv_rate=1. LeanVM uses ExperimentalProver",
        "and OutputClaims::All. RCS includes solve, commitment, GKR, the common",
        "quadratic layer, tiling and the mixed WHIR opening. LeanVM includes hints,",
        "guest execution and its complete aggregation proof.",
        "",
        f'Affinity policy: {metadata["affinity"]}. Eligible CPU masks: {masks}.',
        "Worker counts include the dispatcher.",
        f'Machine: {metadata["machine"]}.',
        "Guest CPU affinity does not identify host physical cores or exclude host",
        "interference. Multithread scaling is specific to this VM and workload.",
        "Independent fixtures vary Fiat-Shamir grinding searches; rerunning a fixed",
        "fixture repeats its nonces. Raw per-fixture results retain that variation.",
        "All clocks are std::time::Instant; primary runs have tracing disabled.",
        "",
        "Reproduction",
        "------------",
        "cargo xtask codegen --offline",
        f"RUSTFLAGS='-C target-cpu=native' cargo build --release --offline --locked --features {metadata['features']} --example xmss -j 2",
        metadata["command"],
        "",
        f'Donor revision: {metadata["donor_revision"]}.',
        f'Frozen binary SHA256: {metadata["binary_sha256"]}.',
        f'Raw JSON, commands, machine and source metadata: {metadata["output"]}',
        "",
    ]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "target/release/examples/xmss")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--source-root", type=Path, default=ROOT)
    parser.add_argument("--build-features", default="leanvm-comparison,profile-verifier")
    parser.add_argument("--counts", type=int, nargs="+", default=[16, 32, 64])
    parser.add_argument("--threads", type=int, nargs="+", default=[1, 8])
    parser.add_argument("--fixture-offsets", type=int, nargs="+")
    parser.add_argument("--fixtures", type=int, default=30)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--first-cpu", type=int, default=2)
    parser.add_argument("--affinity", choices=("none", "compact"), default="none")
    args = parser.parse_args()
    if args.fixture_offsets is None:
        args.fixture_offsets = list(range(0, args.fixtures * 17, 17))
    assert args.repeats > 0 and 1 in args.threads
    assert all(n > 0 for n in args.counts + args.threads)
    assert all(n >= 0 for n in args.fixture_offsets)
    assert len(set(args.counts)) == len(args.counts)
    assert len(set(args.threads)) == len(args.threads)
    assert len(set(args.fixture_offsets)) == len(args.fixture_offsets)
    assert len(args.fixture_offsets) % 2 == 0, "Use an even number of fixtures for balanced order."
    allowed = os.sched_getaffinity(0)
    cpu_masks = {t: (list(range(args.first_cpu, args.first_cpu + t))
                     if args.affinity == "compact" else sorted(allowed)) for t in args.threads}
    assert all(set(cpus) <= allowed for cpus in cpu_masks.values())
    args.output.mkdir(parents=True, exist_ok=True)
    assert not any(args.output.iterdir()), "Choose an empty output directory."
    frozen = args.output / "xmss-bench"
    shutil.copy2(args.binary, frozen)
    source_root = args.source_root.resolve()
    source_files = [*source_root.joinpath("src").rglob("*.rs"),
                    *source_root.joinpath("examples").rglob("*.rs"),
                    *source_root.joinpath("witness", "src").rglob("*.rs"),
                    source_root / "witness" / "Cargo.toml",
                    source_root / "Cargo.toml", source_root / "Cargo.lock"]
    metadata = {
        "command": "python3 " + " ".join(sys.argv),
        "output": str(args.output.resolve()),
        "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "binary_sha256": sha256(frozen),
        "source_root": str(source_root),
        "source_sha256": {str(p.relative_to(source_root)): sha256(p) for p in sorted(source_files)},
        "benchmark_script_sha256": sha256(Path(__file__).resolve()),
        "counts": args.counts, "threads": args.threads, "fixture_offsets": args.fixture_offsets,
        "repeats": args.repeats, "cpu_masks": cpu_masks, "affinity": args.affinity,
        "allowed_cpus": sorted(allowed), "clock": "std::time::Instant",
        "rustflags": "-C target-cpu=native", "features": args.build_features,
        "allocator": "LeanVM Jemalloc", "security_bits": 125, "log_inv_rate": 1,
        "donor_revision": tomllib.loads((source_root / "Cargo.toml").read_text())["dependencies"]["donor"]["rev"],
        "xmss_scheme": "xmss_1_layer",
        "rustc": command_output(["rustc", "-Vv"]),
        "head": command_output(["git", "rev-parse", "HEAD"]),
        "git_status": command_output(["git", "status", "--short"]),
        "lscpu": command_output(["lscpu"]),
        "cpuinfo": Path("/proc/cpuinfo").read_text(),
        "load_before": Path("/proc/loadavg").read_text().strip(),
    }
    model = next(line.split(":", 1)[1].strip() for line in metadata["cpuinfo"].splitlines()
                 if line.startswith("model name"))
    hypervisor = next((line.split(":", 1)[1].strip() for line in metadata["lscpu"].splitlines()
                       if line.startswith("Hypervisor vendor:")), "none reported")
    metadata["machine"] = f"{model}; {os.cpu_count()} guest CPUs; hypervisor {hypervisor}"
    write_json(args.output / "metadata.json", metadata)
    pairs = [(ni, ti, fi, n, t, offset)
             for ni, n in enumerate(args.counts)
             for ti, t in enumerate(args.threads)
             for fi, offset in enumerate(args.fixture_offsets)]
    random.Random(57).shuffle(pairs)
    rows, fixtures, proofs = [], {}, {}
    started = time.monotonic()
    for ni, ti, fi, count, workers, offset in pairs:
        backends = ("rcs", "leanvm") if (ni + ti + fi) % 2 == 0 else ("leanvm", "rcs")
        cpus = ",".join(map(str, cpu_masks[workers]))
        for backend in backends:
            name = f"n{count}-t{workers}-f{offset}-{backend}"
            prefix = ["taskset", "-c", cpus] if args.affinity == "compact" else []
            command = [*prefix, str(frozen.resolve()), "--backend", backend,
                       "--count", str(count), "--threads", str(workers),
                       "--fixture-offset", str(offset), "--repeats", str(args.repeats)]
            print(f"{len(rows)+1}/{2*len(pairs)} start {name}", flush=True)
            load = Path("/proc/loadavg").read_text().strip()
            wall = time.monotonic()
            proc = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
            stderr_path = args.output / f"{name}.stderr"
            stderr_path.write_text(proc.stderr)
            if proc.returncode:
                raise RuntimeError(f"{name} exited {proc.returncode}. See {stderr_path}")
            row = json.loads(proc.stdout)
            assert row["backend"] == backend and row["count"] == count
            assert row["threads"] == workers and row["fixture_offset"] == offset
            assert row["allocator"] == metadata["allocator"] and not row["profile"]
            assert row["security_bits"] == 125 and row["log_inv_rate"] == 1
            version_key = f"{backend}_protocol_version"
            assert row["protocol_version"] == metadata.setdefault(version_key, row["protocol_version"])
            if backend == "rcs":
                assert row["layout"]["keccak_instances"] == 100 * count
            assert len(row["samples"]) == args.repeats
            data, _ = measurement(row)
            assert data["verified"]
            fixture = row["fixture_hash"]
            assert fixtures.setdefault((count, offset), fixture) == fixture
            identity = (data["proof_hash"], data["proof_bytes"])
            assert proofs.setdefault((backend, count, offset), identity) == identity, "thread-dependent proof"
            row["benchmark"] = {"command": command, "cpus": cpu_masks[workers],
                                "process_wall_seconds": time.monotonic() - wall,
                                "load_before": load,
                                "load_after": Path("/proc/loadavg").read_text().strip()}
            write_json(args.output / f"{name}.json", row)
            rows.append(row)
            write_json(args.output / "results.json", rows)
            median = statistics.median(s["total_ms"] for s in row["samples"])
            print(f"  {median:.3f} ms; verified", flush=True)
    summary = summarize(rows, args.counts, args.threads)
    write_json(args.output / "summary.json", summary)
    write_csv(args.output / "summary.csv", summary)
    metadata.update({"elapsed_seconds": time.monotonic() - started,
                     "load_after": Path("/proc/loadavg").read_text().strip(),
                     "processes": len(rows), "unique_verified_proofs": len(proofs),
                     "timed_proofs": len(rows) * args.repeats,
                     "cross_thread_proof_hashes_match": True,
                     "cross_backend_fixture_hashes_match": True})
    write_json(args.output / "metadata.json", metadata)
    report = report_text(summary, metadata)
    (args.output / "report.txt").write_text(report)
    if args.report:
        args.report.write_text(report)
    print(report, flush=True)


if __name__ == "__main__":
    main()
