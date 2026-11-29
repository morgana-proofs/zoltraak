#!/usr/bin/env python3
"""Run one native benchmark process at a time; keep raw samples in .local/."""
import argparse
import csv
import datetime
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]


def cases(suite, repeats):
    result = []

    def add(mode, count, **kwargs):
        result.append(dict(mode=mode, count=count, repeats=repeats, **kwargs))

    if suite in ("padding", "boolean", "all"):
        for bits in (256, 4096):
            for count in (1, 17, 255, 256, 257, 511, 512, 513, 1023, 1024, 1025, 2048, 2049):
                for united in (False, True):
                    add("padding", count, bits=bits, components=3, united=united)
        for y_log, z_log in ((10, 2), (11, 2), (13, 2), (10, 3), (10, 5)):
            add("padding", 513, bits=4096, components=3, y_log=y_log, z_log=z_log)
    if suite in ("keccak", "boolean", "all"):
        for count in (3, 512, 513):
            add("rcs-keccak", count, components=1)
            add("lean-stable-keccak", count, depth=24)
            add("lean-experimental-keccak", count, depth=24)
        # Default LeanVM segment depth is a second, explicitly different layout.
        for mode in ("lean-stable-keccak", "lean-experimental-keccak"):
            add(mode, 512, depth=12)
    if suite in ("product", "all"):
        for count in (15, 16, 17, 31, 32, 33, 63, 64, 65):
            for mode in ("rcs-product", "lean-stable-product", "lean-experimental-product"):
                add(mode, count, bits=1024, components=3)
        for mode in ("lean-stable-product", "lean-experimental-product"):
            add(mode, 64, bits=1024, components=3, active_count_tree=True)
    if suite == "smoke":
        for mode in ("padding", "rcs-keccak", "lean-stable-keccak", "lean-experimental-keccak",
                     "rcs-product", "lean-stable-product", "lean-experimental-product"):
            add(mode, 3, bits=256)
    return result


def summarize(directory, rows):
    records = []
    for row in rows:
        r = row["result"]
        for phase, values in r["timings"]["summary"].items():
            records.append(dict(mode=row["mode"], phase=phase,
                count=r["live_instances"], components=r["components"] if "components" in r else 1,
                united=r.get("united", False), bits=row["case"].get("bits", ""),
                y_log=r.get("instance_log", ""), z_log=r.get("component_log", ""),
                depth=r.get("depth", ""), **values,
                active_count_tree=r.get("active_count_tree", False),
                proof_bytes=r["proof_bytes"]))
    if records:
        with (directory / "summary.csv").open("w", newline="") as f:
            writer = csv.DictWriter(f, list(records[0]))
            writer.writeheader(); writer.writerows(records)
    # The two upstream implementations must agree on the protocol, not just speed.
    hashes = {}
    for row in rows:
        if row["mode"].startswith("lean-"):
            case = {k: v for k, v in row["case"].items() if k != "mode"}
            family = "keccak" if row["mode"].endswith("keccak") else "product"
            key = family, json.dumps(case, sort_keys=True)
            old = hashes.setdefault(key, row["result"]["proof_hash"])
            assert old == row["result"]["proof_hash"], "stable/experimental proof mismatch"
    (directory / "results.json").write_text(json.dumps(rows, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", choices=("all", "smoke", "boolean", "padding", "keccak", "product"), default="all")
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--cpu", type=int, default=2)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    assert args.cpu in os.sched_getaffinity(0)
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    directory = args.output or ROOT / ".local" / "validation" / f"{stamp}-{args.suite}"
    directory.mkdir(parents=True, exist_ok=True)
    binary = ROOT / "target" / "release" / "examples" / "validate"
    metadata = dict(suite=args.suite, repeats=args.repeats, cpu=args.cpu,
        binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
        rustflags="-C target-cpu=native", allocator="LeanVM allocator::Jemalloc (dirty_decay_ms=-1, THP=always)",
        started_utc=stamp, cpu_info=Path("/proc/cpuinfo").read_text(),
        load_before=Path("/proc/loadavg").read_text(),
        command=" ".join(os.sys.argv),
        note="Single thread and guest CPU affinity; VM host interference remains possible.")
    (directory / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    tasks = cases(args.suite, args.repeats)
    # Reproducible interleaving avoids measuring all small or all split cases first.
    random.Random(57).shuffle(tasks)
    rows = []
    started = time.monotonic()
    print(f"output={directory} cases={len(tasks)} cpu={args.cpu}", flush=True)
    for index, case in enumerate(tasks):
        command = ["taskset", "-c", str(args.cpu), str(binary), case["mode"]]
        for key, value in case.items():
            if key == "mode": continue
            if isinstance(value, bool):
                if value: command.append("--" + key.replace("_", "-"))
            else: command.extend(("--" + key.replace("_", "-"), str(value)))
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        (directory / f"{index:03d}.stderr").write_text(result.stderr)
        if result.returncode:
            raise RuntimeError(f"{command}: {result.stderr}")
        row = json.loads(result.stdout); row["case"] = case
        assert row["schema"] == 3 and row["threads"] == 1 and row["native_build"] and row["result"]["verified"]
        rows.append(row)
        with (directory / "raw.jsonl").open("a") as f: f.write(json.dumps(row) + "\n")
        summary = row["result"]["timings"]["summary"]
        name = "core_reduction" if "core_reduction" in summary else "clone_prepare_and_core"
        value = summary[name]
        print(f"{index+1}/{len(tasks)} {case}: median={value['wall_median_ms']:.3f} ms range=[{value['wall_min_ms']:.3f}, {value['wall_max_ms']:.3f}] ms", flush=True)
    summarize(directory, rows)
    metadata.update(elapsed_seconds=time.monotonic()-started, load_after=Path("/proc/loadavg").read_text())
    (directory / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(f"finished {directory} in {metadata['elapsed_seconds']:.1f}s", flush=True)


if __name__ == "__main__": main()
