#!/usr/bin/env python3
"""Check schema-3 fixtures and summarize instance-packed GKR validation."""
import argparse
import json
from pathlib import Path
import statistics


def median_ms(row, phase="core_reduction"):
    return row["result"]["timings"]["summary"][phase]["wall_median_ms"]


def analyze(directory):
    rows = json.loads((directory / "results.json").read_text())
    assert all(r["schema"] == 3 and r["threads"] == 1 and r["result"]["verified"] for r in rows)
    lines = ["Instance-packed GKR validation", "", f"Verified cases: {len(rows)}",
             "Instant wall time; each case retains samples, median and range after one warmup.",
             "One thread, one guest CPU, native release build. Host interference remains possible.",
             "Proving timings exclude verification and terminal-oracle authentication.", ""]
    fixtures = {}
    for row in rows:
        if row["mode"].endswith("keccak"):
            key = row["case"]["count"], row["seed"]
            assert fixtures.setdefault(key, row["result"]["fixture_hash"]) == row["result"]["fixture_hash"]

    padding = {(r["case"]["bits"], r["case"]["count"], r["case"]["united"]): r
               for r in rows if r["mode"] == "padding" and "y_log" not in r["case"] and "united" in r["case"]}
    lines += ["Three components versus one united component", "",
              "bits/part  instances  blocks  split_ms  united_ms  united/split"]
    pairs = []
    for bits in sorted({key[0] for key in padding}):
        ratios = []
        for count in sorted({key[1] for key in padding if key[0] == bits}):
            split, united = (padding[bits, count, u] for u in (False, True))
            for field in ("fixture_hash", "live_input_bits", "logical_input_bits", "and_positions_per_instance"):
                assert split["result"][field] == united["result"][field], field
            s, u = median_ms(split), median_ms(united)
            ratios.append(u / s)
            lines.append(f"{bits:9d} {count:10d} {split['result']['instance_blocks']:7d} {s:9.3f} {u:10.3f} {u/s:13.3f}")
            pairs.append(dict(bits=bits, count=count, split_ms=s, united_ms=u, ratio=u/s))
        lines += [f"United/split at {bits} bits: median={statistics.median(ratios):.3f}, range={min(ratios):.3f}..{max(ratios):.3f}", ""]

    lines += ["Fixed live data with larger padding domains", "",
              "instances y_log z_log blocks core_ms"]
    forced = [r for r in rows if r["mode"] == "padding" and "y_log" in r["case"]]
    for row in sorted(forced, key=lambda r: (r["result"]["component_log"], r["result"]["instance_log"])):
        r = row["result"]
        lines.append(f"{r['live_instances']:9d} {r['instance_log']:5d} {r['component_log']:5d} {r['instance_blocks']:6d} {median_ms(row):8.3f}")

    lines += ["", "Keccak-f[1600], all 25 output lanes; LeanVM depth 24", "",
              "live  RCS_core_ms  stable_core_ms  experimental_core_ms  RCS/experimental"]
    keccak = {(r["case"]["count"], r["mode"]): r for r in rows
              if r["mode"].endswith("keccak") and r["case"].get("depth", 24) == 24}
    for count in sorted({key[0] for key in keccak}):
        modes = ("rcs-keccak", "lean-stable-keccak", "lean-experimental-keccak")
        if all((count, mode) in keccak for mode in modes):
            t = [median_ms(keccak[count, mode]) for mode in modes]
            lines.append(f"{count:4d} {t[0]:12.3f} {t[1]:15.3f} {t[2]:21.3f} {t[0]/t[2]:17.3f}")
    lines += ["", "Keccak circuit sizes and phases", ""]
    for row in sorted((r for r in rows if r["mode"].endswith("keccak") and r["case"]["count"] == 512),
                      key=lambda r: (r["mode"], r["case"].get("depth", 24))):
        r = row["result"]
        s = r["timings"]["summary"]
        lines.append(f"{row['mode']} depth={r.get('depth', r.get('layers'))}: "
                     f"AND positions/instance={r['and_positions_per_instance']}, "
                     f"prepare={s['prepare_witness']['wall_median_ms']:.3f} ms, "
                     f"core={s['core_reduction']['wall_median_ms']:.3f} ms, "
                     f"verify+auth={s['verify_and_authenticate']['wall_median_ms']:.3f} ms, "
                     f"proof={r['proof_bytes']} bytes")

    product = {(r["case"]["count"], r["mode"]): r for r in rows
               if r["mode"].endswith("product") and not r["case"].get("active_count_tree", False)}
    if product:
        lines += ["", "Product GKR, two active trees; upstream count tree is identity", "",
                  "instances  RCS_ms  stable_ms  experimental_ms"]
    for count in sorted({key[0] for key in product}):
        modes = ("rcs-product", "lean-stable-product", "lean-experimental-product")
        if all((count, mode) in product for mode in modes):
            t = [median_ms(product[count, mode], "clone_prepare_and_core") for mode in modes]
            lines.append(f"{count:9d} {t[0]:8.3f} {t[1]:10.3f} {t[2]:16.3f}")
    lines += ["", "Scope", "",
              "Boolean work uses ceil(n/512) blocks. Crossing a block boundary adds a block;",
              "crossing a logical power of two adds sumcheck rounds without materializing its zero suffix.",
              "RCS and LeanVM use the same packing and heavy arithmetic kernels.",
              "Both Keccak circuits have 24 layers and 38400 product positions.",
              "RCS uses affine A/B/C views of a shared value pool; LeanVM uses fixed state shifts.",
              "RCS includes both affine boundary reductions; their final slices are directly authenticated.",
              "These are oracle reductions; PCS, RCS selection, permutation and jagged glue are excluded.",
              "Product timings include clone/preparation. They exclude tuple fingerprints and public boundaries."]
    report = "\n".join(lines) + "\n"
    (directory / "report.txt").write_text(report)
    (directory / "analysis.json").write_text(json.dumps(dict(padding_pairs=pairs), indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    analyze(parser.parse_args().directory)
