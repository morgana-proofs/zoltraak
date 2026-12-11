#!/usr/bin/env python3
"""Compare a Lean verifier with Rust on real proof bytes."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / "lean_model"


def check(directory, standalone=False):
    env = {**os.environ, "RCS_EXTRACTION_CASES": str(directory)}
    if standalone:
        env["RCS_STANDALONE_FOLD_CASES"] = "1"
    subprocess.run(
        ["cargo", "test", "--locked", "--release", "--test", "tiled",
         "extraction::export_cross_language_cases", "--", "--ignored", "--exact"],
        cwd=ROOT, check=True, env=env,
    )
    executable = "verify-tiled" if standalone else "verify-extracted"
    subprocess.run(["lake", "build", executable], cwd=MODEL, check=True)
    total = 0
    for case in sorted(directory.iterdir()):
        inputs = [case / name for name in ("program.json", "statement.json", "header.json")]
        if not standalone:
            artifact = case / "verifier.json"
            with artifact.open("wb") as out:
                subprocess.run(["cargo", "run", "--locked", "--quiet", "--no-default-features",
                                "--example", "extract_verifier", "--", *inputs],
                               cwd=ROOT, check=True, stdout=out)
            inputs = [artifact]
        proofs = sorted(case.glob("*.bin"))
        result = subprocess.run([MODEL / ".lake/build/bin" / executable, *inputs, *proofs],
                                cwd=MODEL, text=True, stdout=subprocess.PIPE)
        expected = [f"{'accepted' if p.name.startswith('accept-') else 'rejected'} {p}"
                    for p in proofs]
        if result.stdout.splitlines() != expected or result.returncode != int(
            any(p.name.startswith("reject-") for p in proofs)
        ):
            raise RuntimeError(f"{case.name}: expected {expected}, got {result.stdout!r} "
                               f"(exit {result.returncode})")
        print(f"{case.name}: {len(proofs)} decisions agree", flush=True)
        total += len(proofs)
    print(f"Rust and Lean agreed on all {total} proofs.", flush=True)
    if standalone:
        subprocess.run(["lake", "build", "check-fold-fixture"], cwd=MODEL, check=True)
        subprocess.run([MODEL / ".lake/build/bin/check-fold-fixture", directory / "xmss"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--standalone", action="store_true",
                        help="run the standalone protocol directly on the Rust public inputs")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="rcs-verifier-") as tmp:
        check(Path(tmp), args.standalone)
