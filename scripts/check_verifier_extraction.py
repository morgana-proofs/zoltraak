#!/usr/bin/env python3
"""Compare the extracted Lean verifier with Rust on real proof bytes."""
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / "lean_model"


def check(directory):
    subprocess.run(
        ["cargo", "test", "--locked", "--release", "--test", "tiled",
         "extraction::export_cross_language_cases", "--", "--ignored", "--exact"],
        cwd=ROOT, check=True, env={**os.environ, "RCS_EXTRACTION_CASES": str(directory)},
    )
    subprocess.run(["lake", "build", "verify-extracted"], cwd=MODEL, check=True)
    total = 0
    for case in sorted(directory.iterdir()):
        artifact = case / "verifier.json"
        with artifact.open("wb") as out:
            subprocess.run(["cargo", "run", "--locked", "--quiet", "--no-default-features",
                            "--example", "extract_verifier", "--", case / "program.json",
                            case / "statement.json", case / "header.json"],
                           cwd=ROOT, check=True, stdout=out)
        proofs = sorted(case.glob("*.bin"))
        result = subprocess.run(["lake", "env", MODEL / ".lake/build/bin/verify-extracted",
                                 artifact, *proofs], cwd=MODEL, text=True, stdout=subprocess.PIPE)
        expected = [f"{'accepted' if p.name.startswith('accept-') else 'rejected'} {p}"
                    for p in proofs]
        if result.stdout.splitlines() != expected or result.returncode != int(
            any(p.name.startswith("reject-") for p in proofs)
        ):
            raise RuntimeError(f"{case.name}: expected {expected}, got {result.stdout!r} "
                               f"(exit {result.returncode})")
        print(f"{case.name}: {len(proofs)} decisions agree", flush=True)
        total += len(proofs)
    print(f"Rust and Lean agreed on all {total} proofs.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="rcs-verifier-") as tmp:
        check(Path(tmp))
