"""Check the three proof modules with the pinned Lean release and audit their axioms."""

import argparse
import hashlib
import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parent
PROOFS = ROOT / "lean"
MODULES = ("SevenCell", "Projections", "Repair")
ALLOWED_AXIOMS = {"propext", "Quot.sound"}
AXIOM_LINE = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
)


def lean(executable, *args):
    result = subprocess.run(
        [executable, *args], cwd=PROOFS, encoding="utf-8",
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise SystemExit(result.stdout or f"Lean exited with status {result.returncode}")
    return result.stdout.strip()


def verify(executable):
    pin = (PROOFS / "lean-toolchain").read_text(encoding="utf-8").strip()
    version = lean(executable, "--short-version")
    if pin != "leanprover/lean4:v" + version:
        raise SystemExit(f"Expected {pin}, found version {version}")
    report = [lean(executable, "--version"), "Commit " + lean(executable, "--githash")]
    total = 0
    for name in MODULES:
        file = PROOFS / (name + ".lean")
        source = file.read_text(encoding="utf-8")
        namespace = re.search(r"^namespace (\w+)$", source, re.MULTILINE).group(1)
        names = re.findall(r"^theorem (\w+)", source, re.MULTILINE)
        expected = {namespace + "." + n for n in names}
        output = lean(executable, "-DwarningAsError=true", file.name)
        audited = set()
        for line in output.splitlines():
            match = AXIOM_LINE.fullmatch(line)
            if not match:
                raise SystemExit(f"Unexpected Lean output for {file.name}: {line}")
            audited.add(match[1])
            axioms = set(match[2].split(", ")) if match[2] else set()
            if axioms - ALLOWED_AXIOMS:
                raise SystemExit(f"Additional axioms in {match[1]}: {sorted(axioms - ALLOWED_AXIOMS)}")
        if audited != expected:
            raise SystemExit(f"Axiom report differs from public declarations in {file.name}: {audited ^ expected}")
        report += ["", f"{file.name}   SHA-256 {hashlib.sha256(file.read_bytes()).hexdigest()}", output]
        total += len(audited)
    report += ["", f"PASS. Checked {len(MODULES)} sources and audited {total} public theorems."]
    return "\n".join(report) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable on PATH or absolute path")
    parser.add_argument("--output", type=Path, help="Save a copy of the successful transcript")
    args = parser.parse_args()
    try:
        transcript = verify(args.lean)
    except FileNotFoundError as e:
        parser.exit(1, str(e) + "\n")
    if args.output:
        args.output.write_bytes(transcript.encode("utf-8"))
    print(transcript, end="")
