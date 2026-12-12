"""Repeat the published experiments in a temporary directory and compare results."""

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent
SCRIPTS = ("seven_cell_raid.py", "seven_cell_triple.js", "seven_cell_rebuild.js")


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def run(command, directory):
    subprocess.run(command, cwd=directory, stdout=subprocess.DEVNULL, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timings-output", type=Path, help="Save the CPU samples in a new JSON file")
    args = parser.parse_args()
    if args.timings_output and args.timings_output.exists():
        parser.error("The requested timing output file already exists.")
    inputs = ROOT / "experiments"
    if not inputs.is_dir():
        inputs = ROOT.parent
    node = shutil.which("node")
    if not node:
        parser.exit(1, "Node.js is required.\n")
    with tempfile.TemporaryDirectory(prefix="seven-cell-") as tmp:
        scratch = Path(tmp)
        for script in SCRIPTS:
            shutil.copyfile(inputs / script, scratch / script)
        run([sys.executable, SCRIPTS[0], "--output", "seven_cell_raid_results.json"], scratch)
        run([node, SCRIPTS[1]], scratch)
        for label in ("raid", "triple"):
            filename = f"seven_cell_{label}_results.json"
            if load(scratch / filename) != load(inputs / filename):
                raise SystemExit(f"FAIL: recomputed {filename} differs from the archived result")
            print(f"PASS. All fields match {filename}.")
        filename = "seven_cell_rebuild_results.json"
        run([node, SCRIPTS[2], filename], scratch)
        actual = load(scratch / filename)
        expected = load(inputs / filename)
        machine_dependent = {"node", "cpu", "os", "samples", "median"}
        def fixed(result):
            return {k: v for k, v in result.items() if k not in machine_dependent}
        if fixed(actual) != fixed(expected):
            raise SystemExit("FAIL: CPU benchmark correctness or workload fields differ")
        print(f"PASS. {actual['verified_rebuilds_per_method']:,} checked repairs per method, "
              f"checksum {actual['checksum']}.")
        print(f"{actual['node']} / {actual['cpu']} / {actual['os']}")
        print(f"Median ns per three-column repair: seven-cell {actual['median']['compiled']:.3f}, "
              f"lookup {actual['median']['tabulated']:.3f}.")
        if args.timings_output:
            with args.timings_output.open("xb") as out:
                out.write((scratch / filename).read_bytes())


if __name__ == "__main__":
    main()
