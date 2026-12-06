"""Replay the published reference computations against the fixed task inputs."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / "Tasks" / "Data"


def run(script, *args, cwd=ROOT):
    subprocess.run([sys.executable, "-B", str(HERE / script), *map(str, args)],
                   cwd=cwd, check=True)


def orders():
    with TemporaryDirectory(prefix="five-point-orders-") as folder:
        run("export_order_candidates.py", cwd=folder)
        actual = json.loads((Path(folder) / "order_candidates.json").read_text(encoding="utf-8"))
    expected = json.loads((DATA / "order_keys.json").read_text(encoding="utf-8"))
    if sorted(actual) != sorted(expected):
        raise SystemExit("The enumeration disagrees with the fixed candidate table.")
    print(f"PASS fixed candidate table: {len(expected)} ranks")


def gram():
    run("verify_gram_semantic.py", cwd=DATA)
    run("review_sos.py", "--verify", DATA / "sos_witnesses.json")


def riesz():
    run("exact_riesz.py", "--verify", DATA / "riesz_cells.json")


def endpoints():
    run("exact_endpoints.py", "--verify", DATA / "riesz_endpoints.json")


def main():
    checks = {"orders": orders, "gram": gram, "riesz": riesz, "endpoints": endpoints}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("check", choices=(*checks, "all"))
    command = parser.parse_args().check
    for check in checks.values() if command == "all" else [checks[command]]:
        check()


if __name__ == "__main__":
    main()
