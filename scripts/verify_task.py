"""Build and validate a registered proof or statement using its Lean type."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
LIB = "FivePointMonotone.Verification.TaskAudit"


def run(args):
    subprocess.run(args, cwd=ROOT, check=True)


def lean_file(lines):
    with tempfile.TemporaryDirectory(prefix="five-point-task-") as folder:
        source = Path(folder)/"Check.lean"
        source.write_text("\n".join(lines)+"\n",encoding="utf-8")
        run(["lake","env","lean",str(source)])


def prepare(batch_number):
    index=json.loads((ROOT/"Tasks/index.json").read_text(encoding="utf-8"))
    selected=index if batch_number is None else [
        entry for entry in index if entry["id"]==f"B02-{batch_number:02d}"]
    if not selected:
        raise SystemExit("Unknown B02 batch.")
    paths=[]
    for entry in selected:
        path=ROOT/"Tasks"/entry["path"]
        if hashlib.sha256(path.read_bytes()).hexdigest()!=entry["sha256"]:
            raise SystemExit(f"Certificate data disagree with the reviewed inventory: {entry['id']}")
        paths.append(path)
    run(["lake","build","replay"])
    binary=ROOT/".lake/build/bin/replay"
    if binary.with_suffix(".exe").exists():
        binary=binary.with_suffix(".exe")
    for path in paths:
        print(path.name,flush=True)
        run([str(binary),str(path)])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task",nargs="?")
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument("--statement",action="store_true",help="validate the fixed proposition before a proof is submitted")
    modes.add_argument("--show",action="store_true")
    modes.add_argument("--data",action="store_true",help="replay the fixed B02 data")
    modes.add_argument("--all-statements",action="store_true")
    modes.add_argument("--submitted-since",metavar="BASE",help="audit registered solutions changed since a Git baseline")
    parser.add_argument("--batch",type=int,help="with B02 --data, replay just this batch number")
    args=parser.parse_args()
    if args.batch is not None and not (args.data and args.task=="B02"):
        parser.error("--batch requires B02 --data")
    rows=json.loads((ROOT/"Tasks/registry.json").read_text(encoding="utf-8"))["tasks"]
    by_id={t["id"]:t for t in rows}
    if len(by_id)!=len(rows):
        raise SystemExit("Duplicate task IDs in the registry.")
    if args.submitted_since:
        if args.task:
            parser.error("--submitted-since takes no task ID")
        diff=subprocess.check_output(["git","diff","--name-only","-z",
                                      args.submitted_since,"HEAD","--"],cwd=ROOT)
        changed=set(diff.decode("utf-8").split("\0"))
        selected=[row["id"] for row in rows if row["solution"] in changed]
        for identifier in selected:
            run([sys.executable,str(Path(__file__).resolve()),identifier])
        print(f"Checked {len(selected)} changed task deliveries.")
        return
    if args.all_statements:
        if args.task:
            parser.error("--all-statements takes no task ID")
        tasks=rows
    else:
        if args.task not in by_id:
            parser.error("a known task ID is required")
        tasks=[by_id[args.task]]
    for task in tasks:
        for field in ("statement","module","delivery","solutionModule"):
            if not NAME.fullmatch(task[field]):
                raise SystemExit(f"{task['id']}: invalid Lean identifier in {field}")
    if args.show:
        print(json.dumps(tasks[0],ensure_ascii=True,indent=2))
    elif args.data:
        if tasks[0]["id"]!="B02":
            parser.error("--data takes the B02 task ID")
        prepare(args.batch)
    elif args.statement or args.all_statements:
        modules=sorted({t["module"] for t in tasks})
        run(["lake","build",*("+"+m for m in modules)])
        lean_file([*(f"import {m}" for m in modules),
                   *(f"example : Prop := {t['statement']}" for t in tasks)])
        print(f"Checked {len(tasks)} registered Lean propositions.")
    else:
        task=tasks[0]
        solution=ROOT/task["solution"]
        if not solution.is_file():
            raise SystemExit(f"Expected a proof in {task['solution']}. Use --statement to check the proposition.")
        run(["lake","build","+"+task["module"],"+"+task["solutionModule"],"+"+LIB])
        lean_file([f"import {LIB}",f"import {task['module']}",f"import {task['solutionModule']}",
                   f"#audit_task {task['delivery']} : {task['statement']}"])

if __name__=="__main__":
    main()

