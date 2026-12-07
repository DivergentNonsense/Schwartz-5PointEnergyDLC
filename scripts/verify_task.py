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
SOLUTION_IMPORT = re.compile(r"^\s*(?:(?:public|meta|all)\s+)*import\s+(?:all\s+)?(FivePointMonotone\.Solutions\.[A-Za-z0-9_.]+)", re.M)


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


def validate_names(task):
    names = [task[field] for field in ("statement", "module", "delivery", "solutionModule")]
    condition = task.get("conditional")
    if condition:
        names += [condition["delivery"], *condition["premises"], *condition["modules"]]
        if not condition["premises"]:
            raise SystemExit(f"{task['id']}: a conditional task needs a premise.")
    if any(not NAME.fullmatch(name) for name in names):
        raise SystemExit(f"{task['id']}: invalid Lean identifier in the registry.")


def target_name(task):
    return "AuditExpected_" + task["id"].replace("-", "_")


def condition_definition(task):
    names = [*task["conditional"]["premises"], task["statement"]]
    return f"def {target_name(task)} : Prop := " + " → ".join(names)


def modules_for(task):
    return {task["module"], *task.get("conditional", {}).get("modules", [])}


def audit_delivery(task, require=None):
    condition = task.get("conditional")
    if require == "conditional" and not condition:
        raise SystemExit(f"{task['id']}: no conditional statement is registered.")
    if not (ROOT / task["solution"]).is_file():
        raise SystemExit(f"Expected a proof in {task['solution']}. Use --statement to check the proposition.")
    modules = sorted({LIB, task["solutionModule"], *modules_for(task)})
    if require == "closed" or not condition:
        commands = [f"#audit_task {task['delivery']} : {task['statement']}"]
    else:
        alternative = f"{condition['delivery']} : {target_name(task)}"
        commands = [condition_definition(task)]
        if require == "conditional":
            commands.append(f"#audit_conditional_task {alternative}")
        else:
            commands.append(f"#audit_task_delivery {task['delivery']} : {task['statement']} or {alternative}")
    run(["lake", "build", *("+" + module for module in modules)])
    lean_file([*(f"import {module}" for module in modules), *commands])


def changed_deliveries(rows, baseline):
    diff = subprocess.check_output(
        ["git", "diff", "--name-only", "-z", baseline, "HEAD", "--"], cwd=ROOT,
    )
    root_path = "FivePointMonotone/Solutions/"
    changed = {path for path in diff.decode("utf-8").split("\0")
               if path.startswith(root_path) and path.endswith(".lean")}
    if not changed:
        return
    affected = {path.removesuffix(".lean").replace("/", ".") for path in changed}
    imports = {}
    for file in (ROOT / root_path).rglob("*.lean"):
        module = file.relative_to(ROOT).as_posix().removesuffix(".lean").replace("/", ".")
        imports[module] = set(SOLUTION_IMPORT.findall(file.read_text(encoding="utf-8-sig")))
    pending = True
    while pending:
        dependents = {module for module, inputs in imports.items() if inputs & affected}
        pending = not dependents <= affected
        affected.update(dependents)
    for row in rows:
        solution = row["solution"]
        subtree = solution.removesuffix(".lean") + "/"
        if row["solutionModule"] in affected or any(path.startswith(subtree) for path in changed):
            yield row


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task",nargs="?")
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument("--statement",action="store_true",help="validate the fixed proposition before a proof is submitted")
    modes.add_argument("--show",action="store_true")
    modes.add_argument("--conditional", action="store_true", help="require the registered conditional proof")
    modes.add_argument("--closed", action="store_true", help="require the registered closed proof")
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
        previous_raw = subprocess.check_output(
            ["git", "show", f"{args.submitted_since}:Tasks/registry.json"], cwd=ROOT,
        )
        previous = {row["id"]: row for row in json.loads(previous_raw)["tasks"]}
        selected_ids = {row["id"] for row in changed_deliveries(rows, args.submitted_since)}
        selected_ids.update(row["id"] for row in changed_deliveries(previous.values(), args.submitted_since))
        fixed_fields = ("statement", "module", "delivery", "solution", "solutionModule", "conditional")
        for identifier in sorted(selected_ids):
            row, old = by_id.get(identifier), previous.get(identifier)
            if not row or not old or any(old.get(key) != row.get(key) for key in fixed_fields):
                raise SystemExit(f"{identifier}: review changes to the registered interface before delivering its proof.")
            validate_names(row)
            audit_delivery(row, "closed" if old.get("status") == "complete" else None)
        print(f"Checked {len(selected_ids)} changed task deliveries.")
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
        validate_names(task)
    if args.show:
        print(json.dumps(tasks[0],ensure_ascii=True,indent=2))
    elif args.data:
        if tasks[0]["id"]!="B02":
            parser.error("--data takes the B02 task ID")
        prepare(args.batch)
    elif args.statement or args.all_statements:
        modules = sorted(set().union(*(modules_for(task) for task in tasks)))
        run(["lake", "build", *("+" + module for module in modules)])
        dry_checks = [f"example : Prop := {task['statement']}" for task in tasks]
        dry_checks += [condition_definition(task) for task in tasks if task.get("conditional")]
        lean_file([*(f"import {module}" for module in modules), *dry_checks])
        print(f"Checked {len(tasks)} registered Lean propositions.")
    else:
        task = tasks[0]
        require = "conditional" if args.conditional else "closed" if args.closed or task["status"] == "complete" else None
        audit_delivery(task, require)


if __name__=="__main__":
    main()

