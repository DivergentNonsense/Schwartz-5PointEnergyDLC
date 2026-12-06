"""Generate the offline progress snapshot from the audited task registry."""
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
REGISTRY = ROOT / "Tasks" / "registry.json"
OUT = SITE / "progress-data.js"
STATES = {"complete", "conditional", "partial", "claimed", "statement", "blocked", "pending"}


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def snapshot():
    manifest = read(REGISTRY)
    if manifest["schemaVersion"] != 1:
        raise ValueError("Unsupported task registry schema")
    groups, tasks = manifest["groups"], manifest["tasks"]
    group_ids = {group["id"] for group in groups}
    task_ids = {task["id"] for task in tasks}
    if len(group_ids) != len(groups) or len(task_ids) != len(tasks):
        raise ValueError("Duplicate task or group identifier")
    deps = {task["id"]: task["deps"] for task in tasks}
    walked, visiting = set(), set()

    def walk(key):
        if key in visiting:
            raise ValueError(f"Cyclic task dependency at {key}")
        if key not in walked:
            visiting.add(key)
            for dependency in deps[key]:
                walk(dependency)
            visiting.remove(key)
            walked.add(key)

    public = []
    for task in tasks:
        if task["group"] not in group_ids or task["status"] not in STATES:
            raise ValueError(f"Unknown group or progress state for {task['id']}")
        if not set(task["deps"]) <= task_ids:
            raise ValueError(f"Unknown dependency for {task['id']}")
        if len(set(task["deps"])) != len(task["deps"]):
            raise ValueError(f"Repeated dependency for {task['id']}")
        public.append({name: task[name] for name in
                       ("id", "title", "group", "statement", "module", "card", "deps", "status", "numeric",
                        "issue", "issueUrl", "claimedBy", "claimUrl")
                       if name in task})
    for key in task_ids:
        walk(key)
    stamp = datetime.now(timezone(timedelta(hours=8))).isoformat(timespec="minutes")
    result = {"stamp": stamp, "groups": groups, "tasks": public,
              "contributors": read(SITE / "contributors.json")}
    if "sourceCount" in manifest:
        source_map = manifest["sourceMap"]
        if manifest["sourceCount"] != len(source_map):
            raise ValueError("Proof-section count disagrees with the source mapping")
        if any(not cards or not set(cards) <= task_ids for cards in source_map.values()):
            raise ValueError("A proof section has no valid task assignment")
        result["sourceCount"] = manifest["sourceCount"]
    return result


if __name__ == "__main__":
    data = snapshot()
    OUT.write_text("window.MONOTONE_PROGRESS = " + json.dumps(data, ensure_ascii=False, indent=2) + ";\n",
                   encoding="utf-8")
    print(f"{OUT.name}: {len(data['tasks'])} tasks · {len(data['groups'])} groups")

