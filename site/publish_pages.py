"""Build a static dashboard with task and Lean links to the source repository."""

import argparse
import json
from pathlib import Path
import re
from shutil import copy2
from urllib.parse import quote

from build_progress import ROOT, SITE, snapshot


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("repository")
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", args.repository):
        parser.error("repository must be owner/name")
    output = args.output
    output.mkdir(parents=True, exist_ok=True)
    source_base = f"https://github.com/{args.repository}/blob/main/"

    def source_link(match):
        path = match[1]
        if not (ROOT / path).is_file():
            raise ValueError(f"Missing public source link: {path}")
        return 'href="' + source_base + quote(path) + '"'

    for path in SITE.iterdir():
        if path.is_file() and path.suffix in {".css", ".js", ".png", ".webp", ".woff2", ".txt"}:
            if path.name != "progress-data.js":
                copy2(path, output / path.name)
    index = (SITE / "index.html").read_text(encoding="utf-8")
    index = re.sub(r'href="\.\./([^"]+)"', source_link, index)
    (output / "index.html").write_text(index, encoding="utf-8")

    data = snapshot()
    for task in data["tasks"]:
        for path in (task["card"], task["module"].replace(".", "/") + ".lean"):
            if not (ROOT / path).is_file():
                raise ValueError(f"Missing public task link: {path}")
    data["sourceBase"] = source_base
    (output / "progress-data.js").write_text(
        "window.MONOTONE_PROGRESS = " + json.dumps(data, ensure_ascii=False, indent=2) + ";\n",
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
