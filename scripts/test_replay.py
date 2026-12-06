"""Exercise common failures in the Lean replay executable."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile

binary = Path(".lake/build/bin/replay").resolve()
if binary.with_suffix(".exe").is_file():
    binary = binary.with_suffix(".exe")
index = json.loads(Path("Tasks/index.json").read_text(encoding="utf-8"))
records = [witness for batch in index
           for witness in json.loads((Path("Tasks") / batch["path"]).read_text(encoding="utf-8"))]
sample = min((w for w in records if w["model"]["gramOnly"]), key=lambda w: len(w["multipliers"]))
strong = next(w for w in records if w["model"]["strong"] is not None)


def run(payload, should_pass, label):
    with tempfile.TemporaryDirectory(prefix="lean-replay-regression-") as directory:
        path = Path(directory)/"test.json"
        path.write_text(json.dumps(payload,separators=(",",":")),encoding="utf-8")
        proc = subprocess.run([str(binary),str(path)],capture_output=True,text=True)
    if (proc.returncode==0)!=should_pass:
        raise RuntimeError(f"{label}: {proc.stdout} {proc.stderr}")
    print(f"PASS {label}")


run([sample,strong],True,"existing equality and strict-slack witnesses")
bad=copy.deepcopy(sample)
bad["multipliers"].append(bad["multipliers"][0])
run([bad],False,"duplicate multiplier row")
bad=copy.deepcopy(sample)
bad["multipliers"]=[]
run([bad],False,"no positive residual")
bad=copy.deepcopy(strong)
bad["claims"][0]["ranks"][0]=10
run([bad],False,"invalid rank in fixed-order claim")
bad=copy.deepcopy(sample)
bad["multipliers"][0][0]=999999
run([bad],False,"unknown row index")


bad=copy.deepcopy(sample)
for row in bad["multipliers"]:
    row[1]=-row[1]
run([bad],False,"negative residual after reversing equality weights")
