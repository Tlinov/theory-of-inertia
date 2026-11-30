#!/usr/bin/env python3
"""One-command reproduction of the combined experiment and its controls."""
import concurrent.futures
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CASES = [
    ("point", ["--size","5","--point","--target","4000"]),
    ("point-larger", ["--size","7","--point","--target","4000"]),
    ("point-linear", ["--size","5","--point","--mode","linear","--target","4000"]),
    ("point-fine", ["--size","5","--point","--step","26214","--target","8000"]),
    ("retained", ["--size","7","--target","4000"]),
    ("linear", ["--size","7","--mode","linear","--target","4000"]),
    ("larger", ["--size","9","--target","4000"]),
]


def run(case):
    name,args=case
    subprocess.run([sys.executable,str(ROOT/"run_body.py"),name,*args],cwd=ROOT,check=True)


def native(name,args):
    result=subprocess.run(["/Users/amir/.local/bin/calc","--workspace",str(ROOT/"models"),
                           *args,"--wall-ms","30000","--output-bytes","4000000","--json"],
                          capture_output=True,text=True,cwd=ROOT,check=False)
    (ROOT/"results/body"/(name+".json")).write_text(result.stdout)
    data=json.loads(result.stdout)
    outcome=data.get("computation",data)
    assert outcome["status"] in ("value","limit"),outcome
    return outcome


def main():
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(run,CASES))
    point_run=None
    for path in sorted((ROOT/"results/body").glob("point-0*.json")):
        data=json.loads(path.read_text())
        term=data["observation"]["outcome"]["term"]["text"]
        if re.match(r"summary\(2000,",term):
            point_run=data["computation"]["record"]["run_id"]
    assert point_run
    run(("point-tapped",["--from-run",point_run,"--tap","209715","--target","4000"]))
    base=json.loads((ROOT/"results/body/point-latest.json").read_text())["run_id"]
    selected=native("recurrence-next-period",["eval","--from",base,"--apply","rebatch","--arg","155"])
    after=native("recurrence-one-period-later",["run","--from",selected["record"]["run_id"],"--transitions","1"])
    native("recurrence-full-field-difference",["eval","--from",after["record"]["run_id"],
                                              "--apply","difference","--arg-from",base])
    subprocess.run([sys.executable,str(ROOT/"analyze_body.py")],cwd=ROOT,check=True)


if __name__=="__main__": main()
