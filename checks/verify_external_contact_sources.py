"""Read-only compilation audit of the two explicitly referenced live sources."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import subprocess

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'checks/evidence'


def digest_sources(root):
    files=set()
    for name in ('src','tests','crates'):
        for p in (root/name).rglob('*'):
            if p.is_file() and not {'target','.git'} & set(p.parts):files.add(p)
    files.update(p for p in root.glob('Cargo.*') if p.is_file())
    return {str(p.relative_to(root)):sha256(p.read_bytes()).hexdigest() for p in sorted(files)}


def check(root, stem, tests):
    before=digest_sources(root)
    command=['cargo','test','--offline','--locked',*tests]
    result=subprocess.run(command,cwd=root,capture_output=True,text=True)
    log=OUT/f'{stem}-tests.log'
    log.write_text(result.stdout+result.stderr)
    after=digest_sources(root)
    receipt=dict(passed=result.returncode==0 and before==after,path=str(root),
        checked_at=datetime.now(timezone.utc).isoformat(),command=command,exit_code=result.returncode,
        git_head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        worktree_status=subprocess.check_output(['git','status','--short'],cwd=root,text=True).splitlines(),
        source_sha256=before,source_sha256_after=after,log_sha256=sha256(log.read_bytes()).hexdigest(),
        external_source_edited=False)
    (OUT/f'{stem}-tests.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n')
    print(stem,'PASS' if receipt['passed'] else 'FAIL',flush=True)
    if not receipt['passed']:raise RuntimeError('External test failed or its source changed: '+str(root))


def main():
    check(Path('/Users/amir/Documents/Периодическая система/память/circle'),'circle-current',[])
    check(Path('/Users/amir/Desktop/Periodic_memory'),'native-current',['--test','contact','--test','native_core'])


if __name__=='__main__':main()
