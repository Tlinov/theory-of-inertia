"""Check provenance and build the local return-orbit manuscript and source archive."""
import argparse
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile

ROOT=Path(__file__).resolve().parents[2]
OUT=Path(__file__).resolve().parent
DATA=ROOT/'checks/evidence/incidence-returns'


def digest(path):return sha256(path.read_bytes()).hexdigest()


def check():
    receipt=json.loads((DATA/'results.json').read_text())
    if not receipt['passed']:raise RuntimeError('Mechanism verification failed')
    for name,expected in receipt['source_sha256'].items():
        if digest(ROOT/name)!=expected:raise RuntimeError('Stale source: '+name)
    if digest(DATA/'experiment.json')!=receipt['experiment_sha256']:
        raise RuntimeError('Experiment does not match the verified receipt')
    trace=receipt['trace']
    if digest(ROOT/trace['path'])!=trace['sha256']:raise RuntimeError('Trace changed')
    if digest(DATA/'formal-results.json')!=receipt['formal_receipt_sha256']:
        raise RuntimeError('Frozen formal receipt differs')
    summary=json.loads((DATA/'experiment.json').read_text())
    if summary['requested_program_complete'] or receipt['requested_program_complete']:
        raise RuntimeError('This manuscript describes a bounded result, not a completed physical theory')
    if len(receipt['proofs'])!=19:raise RuntimeError('The manuscript theorem map changed')
    return receipt


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-only',action='store_true')
    args=parser.parse_args()
    receipt=check()
    if args.check_only:
        print('PASS: sources, proofs, measurements and trace match')
        return
    commands=[
        ['pandoc',str(OUT/'manuscript.md'),'--standalone','--pdf-engine=xelatex',
         '-V','mainfont=PT Serif','-V','sansfont=PT Sans','-V','monofont=PT Mono',
         '-o',str(OUT/'return-orbits.pdf')],
        ['pandoc',str(OUT/'manuscript.md'),'--standalone','--mathml','--embed-resources',
         '--css',str(ROOT/'publication/style.css'),'-o',str(OUT/'return-orbits.html')]]
    for command in commands:subprocess.run(command,cwd=ROOT,check=True)
    paths=set(receipt['source_sha256'])
    paths.update(str(p.relative_to(ROOT)) for p in (ROOT/'checks/models').glob('*.maude'))
    paths.update(str(p.relative_to(ROOT)) for p in (ROOT/'physics').glob('*.json'))
    paths.update(str(p.relative_to(ROOT)) for p in ROOT.glob('verify*.py'))
    paths.update(str(p.relative_to(ROOT)) for p in OUT.glob('*') if p.suffix in ('.py','.md','.pdf','.html'))
    paths.update(('incidence-returns.md','contact-gravity.md','radial-returns.md',
        'physics/requirements.txt','publication/style.css','checks/verify_incidence_regressions.py',
        'checks/evidence/incidence-returns/results.json','checks/evidence/incidence-returns/experiment.json',
        'checks/evidence/incidence-returns/formal-results.json','checks/evidence/incidence-returns/trace.json.gz'))
    if (DATA/'regressions.json').exists():
        regressions=json.loads((DATA/'regressions.json').read_text())
        if not regressions['complete'] or not regressions['passed']:raise RuntimeError('Comparison suite unfinished')
        paths.add('checks/evidence/incidence-returns/regressions.json')
        for stage in regressions['stages']:
            if digest(ROOT/stage['log'])!=stage['sha256']:raise RuntimeError('Comparison log changed')
            paths.add(stage['log'])
    blobs={name:(ROOT/name).read_bytes() for name in sorted(paths)}
    blobs['README.md']=('''# Named mutual returns

The manuscript is publication/return-orbits/return-orbits.pdf.
Reproduction instructions: publication/return-orbits/reproduction.md.
Run: python3 verify_incidence_returns.py

This archive proves the stated return-orbit identities and reproduces
clock and inertial-response measurements in the specified finite executor.
Energy calibration, universal gravity and whole-body phase capture remain
open. No independent subject review or physical experiment is claimed.
''').encode()
    blobs['SHA256SUMS']=''.join(f'{sha256(raw).hexdigest()}  {name}\n' for name,raw in sorted(blobs.items())).encode()
    target=OUT/'return-orbits-source.tar.gz'
    with tarfile.open(target,'w:gz') as archive:
        for name,raw in sorted(blobs.items()):
            entry=tarfile.TarInfo('return-orbits/'+name);entry.size=len(raw);entry.mode=0o644;entry.mtime=0
            archive.addfile(entry,io.BytesIO(raw))
    check()
    (OUT/'SHA256SUMS').write_text(''.join(f'{digest(p)}  {p.name}\n' for p in
        (OUT/'return-orbits.pdf',OUT/'return-orbits.html',target)))
    print('Built',target.name,'with',len(blobs),'files')


if __name__=='__main__':main()
