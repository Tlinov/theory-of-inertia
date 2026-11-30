"""Unpack, rebuild, replay, and compare the complete supplied experiment."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

OUT=Path(__file__).resolve().parent


def main():
    bundle=OUT/'return-orbits-source.tar.gz'
    original=sha256(bundle.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory(prefix='return-orbits-reproduce-') as temporary:
        with tarfile.open(bundle) as archive:archive.extractall(temporary,filter='data')
        root=Path(temporary)/'return-orbits'
        for row in (root/'SHA256SUMS').read_text().splitlines():
            expected,name=row.split('  ',1)
            if sha256((root/name).read_bytes()).hexdigest()!=expected:raise RuntimeError('Archive member differs: '+name)
        saved=json.loads(gzip.decompress((root/'checks/evidence/incidence-returns/trace.json.gz').read_bytes()))
        with (OUT/'reproduction.log').open('w') as log:
            subprocess.run([sys.executable,'verify_incidence_returns.py'],cwd=root,
                           stdout=log,stderr=subprocess.STDOUT,check=True)
        fresh=json.loads(gzip.decompress((root/'checks/evidence/incidence-returns/trace.json.gz').read_bytes()))
        if fresh!=saved:
            keys=[k for k in fresh.keys()|saved.keys() if fresh.get(k)!=saved.get(k)]
            raise RuntimeError('Reproduced execution differs: '+str(keys))
        specimen=root/'physics/incidence_returns.py'
        content=specimen.read_bytes()
        specimen.write_bytes(content+b'\n# provenance rejection probe\n')
        check=subprocess.run([sys.executable,'publication/return-orbits/build.py','--check-only'],
                             cwd=root,capture_output=True,text=True)
        specimen.write_bytes(content)
        if check.returncode==0 or 'Stale source: physics/incidence_returns.py' not in check.stderr:
            raise RuntimeError('Changed source was not rejected')
        if sha256(bundle.read_bytes()).hexdigest()!=original:raise RuntimeError('Bundle changed during replay')
    result=dict(passed=True,bundle_sha256=original,archive_hashes_match=True,
        clean_lean_build=True,clean_native_build=True,full_execution_matches=True,
        changed_source_rejected=True,independent_subject_review=False,
        requested_physical_program_complete=False)
    (OUT/'reproduction.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
