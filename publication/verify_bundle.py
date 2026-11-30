"""Rebuild Lean and the native executor from the exact supplied archive."""
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'publication'


def same_payload(saved,fresh,metadata,label):
    expected={name:value for name,value in saved.items() if name not in metadata}
    if fresh!=expected:
        changed=(set(fresh)^set(expected)) | {
            name for name in set(fresh)&set(expected) if fresh[name]!=expected[name]}
        raise RuntimeError(f'Clean {label} execution differs: {sorted(changed)}')


def main():
    archive_path=OUT/'periodic-inertia-source.tar.gz'
    raw=archive_path.read_bytes()
    archive_digest=sha256(raw).hexdigest()
    destination=OUT/'unpacked-verification.json'
    destination.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory(prefix='periodic-publication-') as temporary:
        directory=Path(temporary)
        with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
            archive.extractall(directory,filter='data')
        root=directory/'periodic-inertia'
        for line in (root/'SHA256SUMS').read_text().splitlines():
            expected,name=line.split('  ',1)
            if sha256((root/name).read_bytes()).hexdigest()!=expected:
                raise RuntimeError('Archive member differs: '+name)
        saved_bridge=json.loads((root/'checks/evidence/energy-returns/spatial-bridge.json').read_text())
        saved_scale=json.loads((root/'checks/evidence/scale-closure/results.json').read_text())
        with (OUT/'unpacked-execution.log').open('w') as log:
            for command,working in (
                ([sys.executable,'publication/verify.py'],root),
                (['lake','build'],root/'formal'),
                (['lake','env','lean','-DwarningAsError=true','Audit.lean'],root/'formal'),
                ([sys.executable,'-m','unittest','discover','-s','tests','-p','test_scale_closure.py'],root),
                ([sys.executable,'-m','unittest','discover','-s','tests','-p','test_active_returns.py'],root),
                ([sys.executable,'-m','unittest','discover','-s','tests','-p','test_return_formation.py'],root),
                ([sys.executable,'-m','physics.run_scale_closure'],root),
                ([sys.executable,'-m','physics.run_contact_gravity','--output',
                  'checks/evidence/periodic-executor/reproduced.json'],root),
                ([sys.executable,'-m','physics.run_energy_returns','--output',
                  'checks/evidence/energy-returns/reproduced.json'],root),
                ([sys.executable,'checks/measure_spatial_energy_bridge.py'],root),
            ):
                print('Running:',*command,flush=True)
                subprocess.run(command,cwd=working,stdout=log,stderr=subprocess.STDOUT,check=True)
        saved=json.loads((root/'checks/evidence/periodic-executor/results.json').read_text())
        new=json.loads((root/'checks/evidence/periodic-executor/reproduced.json').read_text())
        same_payload(saved,new,{'verification_source_sha256','verification_source_sha256_after',
            'native_seam','native_pair_return','native_two_half_work','formal_receipt_sha256'},'physical')
        saved_energy=json.loads((root/'checks/evidence/energy-returns/results.json').read_text())
        new_energy=json.loads((root/'checks/evidence/energy-returns/reproduced.json').read_text())
        same_payload(saved_energy,new_energy,{'verification_source_sha256','verification_source_sha256_after',
            'native_rebinding','native_bare_contact_counterexample','formal_receipt_sha256'},'energetic')
        new_bridge=json.loads((root/'checks/evidence/energy-returns/spatial-bridge.json').read_text())
        if new_bridge!=saved_bridge:raise RuntimeError('Clean microscopic/spatial control differs')
        new_scale=json.loads((root/'checks/evidence/scale-closure/results.json').read_text())
        same_payload(saved_scale,new_scale,{'native','formal'},'composed continuation')
        # The scenario runner deliberately creates an execution-only receipt.
        # Restore the verified bundled receipt before testing its provenance.
        (root/'checks/evidence/scale-closure/results.json').write_text(
            json.dumps(saved_scale,ensure_ascii=False,indent=2)+'\n')
        # A changed source must invalidate the supplied proof/experiment receipt.
        for relative in ('physics/return_formation.py','physics/active_returns.py','physics/continuation_core.py','physics/energy_period.py'):
            sample=root/relative
            original=sample.read_bytes()
            sample.write_bytes(original+b'\n# invalidated source probe\n')
            rejected=subprocess.run([sys.executable,'publication/verify.py'],cwd=root,
                                    capture_output=True,text=True)
            if rejected.returncode==0 or 'Stale input: '+relative not in rejected.stderr:
                raise RuntimeError('Changed-source negative control was not rejected: '+relative)
            sample.write_bytes(original)
        if sha256(archive_path.read_bytes()).hexdigest()!=archive_digest:
            raise RuntimeError('Archive changed during clean verification')
        receipt=dict(status='passed',bundle_sha256=archive_digest,
            all_archive_file_hashes_match=True,fresh_lean_build_and_audit=True,
            fresh_native_build=True,executed_conditions=len(new['checks']),
            energy_conditions=len(new_energy['checks']),complete_energy_payload_matches=True,
            microscopic_spatial_conditions=len(new_bridge['checks']),complete_spatial_payload_matches=True,
            scale_closure_conditions=len(new_scale['checks']),complete_scale_payload_matches=True,
            active_return_conditions=len(new_scale['active_returns']['checks']),
            complete_active_return_payload_matches=True,
            formation_conditions=len(new_scale['active_returns']['formation']['checks']),
            complete_formation_payload_matches=True,
            complete_execution_payload_matches=True,changed_source_rejected=True,
            independent_subject_review=False)
        destination.write_text(json.dumps(receipt,indent=2)+'\n')
        print(receipt,flush=True)


if __name__=='__main__':main()
