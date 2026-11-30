"""Build the local manuscript and a source/receipt archive. Never publishes."""
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'publication'


def run(argv):
    subprocess.run(argv,cwd=ROOT,check=True)


def main():
    run([sys.executable,'publication/verify.py'])
    plotting=ROOT/'.venv/bin/python'
    run([str(plotting) if plotting.exists() else sys.executable,'publication/render_results.py'])
    common=['pandoc','publication/manuscript.md','--from','markdown','--standalone','--resource-path=publication',
            '--citeproc','--bibliography','publication/references.bib']
    run([*common,'--pdf-engine=xelatex','-V','mainfont=PT Serif','-V','sansfont=PT Sans',
         '-V','monofont=PT Mono','-V','documentclass=article','-o','publication/periodic-inertia.pdf'])
    run([*common,'--math-method=mathml','--embed-resources','--css','publication/style.css',
         '-o','publication/periodic-inertia.html'])
    evidence=json.loads((OUT/'verification.json').read_text())
    paths=set(evidence['sources_and_receipts'])
    for pattern in ('*.md','*.bib','*.py','*.css','results.pdf','results.png',
                    'periodic-inertia.pdf','periodic-inertia.html','verification.json'):
        paths.update(str(p.relative_to(ROOT)) for p in OUT.glob(pattern))
    # Include ordinary import/package markers and declared test fixtures.
    paths.update(str(p.relative_to(ROOT)) for p in (ROOT/'physics').glob('*.py'))
    paths.update(str(p.relative_to(ROOT)) for p in (ROOT/'checks/models').glob('*.maude'))
    paths.update(str(p.relative_to(ROOT)) for p in (ROOT/'experiments/sat-continuations/models').glob('*.maude'))
    paths.update(str(p.relative_to(ROOT)) for p in (ROOT/'experiments/sat-continuations/examples').glob('*.cnf'))
    paths.update(str(p.relative_to(ROOT)) for p in (ROOT/'experiments/sat-continuations').glob('*.md'))
    for relative in ('formal/lakefile.toml','formal/lake-manifest.json','formal/lean-toolchain',
                     'experiments/sat-continuations/lean-toolchain'):
        paths.add(relative)
    blobs={name:(ROOT/name).read_bytes() for name in sorted(paths)}
    blobs['README.md']=('''# Периодическая инерция

Рукопись: [PDF](publication/periodic-inertia.pdf), [HTML](publication/periodic-inertia.html),
[исходный текст](publication/manuscript.md).

Правила модели, доказательства, численные данные и ограничения изложены в рукописи.
[Воспроизведение](publication/reproduction.md), [карта доказательств](publication/claims.md).

Проверка поставленных данных: `python3 publication/verify.py`.
Исследовательское ядро: [составные продолжения](scale-closure.md).
Полный повтор: `python3 verify_scale_closure.py`.
Условный физический стенд: `python3 verify_contact_gravity.py`.
Все исходники и выбранные протоколы имеют SHA-256 в `SHA256SUMS`.
Скомпилированные бинарники и сторонние инструменты в архив не входят.

Это локально подготовленный пакет. Независимого предметного рецензирования
и экспериментального подтверждения в физической системе пока нет.
''').encode()
    # Prevent a source edit during rendering from being covered by an old receipt.
    for name,expected in evidence['sources_and_receipts'].items():
        if sha256(blobs[name]).hexdigest()!=expected:
            raise RuntimeError(f'Input changed while building: {name}')
    sums=''.join(f'{sha256(data).hexdigest()}  {name}\n' for name,data in sorted(blobs.items()))
    blobs['SHA256SUMS']=sums.encode()
    target=OUT/'periodic-inertia-source.tar.gz'
    temporary=target.with_suffix('.tmp')
    with tarfile.open(temporary,'w:gz') as archive:
        for name,data in sorted(blobs.items()):
            info=tarfile.TarInfo('periodic-inertia/'+name)
            info.size=len(data);info.mode=0o644;info.mtime=0
            archive.addfile(info,io.BytesIO(data))
    temporary.replace(target)
    (OUT/'SHA256SUMS').write_text(''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.name}\n'
        for p in (OUT/'periodic-inertia.pdf',OUT/'periodic-inertia.html',target)))
    print('Built',target.name,'with',len(blobs),'files;',target.stat().st_size,'bytes')


if __name__=='__main__':main()
