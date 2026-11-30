#!/usr/bin/env python3
"""Verify formal provenance and build Paper I (Zenodo Version 1.0, RU + EN PDFs and source archive)."""

from __future__ import annotations

import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
FORMAL_RECEIPT = ROOT / "checks/evidence/formal-results.json"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_provenance() -> dict:
    if not FORMAL_RECEIPT.exists():
        raise RuntimeError(f"Missing formal verification receipt: {FORMAL_RECEIPT}")
    receipt = json.loads(FORMAL_RECEIPT.read_text())
    if receipt.get("status") != "passed":
        raise RuntimeError(f"Formal verification status is {receipt.get('status')!r}, expected 'passed'")
    proofs = receipt.get("proofs", {})
    theorems = proofs.get("theorems", {})
    if len(theorems) != 879:
        raise RuntimeError(f"Expected 879 verified theorems in TheoryOfTime, found {len(theorems)}")
    if proofs.get("custom_axioms") != [] or proofs.get("native_proof_shortcuts") is not False:
        raise RuntimeError("Unexpected axioms or native_decide shortcuts in receipt")
    for rel_path, expected_hash in receipt["source_sha256"].items():
        actual_hash = sha256_file(ROOT / rel_path)
        if actual_hash != expected_hash:
            raise RuntimeError(f"Source file changed since formal verification: {rel_path}")
    return receipt


def build_manuscript(stem: str, out_base: str) -> None:
    src = OUT / f"{stem}.md"
    bib = OUT / "references.bib"
    pdf_out = OUT / f"{out_base}.pdf"
    html_out = OUT / f"{out_base}.html"
    common = [
        "pandoc",
        str(src),
        "--from=markdown",
        "--standalone",
        "--citeproc",
        f"--bibliography={bib}",
    ]
    subprocess.run(
        [
            *common,
            "--pdf-engine=xelatex",
            "-V",
            "mainfont=PT Serif",
            "-V",
            "sansfont=PT Sans",
            "-V",
            "monofont=PT Mono",
            "-o",
            str(pdf_out),
        ],
        cwd=ROOT,
        check=True,
    )
    subprocess.run(
        [
            *common,
            "--math-method=mathml",
            "--embed-resources",
            f"--css={ROOT / 'publication/style.css'}",
            "-o",
            str(html_out),
        ],
        cwd=ROOT,
        check=True,
    )


def build_archive(receipt: dict) -> Path:
    paths: set[str] = set(receipt["source_sha256"].keys())
    for doc in (
        "README.md",
        "00_Теория_времени.md",
        "01_Аксиоматика_и_математический_аппарат.md",
        "02_Вычислительное_доказательство.md",
        "03_Физическое_доказательство_и_программа_опыта.md",
        "04_История_и_авторские_первоисточники.md",
        "05_Открытые_вопросы_и_гипотезы.md",
        "phase-dimension-selection.md",
        "lean-proof-program.md",
        "checks/evidence/formal-results.json",
        "checks/evidence/lean-axioms.txt",
        "publication/style.css",
    ):
        paths.add(doc)
    for item in (
        "manuscript-en.md",
        "manuscript-ru.md",
        "references.bib",
        "zenodo.json",
        "build.py",
        "theory-of-time-en.pdf",
        "theory-of-time-ru.pdf",
        "theory-of-time-en.html",
        "theory-of-time-ru.html",
    ):
        paths.add(str((OUT / item).relative_to(ROOT)))

    blobs = {name: (ROOT / name).read_bytes() for name in sorted(paths)}
    blobs["ZENODO_README.md"] = (
        "# Theory of Time: Space, Matter, and Memory as the Organization of Return Periods\n\n"
        "**Author:** Amir Tlinov / Тлинов Амир Муратович (`ORCID: 0009-0009-0745-9141`)  \n"
        "**Version:** 1.0 (November 2026) · **License:** CC BY 4.0\n\n"
        "- English preprint: `publication/theory-of-time/theory-of-time-en.pdf`\n"
        "- Russian preprint: `publication/theory-of-time/theory-of-time-ru.pdf`\n"
        "- Zenodo metadata: `publication/theory-of-time/zenodo.json`\n"
        "- Formal Lean 4 package (`33` modules, `879` verified theorems): `formal/TheoryOfTime/`\n\n"
        "Offline reproduction:\n\n"
        "```sh\n"
        "cd formal && lake --wfail build && lake env lean -DwarningAsError=true Audit.lean\n"
        "cd .. && python3 verify_phase_dimension.py\n"
        "```\n"
    ).encode("utf-8")

    sums = "".join(
        f"{hashlib.sha256(data).hexdigest()}  {name}\n" for name, data in sorted(blobs.items())
    )
    blobs["SHA256SUMS"] = sums.encode("utf-8")

    target = OUT / "theory-of-time-source.tar.gz"
    tmp = target.with_suffix(".tmp")
    with tarfile.open(tmp, "w:gz") as archive:
        for name, data in sorted(blobs.items()):
            info = tarfile.TarInfo(f"theory-of-time-v1.0/{name}")
            info.size = len(data)
            info.mode = 0o644
            info.mtime = 0
            archive.addfile(info, io.BytesIO(data))
    tmp.replace(target)

    deliverables = [
        OUT / "theory-of-time-en.pdf",
        OUT / "theory-of-time-ru.pdf",
        OUT / "theory-of-time-en.html",
        OUT / "theory-of-time-ru.html",
        OUT / "zenodo.json",
        target,
    ]
    (OUT / "SHA256SUMS").write_text(
        "".join(f"{sha256_file(p)}  {p.name}\n" for p in deliverables),
        encoding="utf-8",
    )
    return target


def main() -> int:
    receipt = verify_provenance()
    build_manuscript("manuscript-en", "theory-of-time-en")
    build_manuscript("manuscript-ru", "theory-of-time-ru")
    archive = build_archive(receipt)
    verify_provenance()
    print(
        f"PASS: Built theory-of-time-en.pdf, theory-of-time-ru.pdf, and {archive.name} "
        f"({archive.stat().st_size} bytes; 879 Lean 4 theorems verified)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
