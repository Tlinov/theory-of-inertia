#!/usr/bin/env python3
"""Verify formal provenance and build Paper I: Distinguishability / Различимость (Zenodo v1.0)."""

from __future__ import annotations

import hashlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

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
    audited_names = {
        line.removeprefix("#print axioms ")
        for line in (ROOT / "formal/Audit.lean").read_text().splitlines()
        if line.startswith("#print axioms ")
    }
    if not theorems or set(theorems) != audited_names:
        raise RuntimeError("The receipt must cover every declaration in the formal audit")
    modules = {str(p.relative_to(ROOT)) for p in (ROOT / "formal/Distinguishability").glob("*.lean")}
    if not modules or not modules.issubset(receipt["source_sha256"]):
        raise RuntimeError("The receipt is missing formal module hashes")
    if proofs.get("custom_axioms") != [] or proofs.get("native_proof_shortcuts") is not False:
        raise RuntimeError("Unexpected axioms or native_decide shortcuts in receipt")
    for rel_path, expected_hash in receipt["source_sha256"].items():
        actual_hash = sha256_file(ROOT / rel_path)
        if actual_hash != expected_hash:
            raise RuntimeError(f"Source file changed since formal verification: {rel_path}")
    return receipt


def build_latex(tex_stem: str, out_base: str) -> None:
    src = OUT / f"{tex_stem}.tex"
    pdf_out = OUT / f"{out_base}.pdf"
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        for _ in range(2):
            proc = subprocess.run(
                [
                    "xelatex",
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    f"-output-directory={tmp}",
                    str(src),
                ],
                cwd=OUT,
                capture_output=True,
                text=True,
            )
            if proc.returncode != 0:
                sys.stderr.write(proc.stdout)
                sys.stderr.write(proc.stderr)
                raise RuntimeError(f"xelatex failed on {src.name}")
        log_text = (tmp / f"{tex_stem}.log").read_text(encoding="utf-8", errors="replace")
        for line in log_text.splitlines():
            if "Missing character:" in line or "Overfull \\hbox" in line:
                print(f"[LAYOUT NOTICE: {src.name}] {line}")
        shutil.copy2(tmp / f"{tex_stem}.pdf", pdf_out)


def build_archive(receipt: dict) -> Path:
    paths: set[str] = set(receipt["source_sha256"].keys())
    for doc in (
        "README.md",
        "00_Различимость.md",
        "01_Аксиоматика_и_математический_аппарат.md",
        "02_Вычислительное_доказательство.md",
        "03_Физическое_доказательство_и_программа_опыта.md",
        "04_История_и_авторские_первоисточники.md",
        "05_Открытые_вопросы_и_гипотезы.md",
        "06_Система_физических_величин_и_вложенных_отношений.md",
        "phase-dimension-selection.md",
        "lean-proof-program.md",
        "period-bridge-results.md",
        "checks/evidence/formal-results.json",
        "checks/evidence/lean-axioms.txt",
    ):
        paths.add(doc)
    for item in (
        "manuscript-en.tex",
        "manuscript-ru.tex",
        "references.bib",
        "zenodo.json",
        "build.py",
        "distinguishability-en.pdf",
        "distinguishability-ru.pdf",
    ):
        paths.add(str((OUT / item).relative_to(ROOT)))

    blobs = {name: (ROOT / name).read_bytes() for name in sorted(paths)}
    blobs["ZENODO_README.md"] = (
        "# Distinguishability / Различимость\n\n"
        "**Author:** Amir Tlinov / Тлинов Амир Муратович (`ORCID: 0009-0009-0745-9141`)  \n"
        "**Version:** 1.0 (December 2026) · **License:** CC BY 4.0\n\n"
        "- English manuscript (PDF & LaTeX): `publication/distinguishability/distinguishability-en.pdf`, `publication/distinguishability/manuscript-en.tex`\n"
        "- Russian manuscript (PDF & LaTeX): `publication/distinguishability/distinguishability-ru.pdf`, `publication/distinguishability/manuscript-ru.tex`\n"
        "- Zenodo metadata: `publication/distinguishability/zenodo.json`\n"
        f"- Formal Lean 4 package ({len(receipt['proofs']['theorems'])} verified declarations): "
        "`formal/Distinguishability/`\n\n"
        "Offline verification requires Python, the pinned Lean toolchain, a C compiler and calc with Maude.\n\n"
        "```sh\n"
        "cd formal && lake --wfail build && lake env lean -DwarningAsError=true Audit.lean\n"
        "cd .. && python3 verify_phase_dimension.py && python3 verify.py\n"
        "```\n"
    ).encode("utf-8")

    sums = "".join(
        f"{hashlib.sha256(data).hexdigest()}  {name}\n" for name, data in sorted(blobs.items())
    )
    blobs["SHA256SUMS"] = sums.encode("utf-8")

    target = OUT / "distinguishability-source.tar.gz"
    tmp = target.with_suffix(".tmp")
    with tarfile.open(tmp, "w:gz") as archive:
        for name, data in sorted(blobs.items()):
            info = tarfile.TarInfo(f"distinguishability-v1.0/{name}")
            info.size = len(data)
            info.mode = 0o644
            info.mtime = 0
            archive.addfile(info, io.BytesIO(data))
    tmp.replace(target)

    deliverables = [
        OUT / "distinguishability-en.pdf",
        OUT / "distinguishability-ru.pdf",
        OUT / "manuscript-en.tex",
        OUT / "manuscript-ru.tex",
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
    build_latex("manuscript-en", "distinguishability-en")
    build_latex("manuscript-ru", "distinguishability-ru")
    archive = build_archive(receipt)
    verify_provenance()
    print(
        f"PASS: Built distinguishability-en.pdf, distinguishability-ru.pdf, and {archive.name} "
        f"({archive.stat().st_size} bytes; {len(receipt['proofs']['theorems'])} Lean 4 theorems verified)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
