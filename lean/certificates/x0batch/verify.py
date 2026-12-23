"""Reproduce the five generated modules and compare the ordinary rows to the paper data."""
import csv
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1]
BATCH = Path("Paper60/X0Batch")
TEMPLATE = Path("Paper60/Table1Row21/Genus.lean")
GENERATED = ("Genera", "Section8a", "Cover69", "Cover120", "Ramified60")


def verify(work: Path) -> None:
    (work / BATCH).mkdir(parents=True)
    (work / TEMPLATE).parent.mkdir(parents=True)
    shutil.copyfile(LEAN / TEMPLATE, work / TEMPLATE)
    for name in ("genera", "section8a", "covers", "ramified60"):
        subprocess.run([sys.executable, "-B", str(HERE / f"{name}.py")],
                       cwd=work, check=True, stdout=subprocess.DEVNULL)
    for name in GENERATED:
        module = BATCH / f"{name}.lean"
        if (work / module).read_bytes() != (LEAN / module).read_bytes():
            raise SystemExit(f"Generated contents differ for {module}")
    source = (work / BATCH / "Section8a.lean").read_text(encoding="utf-8")
    rows = [tuple(map(int, row)) for row in
            re.findall(r"⟨(\d+), (\d+), (\d+), by decide⟩", source)]
    levels = {n for n, _, _ in rows}
    if len(levels) != 37 or len(rows) != 37:
        raise SystemExit("Expected 37 distinct ordinary levels")
    with (LEAN.parent / "logs/aut_orders_13_200.tsv").open(encoding="utf-8") as data:
        reference = sorted(
            (int(r["N"]), int(r["genus"]), int(r["AutMod"]))
            for r in csv.DictReader(data, delimiter="\t")
            if int(r["i_Delta"]) == 1 and int(r["N"]) in levels
        )
    if reference != rows:
        raise SystemExit("Section 8(a) rows differ from logs/aut_orders_13_200.tsv")
    print("Reproduced five Lean modules and matched all 37 genera and modular orders.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as workdir:
        verify(Path(workdir))
