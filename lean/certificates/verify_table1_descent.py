"""Regenerate the Table 1 data at levels 45, 48, 72 and 96 in a temporary directory.

Run with Python 3 and SymPy. Lean separately verifies the generated data.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


LEAN = Path(__file__).resolve().parents[1]


def verify(work: Path) -> None:
    certificates = LEAN / "certificates"
    generated = work / "Paper60"
    modules = ["Row45", "Table1Row21", "Table1Row22", "Table1Row33",
               "Row48Hecke", "Row72Hecke", "Row96Hecke"]
    for module in modules:
        (generated / module).mkdir(parents=True)
    # The generators look up other scripts relative to their working directory.
    for directory in ("row45", "row48b", "row48hecke", "row72b", "row72hecke", "row96hecke",
                      "residual"):
        dest = work / "certificates" / directory
        dest.mkdir(parents=True)
        for script in (certificates / directory).glob("*.py"):
            shutil.copyfile(script, dest / script.name)

    def run(script: str, *args: str) -> None:
        subprocess.run([sys.executable, "-B", str(work / "certificates" / script), *args],
                       cwd=work, check=True)

    run("row45/verify.py", "--lean", "Paper60/Row45/JetData.lean")
    run("row45/forms.py")
    for row in (21, 22):
        run("row48b/level48b.py", str(row))
    for level in (48, 72, 96):
        run(f"row{level}hecke/level{level}.py", "--lean",
            f"Paper60/Row{level}Hecke/Samples{level}.lean")
        run(f"row{level}hecke/forms.py")
    run("row72b/level72b.py")

    def outputs(root: Path) -> set[Path]:
        return {path.relative_to(root) for module in modules
                for path in (root / "Paper60" / module).glob("*.lean")
                if path.stem in {"FormsData", "FormsEuler", "JetData"}
                or path.stem.startswith("Samples")}

    expected = outputs(LEAN)
    actual = outputs(work)
    if actual != expected or len(expected) != 19:
        raise SystemExit(f"Expected 19 files, found {len(actual)}. "
                         f"Different file names {sorted(actual ^ expected)}")
    differences = [str(p) for p in sorted(actual)
                   if (work / p).read_bytes() != (LEAN / p).read_bytes()]
    if differences:
        raise SystemExit("Generated Lean files differ in " + ", ".join(differences))
    print(f"All {len(actual)} generated Lean files match byte for byte.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        verify(Path(temp))
