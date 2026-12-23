"""Generate two prefixes for the isolated level-63 trace replay.

These temporary modules supply only the lemmas needed on the classical
cusp space. In a joint build use the original modules instead. Never put
the focused objects on the joint search path.
"""

import argparse
from pathlib import Path


GONALITY = Path(__file__).resolve().parents[3] / "companions" / "gonality"


def prefix(name, start, stop):
    source = (GONALITY / f"{name}.lean").read_text()
    return source[source.index(start):source.index(stop)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="empty temporary directory")
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True)
    eta = prefix("SectionEightEta", "set_option autoImplicit", "def adjointMatrix")
    eta = eta.replace("open Paper60.SectionEight IndependentWork", "open IndependentWork")
    trace = prefix("SectionEightEisenTrace", "import SectionEightEisenForms",
                   "variable {m s d bound : ℕ}")
    with (args.out / "SectionEightEta.lean").open("x") as f:
        print("import Paper60.IndependentWork.GenusEnumeration.Result", file=f)
        print("import Paper60.IndependentWork.HeckeInclusion.Result", file=f)
        print(eta, "end\nend Paper60.OggPort.Scan.Eta", sep="\n", file=f)
    with (args.out / "SectionEightEisenTrace.lean").open("x") as f:
        print(trace, "end\nend Paper60.OggPort.Scan.Eisen", sep="\n", file=f)


if __name__ == "__main__":
    main()
