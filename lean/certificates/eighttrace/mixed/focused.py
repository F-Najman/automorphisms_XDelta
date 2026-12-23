"""Generate the private job-list excerpt for the mixed joint replay only."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "level63work"))
from joint_focus import ROOT, excerpt, jobs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="private source directory")
    args = parser.parse_args()
    source = (ROOT / "companions/gonality/SectionEightTraceMax.lean").read_text()
    order = excerpt(source, "namespace Paper60.OggPort.Scan", "abbrev Job")
    reduction = (ROOT / "companions/gonality/SectionEightEisenReduction.lean").read_text()
    residual = excerpt(reduction, "def ResidualTraces", "theorem exceptional_and_trace_count")
    args.out.mkdir(exist_ok=True, parents=True)
    (args.out / "SectionEightEisenReduction.lean").write_text(
        jobs() + "\n" + order + residual + "end Paper60.OggPort.Scan\n"
    )
