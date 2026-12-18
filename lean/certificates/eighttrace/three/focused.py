"""Extend the private level-63 replay with the CM comparison for all characters.

Run on the focused Paper60/SectionSeven/CM.lean source before compiling it.
A full companion build already has this theorem and needs no excerpt.
"""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("src", type=Path, help="directory with the level-63 private sources")
parser.add_argument("out", type=Path, help="separate private output directory")
args = parser.parse_args()
target = Path("Paper60/SectionSeven/CM.lean")
cm = (ROOT / target).read_text()
start = cm.index("theorem cm_inequality_gammaDelta_of_character_bounds")
stop = cm.index("\n/--", start)
base = (args.src / target).read_text()
assert "cm_inequality_gammaDelta_of_character_bounds" not in base
prefix, end = base.rsplit("end Paper60.SectionSeven", 1)
dest = args.out / target
dest.parent.mkdir(parents=True, exist_ok=True)
dest.write_text(prefix + cm[start:stop] + "\nend Paper60.SectionSeven" + end)
