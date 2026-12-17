"""X₀(31): run from lean/ with `python3 -B certificates/opusbases/w31/brandt_sextic.py`.

Runs the shared generator `certificates/opusbases/w29/brandt_sextic.py` with p = 31 (same as
`python3 -B certificates/opusbases/w29/brandt_sextic.py 31`); it writes
Paper60/OpusBases/W31/Data.lean and Paper60/OpusBases/W31/Full.lean.
"""
import runpy
import sys
from pathlib import Path

sys.argv = [sys.argv[0], "31"]
runpy.run_path(str(Path(__file__).resolve().parent.parent / "w29" / "brandt_sextic.py"),
               run_name="__main__")
