"""Generate the level 192 trace certificate with the Section 7 checker.

The two degeneracy maps from level 96 give ten independent forms with
T5 eigenvalue −2. The input families come from levels 24, 32 and 48.
"""
import importlib.util
from pathlib import Path
from tempfile import TemporaryDirectory

from sympy import divisors

here = Path(__file__).resolve().parent
port = here.parents[1] / "companions/ogg-port"
spec = importlib.util.spec_from_file_location("residual", here.parent / "residual/generate.py")
residual = importlib.util.module_from_spec(spec)
spec.loader.exec_module(residual)


def form(exponents, d=1):
    return [exponents.get(k // d, 0) if k % d == 0 else 0 for k in divisors(96)]


a = {2: 1, 4: 1, 6: 1, 12: 1}
b = {4: 2, 8: 2}
c = {1: -2, 2: 4, 3: 2, 6: -2, 12: 2}
exponents = [form(a), form(a, 4), form(b), form(b, 3), form(a, 2), form(c)]
weights = [[int(i == j) for j in range(6)] for i in range(4)] + [[0, 0, 0, 0, -2, 1]]
with TemporaryDirectory() as tmp:
    residual.OUTPUT = Path(tmp)
    name = residual.certificates(96, 5, exponents, weights, [192])
    src = (Path(tmp) / f"Residual{name}.lean").read_text()
src = src.replace(name, "SmallTrace192").replace("residual/generate.py", "eight192/generate.py")
end = "end Paper60.SectionSeven.Residual.SmallTrace192"
assert src.count(end) == 1
(port / "CheckEightTrace192.lean").write_text(
    src.replace(end, "#print axioms strictTrace192\n\n" + end))
