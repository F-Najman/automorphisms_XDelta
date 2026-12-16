"""Generate CheckScanPowerEta.lean for T_7 on level 128.

Run python3 -B certificates/scanpower/generate.py from lean/ with SymPy.
The project generator computes the packed Euler products, the action through
the Sturm bound, and an independence certificate for the two degeneracy maps.
Lean checks each of these computations.
"""

from pathlib import Path
from tempfile import TemporaryDirectory
import importlib.util

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1] / "companions" / "ogg-port"
spec = importlib.util.spec_from_file_location("residual", HERE.parent / "residual/generate.py")
residual = importlib.util.module_from_spec(spec)
spec.loader.exec_module(residual)

# Exponents in order of the divisors 1, 2, ..., 128 of the level.
exponents = [
    (0, 2, 1, 0, 1, 0, 0, 0),
    (0, 0, 2, 0, 0, 2, 0, 0),
    (0, 0, 0, 1, 0, 1, 2, 0),
    (0, 2, -1, 1, 1, -1, 2, 0),
]
# The first two linear combinations have eigenvalue 4, the last two -4.
weights = [[1, 4, 8, 0], [0, -1, 0, 1], [-1, 0, 8, 0], [1, 2, 0, 2]]

with TemporaryDirectory() as tmp:
    residual.OUTPUT = Path(tmp)
    name = residual.certificates(128, 7, exponents, weights, [256])
    source = (residual.OUTPUT / f"Residual{name}.lean").read_text()

# The residual checker records an existential prime. Keep the same prime in
# the conclusion here, since the argument uses inertness specifically at 7.
source = source.replace("import Paper60.SectionSeven.ResidualMatrix", "import CheckScanPowerTransfer")
source = source.replace("certificates/residual/generate.py", "certificates/scanpower/generate.py")
source = source.replace("theorem strictTrace256 : HasStrictTrace 256",
                        "theorem lowerBound256 :\n    ((128 : ℤ) : ℝ) ≤ (LinearMap.trace ℂ _ (heckeGamma0 256 7 ^ 2)).re")
source = source.replace("strictTrace_of_degeneracy", "traceBound_of_degeneracy")
assert "theorem lowerBound256" in source and "traceBound_of_degeneracy" in source
(PORT / "CheckScanPowerEta.lean").write_text(source)
