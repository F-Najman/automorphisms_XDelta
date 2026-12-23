"""Generate the Lean certificates for odd levels from the §7 residual checker.
Run python3 -B certificates/deltaodd/generate.py from lean/ with SymPy.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import importlib.util
HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1] / "companions" / "ogg-port"
spec = importlib.util.spec_from_file_location("residual", HERE.parent / "residual/generate.py")
residual = importlib.util.module_from_spec(spec)
spec.loader.exec_module(residual)

# The eigenvalue 2 supplies the strict improvement above the nine
# independent copies of eigenvalue ±4 certified in CheckDeltaOddTwists.
exponents = [[1, 1, 1, 1, 0, 0], [1, 0, 1, 1, 0, 1],
             [0, 1, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1]]
with TemporaryDirectory() as tmp:
    residual.OUTPUT = Path(tmp)
    ident = residual.certificates(75, 11, exponents, [[1, 3, 3, 5]], [])
    src = (residual.OUTPUT / f"Residual{ident}.lean").read_text()
name = "DeltaOdd75T11"
src = src.replace(ident, name)
src = src.replace("certificates/residual/generate.py", "certificates/deltaodd/generate.py")
end = f"end Paper60.SectionSeven.Residual.{name}"
proof = """theorem eigen :
    ∃ f : SH (Gamma0 75), f ≠ 0 ∧ heckeGamma0 75 11 f = (2 : ℂ) • f := by
  refine ⟨family 0, ?_, ?_⟩
  · intro hz
    have hc := coeff_family 0 1 (by decide)
    rw [hz, map_zero] at hc
    exact (by decide +kernel : q 0 1 ≠ 0) (by exact_mod_cast hc.symm)
  · simpa [A, Fin.sum_univ_one] using action 0

#print axioms eigen

"""
assert src.count(end) == 1
(PORT / f"Check{name}.lean").write_text(src.replace(end, proof + end))
