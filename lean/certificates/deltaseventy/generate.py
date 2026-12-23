"""Generate individual eigenform witnesses. Run with python3 -B from lean/.

The packed Euler products, action through the Sturm bound and nonzero
coefficients are verified by the Lean kernel.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import importlib.util

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1] / "companions" / "ogg-port"
spec = importlib.util.spec_from_file_location("residual", HERE.parent / "residual/generate.py")
residual = importlib.util.module_from_spec(spec)
spec.loader.exec_module(residual)


def eigenform(m, p, value, exponents, weights):
    with TemporaryDirectory() as tmp:
        residual.OUTPUT = Path(tmp)
        ident = residual.certificates(m, p, exponents, [weights], [])
        src = (residual.OUTPUT / f"Residual{ident}.lean").read_text()
    name = f"DeltaSeventy{m}T{p}"
    src = src.replace(ident, name)
    src = src.replace("certificates/residual/generate.py", "certificates/deltaseventy/generate.py")
    end = f"end Paper60.SectionSeven.Residual.{name}"
    assert src.count(end) == 1
    proof = f"""theorem eigen :
    ∃ f : SH (Gamma0 {m}), f ≠ 0 ∧ heckeGamma0 {m} {p} f = (({value} : ℝ) : ℂ) • f := by
  refine ⟨family 0, ?_, ?_⟩
  · intro hz
    have hc := coeff_family 0 1 (by decide)
    rw [hz, map_zero] at hc
    exact (by decide +kernel : q 0 1 ≠ 0) (by exact_mod_cast hc.symm)
  · simpa [A, Fin.sum_univ_one] using action 0

#print axioms eigen

"""
    (PORT / f"Check{name}.lean").write_text(src.replace(end, proof + end))


eigenform(54, 23, 6, [
    [0, 0, 2, 0, 2, 0, 0, 0],
    [0, 0, 0, 2, 0, 2, 0, 0],
    [2, -1, 2, 0, 0, 1, 0, 0],
    [-1, 2, 0, 2, 1, 0, 0, 0],
], [1, -2, -1, 2])
eigenform(128, 23, 4, [
    [0, 2, 1, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 1, 2, 0],
], [-1, 8])
