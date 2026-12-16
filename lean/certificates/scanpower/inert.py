"""Generate the eta-quotient certificates for the common inert primes.

Run python3 -B certificates/scanpower/inert.py from lean/ with SymPy.
The packed Euler products, Sturm tests and degeneracy ranks are checked
again inside Lean. The only imported generator is the project's own.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import importlib.util

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1] / "companions" / "ogg-port"
spec = importlib.util.spec_from_file_location("residual", HERE.parent / "residual/generate.py")
residual = importlib.util.module_from_spec(spec)
spec.loader.exec_module(residual)


def certificate(m, p, exponents, weights, targets=()):
    with TemporaryDirectory() as tmp:
        residual.OUTPUT = Path(tmp)
        ident = residual.certificates(m, p, exponents, weights, targets)
        text = (residual.OUTPUT / f"Residual{ident}.lean").read_text()
    ident2 = f"Inert{m}T{p}"
    text = text.replace(ident, ident2)
    text = text.replace("certificates/residual/generate.py", "certificates/scanpower/inert.py")
    return ident2, text


def eigenform(m, value, exponents, weights, p=23):
    name, src = certificate(m, p, exponents, [weights])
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
    (PORT / f"CheckScan{name}.lean").write_text(src.replace(end, proof + end))


def trace(m, p, exponents, weights, targets, bound):
    name, src = certificate(m, p, exponents, weights, targets)
    src = src.replace("import Paper60.SectionSeven.ResidualMatrix", "import CheckScanPowerTransfer")
    src = src.replace("strictTrace_of_degeneracy", "traceBound_of_degeneracy")
    for n in targets:
        line = f"theorem strictTrace{n} : HasStrictTrace {n}"
        assert line in src
        src = src.replace(line, f"theorem lowerBound{n} :\n"
                          f"    (({bound} : ℤ) : ℝ) ≤ (LinearMap.trace ℂ _ (heckeGamma0 {n} {p} ^ 2)).re")
    end = f"end Paper60.SectionSeven.Residual.{name}"
    reports = "".join(f"#print axioms lowerBound{n}\n" for n in targets)
    (PORT / f"CheckScan{name}.lean").write_text(src.replace(end, reports + "\n" + end))


eigenform(24, -8, [[0, 1, 0, 1, 1, 0, 1, 0]], [1])
eigenform(48, 8, [
    [0, 0, 0, 1, 0, 1, 1, 0, 1, 0],
    [-2, 4, 2, 0, -2, 0, 2, 0, 0, 0],
], [-2, 1])
eigenform(72, 8, [
    [0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
    [-1, 0, 3, 1, 0, 0, 0, 1, 0, 0, 0, 0],
], [-1, -9, -4, 4])

trace(11, 2, [[2, 2]], [[1]], [363], 12)
trace(63, 5, [
    [0, 2, 0, 0, 2, 0],
    [-1, 4, 1, -1, 0, 1],
    [1, 0, -1, 1, 4, -1],
], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [378, 441, 567], 56)

eigenform(15, -4, [[1, 1, 1, 1]], [1], p=11)
eigenform(54, 3, [
    [0, 0, 2, 0, 2, 0, 0, 0],
    [0, 0, 0, 2, 0, 2, 0, 0],
    [-1, 2, 0, 2, 1, 0, 0, 0],
    [2, -1, 2, 0, 0, 1, 0, 0],
], [-1, 2, -2, 1], p=11)


def plane():
    name, src = certificate(81, 11, [[0, 1, 2, 1, 0], [0, -1, 6, -1, 0]], [[0, -2], [1, 0]])
    end = f"end Paper60.SectionSeven.Residual.{name}"
    proof = """theorem plane :
    ∃ F G : SH (Gamma0 81), heckeGamma0 81 11 F = ((12 : ℝ) : ℂ) • G ∧
      heckeGamma0 81 11 G = F ∧ coeffLin 81 1 F ≠ 0 ∧ coeffLin 81 1 G = 0 := by
  refine ⟨family 0, family 1, ?_, ?_, ?_, ?_⟩
  · simpa [A, Fin.sum_univ_two] using action 0
  · simpa [A, Fin.sum_univ_two] using action 1
  · rw [coeff_family 0 1 (by decide)]
    exact_mod_cast (by decide +kernel : q 0 1 ≠ 0)
  · rw [coeff_family 1 1 (by decide)]
    exact_mod_cast (by decide +kernel : q 1 1 = 0)

#print axioms plane

"""
    (PORT / f"CheckScan{name}.lean").write_text(src.replace(end, proof + end))


plane()
