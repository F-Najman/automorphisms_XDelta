"""Data modules for T₃ on S₂(Γ_Δ(44)), Table 1 row 19 (zero based).

Run from lean/ with `python3 -B certificates/opusbases/t1r19/generate.py`. Requires SymPy.
Writes Paper60/OpusBases/T1R19/{MinusData,Samples}.lean.

Δ = ⟨−1, 7⟩ ≤ (ℤ/44)ˣ has index two, and the relative diamond is δ = ⟨3⟩. The two eigenspaces of
δ on S₂(Γ_Δ(44)) are

* δ = 1: S₂(Γ₀(44)), with the basis `X44.base` = (η₁²η₁₁², η₂²η₂₂², η₄²η₄₄², 44a) of
  `Paper60.OpusBases.X44`, whose coefficient table `X44.jb` (q⁰ … q³⁶) is reused here;
* δ = −1: the four weight-two eta quotients with character (44/·) listed in `MINUS` (all such
  quotients with exponents in [−8, 8], found by `certificates/opusbases/explore-t1/eta.sage`).

Since 3 ∉ Δ, ⟨3⟩ = δ = ±1 on the two families, and aₙ(T₃f) = a₃ₙ(f) ± 3·[3 ∣ n]·a_{n/3}(f).
The script computes the sample columns (the pivots of the coefficient matrix), the scaled inverse
of the sample matrix, the matrix of T₃ on each family and its powers, and checks the annihilators
(T − 1)(T + 1) on the plus family and T² + 3 on the minus family. Python only generates data;
Lean checks every claim (`decide +kernel`).
"""
from math import gcd
from pathlib import Path
import sys
import sympy as s

root = Path.cwd()
sys.path.insert(0, str(root / "certificates/residual"))
from generate import packed_jet, euler_step, vec  # noqa: E402

N, p = 44, 3
DIVS = [1, 2, 4, 11, 22, 44]
GENS = (-1, 7, 1, 1, 3)  # −1, the three Table 1 generators of row 19, and δ = 3
PLUS = [(2, 0, 0, 2, 0, 0), (0, 2, 0, 0, 2, 0), (0, 0, 2, 0, 0, 2)]  # the eta part of X44.base
MINUS = [(0, 0, 1, 4, -2, 1), (1, -2, 4, 1, 0, 0), (1, 0, 0, 1, -2, 4), (4, -2, 1, 0, 0, 1)]
PLUS_ANN, PLUS_ANNOP = [-1, 0, 1], "(T - 1) * (T + 1)"
MINUS_ANN, MINUS_ANNOP = [3, 0, 1], "T ^ 2 + 3"
X44_PREC = 37  # X44.jb is checked for n < 37

# --- Δ and the characters ------------------------------------------------------------------------
S = {1}
while True:
    new = S | {x * y % N for x in S for y in (N - 1, 7)}
    if new == S:
        break
    S = new
units = [u for u in range(N) if gcd(u, N) == 1]
assert sorted(S) == [1, 5, 7, 9, 19, 25, 35, 37, 39, 43] and 2 * len(S) == len(units)
assert p not in S and p * p % N in S


def char_values(r):
    return [int(s.prod([s.kronecker_symbol(d, u) ** (e % 2) for d, e in zip(DIVS, r)]))
            for u in GENS]


def orders(r):
    return [sum(s.Rational(N * e * gcd(c, d) ** 2, 24 * d * gcd(N, c * c)) for d, e in zip(DIVS, r))
            for c in DIVS]


def eta_any(r, P):
    """The q-expansion through q^P of the eta quotient r (any weight)."""
    f = [0] * (P + 1)
    f[sum(d * e for d, e in zip(DIVS, r)) // 24] = 1
    for d, e in zip(DIVS, r):
        for _ in range(abs(e)):
            for n in range(d, P + 1, d):
                if e > 0:
                    for j in range(P, n - 1, -1):
                        f[j] -= f[j - n]
                else:
                    for j in range(n, P + 1):
                        f[j] += f[j - n]
    return f


def jet(r, P):
    """The q-expansion of the weight-two cusp eta quotient r through q^P."""
    assert len(r) == len(DIVS) and sum(r) == 4
    assert sum(d * e for d, e in zip(DIVS, r)) % 24 == 0
    assert sum((N // d) * e for d, e in zip(DIVS, r)) % 24 == 0
    assert all(t > 0 for t in orders(r))
    return eta_any(r, P)


for r in PLUS:
    assert char_values(r) == [1, 1, 1, 1, 1], r
for r in MINUS:
    assert char_values(r) == [1, 1, 1, 1, -1], r

# --- the plus family: X44.base -------------------------------------------------------------------
LEG11 = [0, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1]  # X44.chiZ


def e_coeff(n):
    """X44.eZ: the coefficients of E = 2E₁^(1,χ)(2τ), χ = (·/11)."""
    if n == 0:
        return 1
    if n % 2:
        return 0
    m = n // 2
    return 2 * sum(LEG11[d % 11] for d in range(1, m + 1) if m % d == 0)


P_PLUS = X44_PREC - 1
w = eta_any((0, 1, 0, 0, 1, 0), P_PLUS)
newform = [sum(w[a] * e_coeff(n - a) for a in range(n + 1)) for n in range(P_PLUS + 1)]
assert newform[:6] == [0, 1, 0, 1, 0, -3]  # 44a = q + q³ − 3q⁵ + …
plus_jets = [jet(r, P_PLUS) for r in PLUS] + [newform]


def family(jets, sign, P):
    m = len(jets)
    J = s.Matrix(jets).T  # rows: coefficients, columns: forms
    sample = list(J.T.rref()[1])
    assert len(sample) == m
    assert p * max(sample) <= P
    Cm = J.extract(sample, list(range(m)))
    assert Cm.det() != 0
    T = s.Matrix(P // p + 1, m, lambda n, j: J[p * n, j] + (sign * p * J[n // p, j] if n % p == 0 else 0))
    M = Cm.inv() * T.extract(sample, list(range(m)))
    assert J[:T.rows, :] * M == T, "T_p does not preserve the span on the available coefficients"
    assert all(v.q == 1 for v in M)
    return sample, Cm, M


p_sample, p_Cm, p_M = family(plus_jets, 1, P_PLUS)
assert sum((c * p_M ** k for k, c in enumerate(PLUS_ANN)), s.zeros(4)) == s.zeros(4)
# the minus precision: three times the largest sample, from a long jet
long_minus = [jet(r, 2 * N) for r in MINUS]
m_sample0 = list(s.Matrix(long_minus).rref()[1])
P_MINUS = p * max(m_sample0)
minus_jets = [jet(r, P_MINUS) for r in MINUS]
m_sample, m_Cm, m_M = family(minus_jets, -1, P_MINUS)
assert m_sample == m_sample0
assert sum((c * m_M ** k for k, c in enumerate(MINUS_ANN)), s.zeros(4)) == s.zeros(4)
# T₃ preserves the minus span on all coefficients through 2N (a sanity check, not a Lean premise)
_, _, m_M_long = family([jet(r, p * 2 * N) for r in MINUS], -1, p * 2 * N)
assert m_M_long == m_M
# the eight forms are independent (dim S₂(Γ_Δ(44)) = 8)
assert s.Matrix(plus_jets + [jet(r, P_PLUS) for r in MINUS]).rank() == 8
print("plus", p_sample, p_M.tolist())
print("minus", m_sample, P_MINUS, m_M.tolist())

out = root / "Paper60/OpusBases/T1R19"
out.mkdir(parents=True, exist_ok=True)

# --- MinusData.lean ------------------------------------------------------------------------------
ords = [sum(a * b for a, b in zip(r, DIVS)) // 24 for r in MINUS]
data = f"""import Paper60.EtaEulerExpansion
import Paper60.SectionSeven.ResidualPackedEta

/-! # The four minus eta quotients of level 44, Table 1 row 19

Generated by `certificates/opusbases/t1r19/generate.py`. Exponents in divisor order
{", ".join(map(str, DIVS))}; the four quotients have weight two and character (44/·), which is
trivial on Δ = ⟨−1, 7⟩ and −1 at 3. Their q-expansions through q^{P_MINUS} are checked stage by stage:
every division is checked by multiplying the proposed jet by the Euler factor with constant
term one. -/

namespace Paper60.OpusBases.T1R19
open Paper60.SectionSeven.Residual
open PowerSeries

set_option maxHeartbeats 0
set_option maxRecDepth 8000

def minusExponent (i : Fin 4) (d : ℕ) : ℤ :=
  match d with
"""
for d, col in zip(DIVS, zip(*MINUS)):
    data += f"  | {d} => {vec(col)} i\n"
data += f"""  | _ => 0

def minusOrder : Fin 4 → ℕ := {vec(ords)}

theorem minus_order_infinity :
    ∀ i : Fin 4, ∑ d ∈ ({N} : ℕ).divisors, (d : ℤ) * minusExponent i d =
      24 * (minusOrder i : ℤ) := by
  decide +kernel

noncomputable def minusSeries (i : Fin 4) : PowerSeries ℤ :=
  etaEulerSeries {N} (minusExponent i) (minusOrder i)

private def ds : List ℕ := [{",".join(map(str, DIVS))}]
"""
final = []
for i, e in enumerate(MINUS):
    row = [int(j == ords[i]) for j in range(P_MINUS + 1)]
    names = [f"(jetMonomial (minusOrder {i}))"]
    chks = []
    for j, (d, pos) in enumerate([(d, a > 0) for d, a in zip(DIVS, e) for _ in range(abs(a))]):
        row = euler_step(row, d, pos)
        names.append(f"minus{i}_{j}")
        a, b = names[-2:] if pos else names[-2:][::-1]
        data += f"""private def {names[-1]} : PackedJet := {packed_jet(row)}
private theorem minuscheck{i}_{j} : ∀ n : Fin {P_MINUS + 1}, sparseCoefficient {d} {a} n = {b} n := by
  decide +kernel
"""
        chks.extend(["by decide", f"minuscheck{i}_{j}"])
    data += f"""private theorem minusRow{i} (n : ℕ) (hn : n ≤ {P_MINUS}) :
    coeff n (minusSeries {i}) = {names[-1]} n :=
  etaCoeff_of_stages (precision := {P_MINUS}) (N := {N}) (by decide)
    ds (minusExponent {i}) (minusOrder {i}) (by decide) (by decide)
    [{", ".join(names[1:-1])}] {names[-1]} ⟨{", ".join(chks)}, trivial⟩ n hn

"""
    final.append(names[-1])
    assert row == minus_jets[i]
data += f"""def minusJet : Fin 4 → ℕ → ℤ := {vec(final)}

theorem minusJet_coeff (i : Fin 4) (n : Fin {P_MINUS + 1}) :
    coeff n.val (minusSeries i) = minusJet i n.val := by
  have hn : n.val ≤ {P_MINUS} := by omega
  fin_cases i
"""
data += "".join(f"  · exact minusRow{i} _ hn\n" for i in range(4))
data += """
end Paper60.OpusBases.T1R19

#print axioms Paper60.OpusBases.T1R19.minusJet_coeff
"""


# --- Samples.lean --------------------------------------------------------------------------------
def mat(X):
    return vec(vec(row) for row in X.tolist())


samples = f"""import Paper60.OpusBases.T1R19.MinusData
import Paper60.OpusBases.X44.Data

/-! # Sample certificates for T₃ on S₂(Γ_Δ(44)), Table 1 row 19

Generated by `certificates/opusbases/t1r19/generate.py`. `Plus` is the basis `X44.base` of
S₂(Γ₀(44)) with its coefficient table `X44.jb` (q⁰ … q³⁶); `Minus` is the four eta quotients of
`MinusData` (q⁰ … q^{P_MINUS}). `atP i k` is the coefficient of `q^n`, `n = sample k`, in T₃ of the
`i`-th form, computed with ⟨3⟩ = δ = +1 on the plus family and −1 on the minus family:
aₙ(T₃f) = a₃ₙ(f) ± 3·[3 ∣ n]·a_{{n/3}}(f). -/

namespace Paper60.OpusBases.T1R19
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8000
"""
scales = {}
for Name, sample, Cm, M, prec, jetdef, sign, ann, annop in [
        ("Plus", p_sample, p_Cm, p_M, X44_PREC, "X44.jb i k.val", "", PLUS_ANN, PLUS_ANNOP),
        ("Minus", m_sample, m_Cm, m_M, P_MINUS + 1, "minusJet i k.val", "-", MINUS_ANN, MINUS_ANNOP)]:
    inv = Cm.T.inv()
    scale = s.ilcm(*[v.q for v in inv])
    scales[Name] = scale
    dd = len(ann) - 1
    pows = [M ** k for k in range(dd + 1)]
    samples += f"""
namespace {Name}

def jet (i : Fin 4) (k : Fin {prec}) : ℤ := {jetdef}

def sample : Fin 4 → Fin {prec} := {vec(sample)}

def sampleInv : Fin 4 → Fin 4 → ℤ :=
  {mat(scale * inv)}

theorem independent_samples : ∀ i j, ∑ k, jet i (sample k) * sampleInv k j =
    if i = j then {scale} else 0 := by
  decide +kernel

def atP (i k : Fin 4) : ℤ :=
  let n := (sample k).val
  if h : {p} * n < {prec} then
    jet i ⟨{p} * n, h⟩ + if {p} ∣ n then {sign}{p} * jet i (Fin.ofNat {prec} (n / {p})) else 0
  else 0

theorem sample_bound : ∀ k, {p} * (sample k).val < {prec} := by decide +kernel

/-- The matrix of T₃ on the {Name.lower()} forms: `T₃ fᵢ = ∑ⱼ heckeMat j i • fⱼ`. -/
def heckeMat : Fin 4 → Fin 4 → ℤ :=
  {mat(M)}

/-- The powers `heckeMat ^ k`, `k ≤ {dd}`. -/
def heckePow : Fin {dd + 1} → Fin 4 → Fin 4 → ℤ :=
  {vec(mat(X) for X in pows)}

theorem heckePow_zero : ∀ i j, heckePow 0 i j = if i = j then 1 else 0 := by
  decide +kernel

theorem heckePow_succ : ∀ (k : Fin {dd}) i j,
    heckePow k.succ i j = ∑ l, heckePow k.castSucc i l * heckeMat l j := by
  decide +kernel

/-- The coefficients of the {Name.lower()} annihilator `{annop}`, in ascending order. -/
def annCoeff : Fin {dd + 1} → ℤ := {vec(ann)}

theorem annihilator : ∀ i j, ∑ k, annCoeff k * heckePow k i j = 0 := by
  decide +kernel

/-- T₃ acts on the {Name.lower()} forms through `heckeMat`, on the sample coefficients. -/
theorem hecke_samples : ∀ i k, ∑ j, heckeMat j i * jet j (sample k) = atP i k := by
  decide +kernel

end {Name}
"""
samples += """
end Paper60.OpusBases.T1R19

#print axioms Paper60.OpusBases.T1R19.Plus.independent_samples
#print axioms Paper60.OpusBases.T1R19.Plus.annihilator
#print axioms Paper60.OpusBases.T1R19.Plus.hecke_samples
#print axioms Paper60.OpusBases.T1R19.Minus.independent_samples
#print axioms Paper60.OpusBases.T1R19.Minus.annihilator
#print axioms Paper60.OpusBases.T1R19.Minus.hecke_samples
"""
(out / "MinusData.lean").write_text(data, encoding="utf-8")
(out / "Samples.lean").write_text(samples, encoding="utf-8")
print("ok", "P_MINUS", P_MINUS, "scales", scales)
