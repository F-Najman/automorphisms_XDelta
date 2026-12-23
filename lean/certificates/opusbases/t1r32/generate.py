"""Data modules for T₁₁ on S₂(Γ_Δ(69)), Table 1 row 32 (zero based).

Run from lean/ with `python3 -I -B certificates/opusbases/t1r32/generate.py`. Requires SymPy.
Writes Paper60/OpusBases/T1R32/{ProdData,Samples}.lean.

Δ = ⟨−1, 44⟩ ≤ (ℤ/69)ˣ has index two and the relative diamond is δ = ⟨2⟩. The characters of
(ℤ/69)ˣ trivial on Δ are 1 and χ₆₉ = (−3/·)(−23/·), with χ₆₉(2) = −1. The good prime 11 lies in Δ.

* δ = 1: S₂(Γ₀(69)), with the coordinates `X69.y` (y₀ = 69a, y₁ … y₆ the echelon basis of the
  w₂₃ = −1 part) of `Paper60.OpusBases.X69`, whose table `X69.jy` (q⁰ … q³⁰⁰) is decoded from
  `Paper60/OpusBases/X69/Data.lean` (it is reused by Lean, not regenerated) and cross-checked
  here against an independent computation of y₁ … y₆ from eta and Eisenstein products.
* δ = −1: the four products W·F, W ∈ {W₁ = η(τ)η(23τ), W₃ = η(3τ)η(69τ)} (weight one,
  character (−23/·)), F ∈ {F₁ = 6E₁^{1,(−3/·)}(τ), F₂₃ = F₁(23τ)} (weight one, character (−3/·)),
  and U₃(W₁F₁), U₃(W₁F₂₃). The products have character χ₆₉ and vanish at every cusp because W does.

The script writes the tables of F₁, F₂₃ and of the four products through q³⁰⁰, the sample columns
and scaled inverses, the matrix of T₁₁ on the plus coordinates with its powers and the annihilator
(T − 4)(T² + 6T + 4), and the vanishing of the sample coefficients of T₁₁ on the minus family.
Python only generates data; Lean checks every claim (`decide +kernel`).
"""
from math import gcd
from pathlib import Path
import re
import sympy as s

root = Path.cwd()
N, P, L = 69, 11, 301  # level, Hecke prime, table length (q⁰ … q³⁰⁰, as in X69)

# --- Δ and the characters ------------------------------------------------------------------------
S = {1}
while True:
    new = S | {x * y % N for x in S for y in (N - 1, 44)}
    if new == S:
        break
    S = new
units = [u for u in range(N) if gcd(u, N) == 1]
assert sorted(S) == [1, 4, 5, 11, 13, 14, 16, 17, 20, 25, 31, 38, 44, 49, 52, 53, 55, 56, 58,
                     64, 65, 68]
assert 2 * len(S) == len(units) and 2 not in S and P in S


def leg23(d):
    return int(s.legendre_symbol(d % 23, 23)) if d % 23 else 0


def leg3(d):
    return [0, 1, -1][d % 3]


def chi69(d):
    return leg23(d) * leg3(d)


assert all(chi69(u) == 1 for u in S) and chi69(2) == -1
assert all(int(s.kronecker_symbol(-23, d)) == leg23(d) for d in range(1, 200))
assert all(int(s.kronecker_symbol(-3, d)) == leg3(d) for d in range(1, 200))


# --- q-expansions --------------------------------------------------------------------------------
def eta_prod(ds, shift, n_max):
    """q^shift ∏_{d ∈ ds} ∏_{n ≥ 1} (1 − q^{dn}) through q^{n_max}."""
    f = [0] * (n_max + 1)
    f[shift] = 1
    for d in ds:
        for n in range(d, n_max + 1, d):
            for j in range(n_max, n - 1, -1):
                f[j] -= f[j - n]
    return f


def conv(a, b):
    return [sum(a[k] * b[n - k] for k in range(n + 1)) for n in range(len(a))]


def eis(t, const, scale, chi):
    """const + scale Σ_{m ≥ 1} (Σ_{d ∣ m} χ(d)) q^{tm}."""
    return [const if n == 0 else
            (scale * sum(chi(d) for d in range(1, n // t + 1) if (n // t) % d == 0)
             if n % t == 0 else 0)
            for n in range(L)]


W1 = eta_prod([1, 23], 1, L - 1)
W3 = eta_prod([3, 69], 3, L - 1)
E1 = eis(1, 3, 2, leg23)
E3 = eis(3, 3, 2, leg23)
F1 = eis(1, 1, 6, leg3)
F23 = eis(23, 1, 6, leg3)
assert F1[:8] == [1, 6, 0, 6, 6, 0, 0, 12]  # the theta series of the A₂ lattice
Q = [conv(W1, F1), conv(W1, F23), conv(W3, F1), conv(W3, F23)]
QNAMES = ["W₁F₁", "W₁F₂₃", "W₃F₁", "W₃F₂₃"]
assert Q[0][:4] == [0, 1, 5, -7] and Q[1][:4] == [0, 1, -1, -1]


# --- the X69 tables (decoded from the Lean data, cross-checked) ----------------------------------
def decode(w, v, n):
    return ((v >> (w * n)) % (1 << w)) - (1 << (w - 1))


def lean_table(path, name):
    text = (root / path).read_text(encoding="utf-8")
    m = re.search(rf"def {name} : ℕ → ℤ := \(decode (\d+) (0x[0-9a-f]+)\)", text)
    assert m, name
    w, v = int(m.group(1)), int(m.group(2), 16)
    return [decode(w, v, n) for n in range(L)]


assert lean_table("Paper60/OpusBases/X69/ProdData.lean", "jW1") == W1
assert lean_table("Paper60/OpusBases/X69/ProdData.lean", "jW3") == W3
assert lean_table("Paper60/OpusBases/X69/ProdData.lean", "jE1") == E1
assert lean_table("Paper60/OpusBases/X69/ProdData.lean", "jE3") == E3
JY = [lean_table("Paper60/OpusBases/X69/Data.lean", f"jy{j}") for j in range(7)]
# y₁ … y₆ from the six products (YC, YD of X69.Data; their last column is 0 for j ≥ 1)
prods6 = [conv(W1, W1), conv(W1, W3), conv(W3, W3), conv(W1, E1), conv(W1, E3), conv(W3, E1)]
YC = [[4, 12, 54, 7, -1, 4], [8, 24, 54, 5, -5, 2], [-2, 0, 9, 1, -1, 1], [2, 12, 0, -1, 1, 2],
      [2, -6, -18, -1, 1, 2], [0, 0, 1, 0, 0, 0]]
YD = [18, 18, 9, 18, 18, 1]
for j in range(1, 7):
    comb = [sum(c * b[n] for c, b in zip(YC[j - 1], prods6)) for n in range(L)]
    assert comb == [YD[j - 1] * a for a in JY[j]], j
    assert JY[j][1:7] == [int(k == j) for k in range(1, 7)]
# y₀ = 69a: normalized, multiplicative at the primes through 300 that the table reaches
assert JY[0][:8] == [0, 1, 1, 1, -1, 0, 1, -2]
for m in range(2, L):
    for n in range(2, L):
        if m * n < L and gcd(m, n) == 1:
            assert JY[0][m * n] == JY[0][m] * JY[0][n]
assert JY[0][P] == 4

# --- the plus family: T₁₁ on X69.y --------------------------------------------------------------
PLUS_SAMPLE = [1, 2, 3, 4, 5, 6, 7]  # X69.ySample
plus_C = s.Matrix(7, 7, lambda k, i: JY[i][PLUS_SAMPLE[k]])
assert plus_C.det() != 0
plus_T = s.Matrix(7, 7, lambda k, i: JY[i][P * PLUS_SAMPLE[k]])  # 11 ∤ sample
plus_M = plus_C.inv() * plus_T  # T₁₁ yᵢ = Σⱼ M[j, i] yⱼ
assert all(v.q == 1 for v in plus_M)
# T₁₁ preserves the span on every coefficient the table reaches (a sanity check)
for n in range(1, (L - 1) // P + 1):
    for i in range(7):
        lhs = JY[i][P * n] + (P * JY[i][n // P] if n % P == 0 else 0)
        assert lhs == sum(plus_M[j, i] * JY[j][n] for j in range(7)), (n, i)
x = s.symbols("x")
assert s.factor(plus_M.charpoly(x).as_expr()) == (x - 4) ** 3 * (x ** 2 + 6 * x + 4) ** 2
PLUS_ANN = [-16, -20, 2, 1]  # (x − 4)(x² + 6x + 4) = x³ + 2x² − 20x − 16
assert s.expand((x - 4) * (x ** 2 + 6 * x + 4)) == sum(c * x ** k for k, c in enumerate(PLUS_ANN))
plus_pows = [plus_M ** k for k in range(4)]
assert sum((c * plus_pows[k] for k, c in enumerate(PLUS_ANN)), s.zeros(7)) == s.zeros(7)

# --- the minus family ----------------------------------------------------------------------------
U3 = [[q[3 * n] if 3 * n < L else None for n in range(L)] for q in Q[:2]]
assert U3[0][:4] == [0, -7, -11, 0]
# U₃(W₃F) = W₁F, so only U₃(W₁F₁), U₃(W₁F₂₃) are new
assert all(Q[2][3 * n] == Q[0][n] and Q[3][3 * n] == Q[1][n] for n in range(L // 3))
MINUS = Q + U3
MINUS_SAMPLE = [1, 2, 3, 4, 6, 8]
M_PREC = P * max(MINUS_SAMPLE)  # 88: coefficients needed for the T₁₁ test
assert 3 * M_PREC < L
minus_C = s.Matrix(6, 6, lambda k, i: MINUS[i][MINUS_SAMPLE[k]])
assert minus_C.det() != 0
# T₁₁ kills the minus family on the samples (11 ∤ sample, so aₙ(T₁₁ f) = a₁₁ₙ(f))
assert all(MINUS[i][P * n] == 0 for i in range(6) for n in MINUS_SAMPLE)
assert all(n % P for n in MINUS_SAMPLE + PLUS_SAMPLE)
# sanity: T₁₁ vanishes on the minus family on every coefficient the tables reach
assert all(MINUS[i][P * n] == 0 for i in range(6) for n in range(1, (L - 1) // (3 * P) + 1))
# the thirteen forms are independent (dim S₂(Γ_Δ(69)) = 13)
allrows = [row[:40] for row in JY] + [row[:40] for row in MINUS]
assert s.Matrix(allrows).rank() == 13


def scaled_inverse(C):
    inv = C.T.inv()
    scale = s.ilcm(*[v.q for v in inv])
    return scale, scale * inv


m_scale, m_inv = scaled_inverse(minus_C)
print("plus heckeMat", plus_M.tolist())
print("minus sample", MINUS_SAMPLE, "scale", m_scale)


# --- Lean output ---------------------------------------------------------------------------------
def packed_jet(coefficients):
    width = max((abs(a).bit_length() for a in coefficients), default=0) + 1
    offset = 1 << (width - 1)
    value = sum((a + offset) << (width * j) for j, a in enumerate(coefficients))
    return f"(decode {width} {hex(value)})"


def vec(items):
    return "![" + ", ".join(str(a) for a in items) + "]"


def mat(X):
    return vec(vec(row) for row in X.tolist())


def check(name, lhs, rhs):
    return (f"theorem {name} : ∀ n < {L}, {lhs} n = {rhs} n :=\n"
            f"  of_allRange (by decide +kernel : allRange {L} ({lhs}) ({rhs}) = true)\n")


out = root / "Paper60/OpusBases/T1R32"
out.mkdir(parents=True, exist_ok=True)

prod = f"""import Paper60.OpusBases.X69.ProdData

/-! # Weight-one tables with the character (−3/·), and four products, Table 1 row 32

Generated by `certificates/opusbases/t1r32/generate.py`. `fZ t n` are the coefficients of
`F_t = 6E₁^{{1,(−3/·)}}(tτ) = 1 + 6 Σ_{{m ≥ 1}} (Σ_{{d ∣ m}} (−3/d)) q^{{tm}}`, `t = 1, 23`, and `jQ0 … jQ3`
are the Cauchy products `W₁F₁, W₁F₂₃, W₃F₁, W₃F₂₃` with the eta tables `X69.jW1`, `X69.jW3`, all as
packed tables through `q^{L - 1}`. -/

namespace Paper60.OpusBases.T1R32
open Paper60.SectionSeven.Residual
open Paper60.OpusBases.X69 (allRange of_allRange conv jW1 jW3)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The character `(−3/d) = (d/3)`. -/
def chi3Z (d : ℕ) : ℤ :=
  (![0, 1, -1] : Fin 3 → ℤ) ⟨d % 3, Nat.mod_lt _ (by norm_num)⟩

/-- `Σ_{{d ∣ m}} (−3/d)`. -/
def div3Z (m : ℕ) : ℤ := ∑ d ∈ m.divisors, chi3Z d

/-- The coefficients of `F_t = 6E₁^{{1,(−3/·)}}(tτ)`. -/
def fZ (t n : ℕ) : ℤ := if n = 0 then 1 else if t ∣ n then 6 * div3Z (n / t) else 0

/-- `F₁ = 6E₁^{{1,(−3/·)}}(τ)`. -/
def jF1 : ℕ → ℤ := {packed_jet(F1)}

/-- `F₂₃ = 6E₁^{{1,(−3/·)}}(23τ)`. -/
def jF23 : ℕ → ℤ := {packed_jet(F23)}

{check("jF1_check", "fZ 1", "jF1")}
{check("jF23_check", "fZ 23", "jF23")}
"""
PN = ["jW1 jF1", "jW1 jF23", "jW3 jF1", "jW3 jF23"]
for k in range(4):
    prod += f"/-- `{QNAMES[k]}`. -/\ndef jQ{k} : ℕ → ℤ := {packed_jet(Q[k])}\n\n"
    prod += check(f"jQ{k}_check", f"conv {PN[k]}", f"jQ{k}") + "\n"
prod += """end Paper60.OpusBases.T1R32
"""

samples = f"""import Paper60.OpusBases.T1R32.ProdData
import Paper60.OpusBases.X69.RankData

/-! # Sample certificates for T₁₁ on S₂(Γ_Δ(69)), Table 1 row 32

Generated by `certificates/opusbases/t1r32/generate.py`.

* `Plus`: the coordinates `X69.y` of S₂(Γ₀(69)) with the table `X69.jy`, sampled at `X69.ySample`
  (= 1, …, 7; independence is `X69.yCheck`). `heckeMat` is the matrix of T₁₁
  (`T₁₁ yᵢ = Σⱼ heckeMat j i • yⱼ`), checked on the samples: since 11 ∤ n,
  `aₙ(T₁₁ f) = a₁₁ₙ(f)`. Its characteristic polynomial is (x − 4)³(x² + 6x + 4)², and
  `annCoeff` = (x − 4)(x² + 6x + 4) = x³ + 2x² − 20x − 16 kills it.
* `Minus`: the six forms `W₁F₁, W₁F₂₃, W₃F₁, W₃F₂₃, U₃(W₁F₁), U₃(W₁F₂₃)` with the tables `jet`
  (aₙ(U₃f) = a₃ₙ(f)), sampled at `sample`; all coefficients a₁₁ₙ, n a sample, vanish. -/

namespace Paper60.OpusBases.T1R32
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8000

namespace Plus

open Paper60.OpusBases.X69 (jy ySample)

/-- The matrix of T₁₁ on the plus coordinates: `T₁₁ yᵢ = ∑ⱼ heckeMat j i • yⱼ`. -/
def heckeMat : Fin 7 → Fin 7 → ℤ :=
  {mat(plus_M)}

/-- The powers `heckeMat ^ k`, `k ≤ 3`. -/
def heckePow : Fin 4 → Fin 7 → Fin 7 → ℤ :=
  {vec(mat(X) for X in plus_pows)}

theorem heckePow_zero : ∀ i j, heckePow 0 i j = if i = j then 1 else 0 := by
  decide +kernel

theorem heckePow_succ : ∀ (k : Fin 3) i j,
    heckePow k.succ i j = ∑ l, heckePow k.castSucc i l * heckeMat l j := by
  decide +kernel

/-- The coefficients of `(T − 4)(T² + 6T + 4) = T³ + 2T² − 20T − 16`, in ascending order. -/
def annCoeff : Fin 4 → ℤ := {vec(PLUS_ANN)}

theorem annihilator : ∀ i j, ∑ k, annCoeff k * heckePow k i j = 0 := by
  decide +kernel

theorem sample_coprime : ∀ k, ¬ {P} ∣ ySample k := by decide

theorem sample_bound : ∀ k, {P} * ySample k < {L} := by decide

/-- T₁₁ acts on the plus coordinates through `heckeMat`, on the sample coefficients. -/
theorem hecke_samples : ∀ i k, ∑ j, heckeMat j i * jy j (ySample k) = jy i ({P} * ySample k) := by
  decide +kernel

end Plus

namespace Minus

/-- The tables of `W₁F₁, W₁F₂₃, W₃F₁, W₃F₂₃, U₃(W₁F₁), U₃(W₁F₂₃)`. -/
def jet : Fin 6 → ℕ → ℤ :=
  ![jQ0, jQ1, jQ2, jQ3, fun n ↦ jQ0 (3 * n), fun n ↦ jQ1 (3 * n)]

def sample : Fin 6 → ℕ := {vec(MINUS_SAMPLE)}

def sampleInv : Fin 6 → Fin 6 → ℤ :=
  {mat(m_inv)}

theorem independent_samples : ∀ i j, ∑ k, jet i (sample k) * sampleInv k j =
    if i = j then {m_scale} else 0 := by
  decide +kernel

theorem sample_coprime : ∀ k, ¬ {P} ∣ sample k := by decide

theorem sample_le : ∀ k, sample k ≤ {max(MINUS_SAMPLE)} := by decide

/-- T₁₁ kills the minus forms on the sample coefficients. -/
theorem hecke_samples : ∀ i k, jet i ({P} * sample k) = 0 := by
  decide +kernel

end Minus

end Paper60.OpusBases.T1R32

#print axioms Paper60.OpusBases.T1R32.Plus.annihilator
#print axioms Paper60.OpusBases.T1R32.Plus.hecke_samples
#print axioms Paper60.OpusBases.T1R32.Minus.independent_samples
#print axioms Paper60.OpusBases.T1R32.Minus.hecke_samples
"""
(out / "ProdData.lean").write_text(prod, encoding="utf-8")
(out / "Samples.lean").write_text(samples, encoding="utf-8")
print("ok")
