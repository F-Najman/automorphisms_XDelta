"""Hecke packages for index-two Table 1 rows, ported from Table 1 row 29 (level 60).

Run from lean/ with `python3 -B certificates/opusfour/heckerow.py ROW`. Requires SymPy. Writes
Paper60/OpusFour/Row<ROW>/{FormsData,FormsEuler,Samples,FormsModular,DimensionX,Hecke,Cover,
Assembly}.lean.

The data part is `level60.py` with parameters. The other modules are ported from the row-29 modules
(`Paper60/OpusFour/Row29/*.lean`): every replacement is asserted with its exact count, so a change
of the source fails loudly. Two points are not ports:

* `DimensionX`: the pole divisor is a sum of "layers" `∑_{x ∈ L} [x]`, where each layer `L` is
  the set of upstairs cusps over a set of denominators that is either entirely ramified or entirely
  unramified. The layers are chosen so that every cusp lies in `ord − 1` of them, where `ord` is the
  order of the denominator form in the local parameter of X; the total degree is 2g − 2.
* `Hecke`: if p ∈ Δ then ⟨p⟩ = 1 (proved as for row 21); if p ∉ Δ we take δ = p and ⟨p⟩ = δ.

The eta exponent rows and the Hecke data come from the packet `eta.json` of the Opus four-hour
handoff and are copied below. Python only generates data; Lean checks every claim.
"""
from math import gcd
from pathlib import Path
import json
import re
import sys
import sympy as s

root = Path.cwd()
sys.path.insert(0, str(root / "certificates/residual"))
from generate import packed_jet, euler_step, vec  # noqa: E402

# Numbers inserted into the ported text are written with protected digits, so that the
# replacement of the level 60 by N cannot touch them (e.g. the cusp label 60 at level 120).
PROT = "".join(chr(0x1D7CE + k) for k in range(10))
UNZ = str.maketrans(PROT, "0123456789")


def Z(v):
    return str(v).translate(str.maketrans("0123456789", PROT))


ROW = int(sys.argv[1])
CONFIGS = {
    15: dict(
        N=40, gens=(37, 31, 1), D=7, p=13, genus=7, g0=3, modcount=8, disc=40,
        gns="Paper60.OpusFour.Ramified40", gshort="Ramified40", gmod="Paper60.OpusFour.Ramified40",
        ram=(2, 4, 10, 20), den=2,
        layers=[(1, 8), (2, 4, 10, 20), (10, 20), (10, 20)],
        plus=[[0, 2, 0, 0, 0, 2, 0, 0], [0, 0, 2, 0, 0, 0, 2, 0], [1, 0, 0, -1, 1, 2, 2, -1]],
        minus=[[2, 1, -1, 0, 1, 0, 0, 1], [1, -1, 1, 1, 2, 0, 0, 0], [1, 0, 0, 1, 0, -1, 1, 2],
               [0, 0, 0, 2, 1, 1, -1, 1]],
        sq=4, sep="row15_commute"),
    28: dict(
        N=56, gens=(31, 29, 1), D=5, p=19, genus=9, g0=5, modcount=32, disc=28,
        gns="Paper60.OpusFour.Unramified56", gshort="Unramified56",
        gmod="Paper60.OpusFour.Unramified56", ram=(), den=2,
        layers=[(1, 2, 4, 7, 8, 14, 28, 56)],
        ann=[32, -4, -8, 1], annop="(T - 8) * (T ^ 2 - 4)", sep="row28_commute"),
    38: dict(
        N=120, gens=(7, 71, 61), D=13, p=13, genus=33, g0=17, modcount=64, disc=60,
        gns="Paper60.OpusFour.Unramified120", gshort="Unramified120",
        gmod="Paper60.OpusFour.Unramified120", ram=(), den=12,
        layers=[(1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120),
                (4, 8, 12, 20, 24, 40, 60, 120), (4, 8, 12, 20, 24, 40, 60, 120)],
        ann=[144, 0, -40, 0, 1], annop="(T ^ 2 - 4) * (T ^ 2 - 36)", sep="row38_commute"),
    18: dict(
        N=42, gens=(5, 1, 1), D=11, p=5, genus=9, g0=5, modcount=16, disc=21,
        gns="Paper60.OpusFour.Unramified42", gshort="Unramified42",
        gmod="Paper60.OpusFour.Unramified42", ram=(), den=0,
        layers=[(1, 2, 7, 14), (1, 2, 7, 14)],
        ann=[0, 2, 1], annop="T * (T + 2)", mann=[-6, 0, 1], mannop="T ^ 2 - 6",
        sep="row18_commute", sepmod="Paper60.OpusFour.Separation3"),
}
ETA = json.loads((root / "certificates/opusfour/data/eta.json").read_text(encoding="utf-8"))
for row, cfg in CONFIGS.items():
    if "plus" not in cfg:
        cfg["plus"], cfg["minus"] = ETA[str(cfg["N"])]
    else:
        assert [cfg["plus"], cfg["minus"]] == ETA[str(cfg["N"])]
C = CONFIGS[ROW]
N, p, D, GENS = C["N"], C["p"], C["D"], C["gens"]
DIVS = [d for d in range(1, N + 1) if N % d == 0]
plus, minus = C["plus"], C["minus"]
NP, NM = len(plus), len(minus)
WORDS = {3: "three", 4: "four", 5: "five", 7: "seven", 8: "eight", 16: "sixteen", 17: "seventeen"}

# --- Δ, the ramification and the sign of the diamond at p ---------------------------------------
S = {1}
while True:
    new = S | {x * y % N for x in S for y in (N - 1,) + GENS}
    if new == S:
        break
    S = new
units = [u for u in range(N) if gcd(u, N) == 1]
assert 2 * len(S) == len(units) and D not in S and D * D % N in S
p_in = p % N in S
assert p_in or p % N == D, "for p outside Δ take δ = p"
RAM = sorted({gcd(N, c) for c in range(N) for a in range(N) if gcd(gcd(a, c), N) == 1
              and (1 + (N // gcd(N, c * c)) * a * c) % N not in S})
assert tuple(RAM) == tuple(C["ram"])


def totient(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


cls = {d: totient(gcd(d, N // d)) for d in DIVS}
cusps = sum(cls[d] * (1 if d in RAM else 2) for d in DIVS)


def orders(r):
    return {c: sum(s.Rational(N * e * gcd(c, d) ** 2, 24 * d * gcd(N, c * c)) for d, e in zip(DIVS, r))
            for c in DIVS}


# The denominator and its layers.
up = {c: orders(plus[C["den"]])[c] * (2 if c in RAM else 1) for c in DIVS}
assert all(v.q == 1 and v >= 1 for v in up.values())
for c in DIVS:
    assert sum(1 for L in C["layers"] if c in L) == up[c] - 1, (c, up[c])
for L in C["layers"]:
    assert all(c in RAM for c in L) or all(c not in RAM for c in L)
layer_cards = [sum(cls[c] * (1 if c in RAM else 2) for c in L) for L in C["layers"]]
assert sum(layer_cards) == 2 * C["genus"] - 2


# --- the jets and the Hecke data ----------------------------------------------------------------
def char_values(r):
    return [int(s.prod([s.kronecker_symbol(d, u) ** (e % 2) for d, e in zip(DIVS, r)]))
            for u in (-1,) + GENS + (D,)]


def jet(r, P):
    assert len(r) == len(DIVS) and sum(r) == 4
    assert sum(d * e for d, e in zip(DIVS, r)) % 24 == 0
    assert sum((N // d) * e for d, e in zip(DIVS, r)) % 24 == 0
    assert all(t > 0 for t in orders(r).values())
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


fams = []
P = None
for name, rows, sign in [("plus", plus, 1), ("minus", minus, 1 if p_in else -1)]:
    for r in rows:
        assert char_values(r) == ([1] * 5 if name == "plus" else [1, 1, 1, 1, -1]), (r, char_values(r))
    J = s.Matrix([jet(r, 2 * N + p * 2 * N) for r in rows]).T
    sample = list(J[:2 * N + 1, :].T.rref()[1])
    fams.append([name, rows, sign, J, sample])
P = p * max(max(f[4]) for f in fams)
for f in fams:
    name, rows, sign, J, sample = f
    m = len(rows)
    J = J[:P + 1, :]
    Cm = J.extract(sample, list(range(m)))
    assert Cm.det() != 0
    T = s.Matrix(P // p + 1, m, lambda n, j: J[p * n, j] + (sign * p * J[n // p, j] if n % p == 0 else 0))
    M = Cm.inv() * T.extract(sample, list(range(m)))
    assert J[:T.rows, :] * M == T
    # integral Hecke matrices, except for a family handled in polynomial mode (rational allowed)
    assert all(v.q == 1 for v in M) or (name == "minus" and "mann" in C)
    if name == "plus" and "sq" in C:
        assert M ** 2 == C["sq"] * s.eye(m)
    elif name == "plus":
        assert sum((c * M ** k for k, c in enumerate(C["ann"])), s.zeros(m)) == s.zeros(m)
    elif "mann" in C:
        assert sum((c * M ** k for k, c in enumerate(C["mann"])), s.zeros(m)) == s.zeros(m)
    else:
        assert M == s.zeros(m)
    f[3] = J
    f.extend([Cm, M])
    print(name, sample, "det", Cm.det(), "M", M.tolist())
assert s.Matrix.hstack(fams[0][3], fams[1][3]).rank() == NP + NM == C["genus"]

out = root / f"Paper60/OpusFour/Row{ROW}"
out.mkdir(parents=True, exist_ok=True)
divstr = ", ".join(map(str, DIVS))
data = f"""import Paper60.EtaEulerExpansion

/-! # The level-{N} eta quotients for Table 1, row {ROW}

Generated by certificates/opusfour/heckerow.py from the exponent rows there, in divisor order
{divstr}. The {WORDS[NP]} plus forms have trivial character, the {WORDS[NM]} minus forms the
character ({C["disc"]}/·).
-/

namespace Paper60.OpusFour.Row{ROW}
"""
euler = f"""import Paper60.OpusFour.Row{ROW}.FormsData
import Paper60.SectionSeven.ResidualPackedEta

/-! Generated by certificates/opusfour/heckerow.py. Every division is checked by
multiplying the proposed jet by the Euler factor with constant term one.
-/

namespace Paper60.OpusFour.Row{ROW}
open Paper60.SectionSeven.Residual
open PowerSeries

set_option maxHeartbeats 0
set_option maxRecDepth 8000

private def ds : List ℕ := [{",".join(map(str, DIVS))}]
"""
for name, rows, sign, J, sample, Cm, M in fams:
    m = len(rows)
    ords = [sum(a * b for a, b in zip(row, DIVS)) // 24 for row in rows]
    data += f"""
def {name}Exponent (i : Fin {m}) (d : ℕ) : ℤ :=
  match d with
"""
    for d, col in zip(DIVS, zip(*rows)):
        data += f"  | {d} => {vec(col)} i\n"
    data += f"""  | _ => 0

def {name}Order : Fin {m} → ℕ := {vec(ords)}

theorem {name}_order_infinity :
    ∀ i : Fin {m}, ∑ d ∈ ({N} : ℕ).divisors, (d : ℤ) * {name}Exponent i d =
      24 * ({name}Order i : ℤ) := by
  decide +kernel

noncomputable def {name}Series (i : Fin {m}) : PowerSeries ℤ :=
  etaEulerSeries {N} ({name}Exponent i) ({name}Order i)
"""
    final = []
    for i, e in enumerate(rows):
        row = [int(j == ords[i]) for j in range(P + 1)]
        names = [f"(jetMonomial ({name}Order {i}))"]
        chks = []
        for j, (d, pos) in enumerate([(d, a > 0) for d, a in zip(DIVS, e) for _ in range(abs(a))]):
            row = euler_step(row, d, pos)
            names.append(f"{name}{i}_{j}")
            a, b = names[-2:] if pos else names[-2:][::-1]
            euler += f"""private def {names[-1]} : PackedJet := {packed_jet(row)}
private theorem {name}check{i}_{j} : ∀ n : Fin {P + 1}, sparseCoefficient {d} {a} n = {b} n := by
  decide +kernel
"""
            chks.extend(["by decide", f"{name}check{i}_{j}"])
        euler += f"""private theorem {name}Row{i} (n : ℕ) (hn : n ≤ {P}) :
    coeff n ({name}Series {i}) = {names[-1]} n :=
  etaCoeff_of_stages (precision := {P}) (N := {N}) (by decide)
    ds ({name}Exponent {i}) ({name}Order {i}) (by decide) (by decide)
    [{", ".join(names[1:-1])}] {names[-1]} ⟨{", ".join(chks)}, trivial⟩ n hn

"""
        final.append(names[-1])
        assert row == list(J[:, i])
    euler += f"""def {name}Jet : Fin {m} → ℕ → ℤ := {vec(final)}

theorem {name}Jet_coeff (i : Fin {m}) (n : Fin {P + 1}) :
    coeff n.val ({name}Series i) = {name}Jet i n.val := by
  have hn : n.val ≤ {P} := by omega
  fin_cases i
"""
    euler += "".join(f"  · exact {name}Row{i} _ hn\n" for i in range(m))
    euler += "\n"
data += f"\nend Paper60.OpusFour.Row{ROW}\n"
euler += f"end Paper60.OpusFour.Row{ROW}\n"


def mat(X):
    return vec(vec(row) for row in X.tolist())


dsign = "δ = ±1" if not p_in else "⟨p⟩ = 1"
samples = f"""import Paper60.OpusFour.Row{ROW}.FormsEuler

/-! Generated by certificates/opusfour/heckerow.py. Numerical certificates on the packed eta jets
of `FormsEuler`. `atP i k` is the coefficient of `q^n`, `n = sample k`, in T_{p} of the `i`-th form,
using {"⟨" + str(p) + "⟩ = δ = ±1 on the family" if not p_in else "⟨" + str(p) + "⟩ = 1"}. -/

namespace Paper60.OpusFour.Row{ROW}
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8000
"""
scales = {}
RATIONAL = {}
for name, rows, sign, J, sample, Cm, M in fams:
    n = len(rows)
    Name = name.capitalize()
    inv = Cm.T.inv()
    scale = s.ilcm(*[v.q for v in inv])
    scales[name] = scale
    sgn = "" if sign == 1 else "-"
    samples += f"""
namespace {Name}

def jet (i : Fin {n}) (k : Fin {P + 1}) : ℤ := {name}Jet i k.val

def sample : Fin {n} → Fin {P + 1} := {vec(sample)}

def sampleInv : Fin {n} → Fin {n} → ℤ :=
  {mat(scale * inv)}

theorem independent_samples : ∀ i j, ∑ k, jet i (sample k) * sampleInv k j =
    if i = j then {scale} else 0 := by
  decide +kernel

def atP (i k : Fin {n}) : ℤ :=
  let n := (sample k).val
  if h : {p} * n < {P + 1} then
    jet i ⟨{p} * n, h⟩ + if {p} ∣ n then {sgn}{p} * jet i (Fin.ofNat {P + 1} (n / {p})) else 0
  else 0

theorem sample_bound : ∀ k, {p} * (sample k).val < {P + 1} := by decide +kernel
"""
    annk = "ann" if name == "plus" else "mann"
    if annk in C:
        d = len(C[annk]) - 1
        pows = [M ** k for k in range(d + 1)]
        RAT = any(v.q != 1 for v in M)
        TY = "ℚ" if RAT else "ℤ"
        ACAST = "(annCoeff k : ℚ)" if RAT else "annCoeff k"
        JCAST = "(jet j (sample k) : ℚ)" if RAT else "jet j (sample k)"
        ACAT = "(atP i k : ℚ)" if RAT else "atP i k"
        RATIONAL[name] = RAT
        samples += f"""
/-- The matrix of T_{p} on the {name} forms: `T_{p} fᵢ = ∑ⱼ heckeMat j i • fⱼ`. -/
def heckeMat : Fin {n} → Fin {n} → {TY} :=
  {mat(M)}

/-- The powers `heckeMat ^ k`, `k ≤ {d}`. -/
def heckePow : Fin {d + 1} → Fin {n} → Fin {n} → {TY} :=
  {vec(mat(X) for X in pows)}

theorem heckePow_zero : ∀ i j, heckePow 0 i j = if i = j then 1 else 0 := by
  decide +kernel

theorem heckePow_succ : ∀ (k : Fin {d}) i j,
    heckePow k.succ i j = ∑ l, heckePow k.castSucc i l * heckeMat l j := by
  decide +kernel

/-- The coefficients of the {name} annihilator `{C[annk + "op"]}`, in ascending order. -/
def annCoeff : Fin {d + 1} → ℤ := {vec(C[annk])}

theorem annihilator : ∀ i j, ∑ k, {ACAST} * heckePow k i j = 0 := by
  decide +kernel

/-- T_{p} acts on the {name} forms through `heckeMat`, on the sample coefficients. -/
theorem hecke_samples : ∀ i k, ∑ j, heckeMat j i * {JCAST} = {ACAT} := by
  decide +kernel

#print axioms independent_samples
#print axioms sample_bound
#print axioms heckePow_succ
#print axioms annihilator
#print axioms hecke_samples
end {Name}
"""
    elif name == "plus":
        samples += f"""
/-- The matrix of T_{p} on the plus forms: `T_{p} fᵢ = ∑ⱼ heckeMat j i • fⱼ`. -/
def heckeMat : Fin {n} → Fin {n} → ℤ :=
  {mat(M)}

theorem heckeMat_sq : ∀ i j, ∑ l, heckeMat i l * heckeMat l j = if i = j then {C["sq"]} else 0 := by
  decide +kernel

/-- T_{p} acts on the plus forms through `heckeMat`, on the sample coefficients. -/
theorem hecke_samples : ∀ i k, ∑ j, heckeMat j i * jet j (sample k) = atP i k := by
  decide +kernel

#print axioms independent_samples
#print axioms sample_bound
#print axioms heckeMat_sq
#print axioms hecke_samples
end {Name}
"""
    else:
        samples += f"""
/-- T_{p} vanishes on the minus forms, on the sample coefficients. -/
theorem hecke_samples : ∀ i k, (0 : ℤ) * jet i (sample k) = atP i k := by
  decide +kernel

#print axioms independent_samples
#print axioms sample_bound
#print axioms hecke_samples
end {Name}
"""
samples += f"\nend Paper60.OpusFour.Row{ROW}\n"
(out / "FormsData.lean").write_text(data, encoding="utf-8")
(out / "FormsEuler.lean").write_text(euler, encoding="utf-8")
(out / "Samples.lean").write_text(samples, encoding="utf-8")

# --- the ported modules --------------------------------------------------------------------------
SRC = root / "Paper60/OpusFour/Row29"
gens_str = ", ".join(map(str, GENS))
gens_doc = ", ".join(str(g) for g in GENS if g != 1)
SAFE = "PAPER_SIXTY"


def port(text, steps):
    for old, new, count in steps:
        n = text.count(old)
        assert n == count, (old, n, count)
        text = text.replace(old, new)
    return text


def level(text):
    """Replace the level 60 by N, protecting the project name."""
    text = text.replace("Paper60", SAFE).replace("60", str(N))
    return text.replace(SAFE, "Paper60")


def common(text):
    text = text.replace("Paper60.X0Batch.Ramified60", C["gns"])
    text = text.replace("Ramified60", C["gshort"])
    text = text.replace("Row29", f"Row{ROW}").replace("row29", f"row{ROW}")
    return text


# FormsModular
fm = (SRC / "FormsModular.lean").read_text(encoding="utf-8")
i = fm.index("/-! # The 15 level-60")
j = fm.index("namespace Paper60.OpusFour.Row29")
fm = fm[:i] + f"""/-! # The {NP + NM} level-{N} eta quotients are cusp forms on Γ_Δ({N}), Table 1 row {ROW}

Generated by `certificates/opusfour/heckerow.py` from `Row29/FormsModular.lean`. We check the
{WORDS[NP]} `plus` and {WORDS[NM]} `minus` eta quotients directly as weight-two cusp forms on
Γ_Δ({N}), Δ = ⟨−1, {gens_doc}⟩, with their nebentypus trivial on the generators −1, {gens_str} of Δ.
The relative diamond δ = ⟨{D}⟩ acts by +1 on the plus forms and by −1 on the minus forms.
-/

""" + fm[j:]
fm = port(fm, [
    ("import Paper60.X0Batch.Ramified60", f"import {C['gmod']}", 1),
    ("(NormalizerLean.Table1.entries 29)", f"(NormalizerLean.Table1.entries {ROW})", 3),
    ("![(-1 : ℤ), 43, 11, 1, 13]", f"![(-1 : ℤ), {gens_str}, {D}]", 7),
    ("d13", f"d{D}", 12),
    ("⟨13⟩", f"⟨{D}⟩", 3 if D != 13 else 4),  # the new header names ⟨D⟩ once
    ("class of 13 modulo", f"class of {D} modulo", 1),
    ("ZMod.unitOfCoprime 13", f"ZMod.unitOfCoprime {D}", 1),
    ("Fin 7", f"Fin {NP}", 12),
    ("Fin 8", f"Fin {NM}", 12),
])
fm = level(common(fm))
assert "13" not in fm.split("-/", 1)[1].replace(f"d{D}", "") or D == 13
(out / "FormsModular.lean").write_text(fm, encoding="utf-8")

# DimensionX
dx = (SRC / "DimensionX.lean").read_text(encoding="utf-8")
i = dx.index("/-! # dim S₂(Γ_Δ(60)) ≤ 15")
j = dx.index("namespace Paper60.OpusFour.Row29.DimX")
expn = plus[C["den"]]
den_doc = "".join(f"η_{Z(d)}^{Z(e)}" if e != 1 else f"η_{Z(d)}" for d, e in zip(DIVS, expn) if e)
lay_doc = " + ".join(f"L({{{', '.join(map(Z, L))}}})" for L in C["layers"])
dx = dx[:i] + f"""/-! # dim S₂(Γ_Δ({N})) ≤ {C["genus"]}, Table 1 row {ROW}

Generated by `certificates/opusfour/heckerow.py` from `Row29/DimensionX.lean`. X = X_Δ({N}),
Δ = ⟨−1, {gens_doc}⟩, has genus {C["genus"]} and {cusps} cusps. The cover X → X₀({N}) is ramified at the
cusps with `gcd({N}, c) ∈ {{{", ".join(map(Z, RAM))}}}`, where the width is doubled. The denominator is
the plus form `{den_doc}`. Every weight-two cusp form divided by it lies in the Riemann–Roch space
of `{lay_doc}`, where `L(P)` is the sum of the cusps of X over the denominators in `P`; every cusp
lies in `ord − 1` of these layers, `ord` being the order of the denominator in the local parameter
of X. The divisor has degree {" + ".join(map(Z, layer_cards))} = {Z(sum(layer_cards))} = 2·{C["genus"]} − 2, and
Clifford's theorem bounds the dimension by {C["genus"]}. -/

""" + dx[j:]
dx = port(dx, [
    ("/-- The genus-15 curve. -/", f"/-- The genus-{C['genus']} curve. -/", 1),
    ("/-- The denominator: the plus form `η₁η₁₂η₁₅η₂₀`. -/", f"/-- The denominator: the plus form `{den_doc}`. -/", 1),
    ("plusPiece 2", f"plusPiece {C['den']}", 1),
    ("plusPiece_ne_zero 2", f"plusPiece_ne_zero {C['den']}", 1),
    ("({2, 6, 10, 30} : Finset ℕ)", "(RAMSET : Finset ℕ)", 2),
])
a = dx.index("/-- The order of the denominator in the local parameter of X. -/")
b = dx.index("/-- The ratio of a weight-two cusp form to the denominator")
lc = " +\n    ".join(f"(if g ∈ ({{{', '.join(map(Z, L))}}} : Finset ℕ) then 1 else 0)" for L in C["layers"])
dx = dx[:a] + f"""/-- One plus the number of layers over the denominator `g`. -/
def layerCount (g : ℕ) : ℕ :=
  1 + {lc}

/-- The order of the denominator in the local parameter of X. -/
def etaDenominatorOrder (c : ℤ) : ℕ := layerCount ((60 : ℕ).gcd c.natAbs)

theorem denomX_order (s : SL(2, ℤ)) :
    (qExpansion (widthX s : ℝ) ((denomX : ℍ → ℂ) ∣[(2 : ℤ)] s)).order =
      (etaDenominatorOrder (s 1 0) : ℕ∞) := by
  change (qExpansion ((mult s * cuspWidthGamma0 60 s : ℕ) : ℝ)
    ((fun τ : ℍ ↦ etaQuotient 60 (plusExponent DEN) τ) ∣[(2 : ℤ)] s)).order = _
  apply etaQuotient_slash_qExpansion_order_mul (plusExponent DEN) (plus_weight DEN) s (mult s)
    (mult_pos s)
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 60,
      (((if (60 : ℕ).gcd a.val ∈ (RAMSET : Finset ℕ) then 2 else 1) *
          (60 / (60 : ℕ).gcd (a.val ^ 2)) : ℕ) : ℚ) *
        TauCeti.ModularForm.etaQuotientOrder 60 (plusExponent DEN) ((60 : ℕ).gcd a.val) =
      (layerCount ((60 : ℕ).gcd a.val) : ℚ) := by
    decide +kernel
  have hg : (60 : ℕ).gcd c = (60 : ℕ).gcd (c % 60) := by
    exact (Nat.gcd_rec 60 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (60 : ℕ).gcd (c ^ 2) = (60 : ℕ).gcd ((c % 60) ^ 2) := by
    rw [Nat.gcd_rec 60 (c ^ 2), Nat.gcd_rec 60 ((c % 60) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← TauCeti.ModularForm.etaQuotientOrder_gcd]
  change ((((if (60 : ℕ).gcd c ∈ (RAMSET : Finset ℕ) then 2 else 1) *
      (60 / (60 : ℕ).gcd (c ^ 2)) : ℕ)) : ℚ) *
    TauCeti.ModularForm.etaQuotientOrder 60 (plusExponent DEN) ((60 : ℕ).gcd c) =
      ((layerCount ((60 : ℕ).gcd c) : ℕ) : ℚ)
  rw [hg₂, hg]
  push_cast
  exact_mod_cast check ⟨c % 60, Nat.mod_lt _ (by decide)⟩

""" + dx[b:]
a = dx.index("/-! ### The pole divisor -/")
b = dx.index("theorem k_genus")
pole_terms = " +\n    ".join(f"layerDiv ({{{', '.join(map(Z, L))}}} : Finset ℕ)" for L in C["layers"])
card_lemmas = ""
distinct = []
for L in C["layers"]:
    if tuple(L) not in distinct:
        distinct.append(tuple(L))
for k, L in enumerate(distinct):
    Ls = "{" + ", ".join(map(Z, L)) + "}"
    if all(c in RAM for c in L):
        card_lemmas += f"""
theorem layer{k}_card : (layerPoints ({Ls} : Finset ℕ)).card = {Z(layer_cards[C["layers"].index(L)])} := by
  rw [layerPoints_card, card_cuspsOver_ram _ (by decide), RAMNS.card_label_mem]
  decide +kernel
"""
    else:
        card_lemmas += f"""
theorem layer{k}_card : (layerPoints ({Ls} : Finset ℕ)).card = {Z(layer_cards[C["layers"].index(L)])} := by
  rw [layerPoints_card, card_cuspsOver_unram _ (by decide), RAMNS.card_label_mem]
  decide +kernel
"""
deg_rw = ", ".join(f"layer{k}_card" for k in range(len(distinct)))
NORMNUM = "\n  norm_num"
if len(C["layers"]) > 1:
    NONNEG = "  unfold poles\n  repeat' apply add_nonneg\n  all_goals exact layerDiv_nonneg _"
else:
    NONNEG = "  exact layerDiv_nonneg _"
dx = dx[:a] + f"""/-! ### The pole divisor -/

private theorem card_upstairs (P : Finset ℕ) (k : ℕ)
    (hk : ∀ C : Γ₀.CuspOrbit, ((gamma0CuspOrbitEquiv 60 C).1 : ℕ) ∈ P →
      Nat.card {{c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C}} = k) :
    Nat.card {{C : Γ.CuspOrbit //
      ((gamma0CuspOrbitEquiv 60 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ P}} =
      k * Nat.card {{C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 60 C).1 : ℕ) ∈ P}} := by
  classical
  let B := {{C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 60 C).1 : ℕ) ∈ P}}
  let E : (Σ C : B, {{c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C.val}}) ≃
      {{C : Γ.CuspOrbit //
        ((gamma0CuspOrbitEquiv 60 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ P}} :=
    Equiv.sigmaSubtypeFiberEquivSubtype _ (fun _ => Iff.rfl)
  have : Finite B := by unfold B; infer_instance
  let : Fintype B := Fintype.ofFinite _
  let _ (C : Γ₀.CuspOrbit) := Subgroup.finite_fiber_cuspOrbitMap coverLe C
  rw [← Nat.card_congr E, Nat.card_sigma]
  rw [Finset.sum_congr rfl (fun C _ ↦ hk C.val C.property), Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]

/-- The upstairs cusps over the denominators in `P`. -/
abbrev cuspsOver (P : Finset ℕ) : Type :=
  {{C : Γ.CuspOrbit // ((gamma0CuspOrbitEquiv 60 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ P}}

theorem card_cuspsOver_unram (P : Finset ℕ) (hP : ∀ g ∈ P, g ∉ (RAMSET : Finset ℕ)) :
    Nat.card (cuspsOver P) =
      2 * Nat.card {{C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 60 C).1 : ℕ) ∈ P}} :=
  card_upstairs P 2 fun C hC ↦ by
    rw [RAMNS.cuspFiber_card C]
    simp [hP _ hC]

theorem card_cuspsOver_ram (P : Finset ℕ) (hP : ∀ g ∈ P, g ∈ (RAMSET : Finset ℕ)) :
    Nat.card (cuspsOver P) =
      1 * Nat.card {{C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 60 C).1 : ℕ) ∈ P}} :=
  card_upstairs P 1 fun C hC ↦ by
    rw [RAMNS.cuspFiber_card C]
    simp [hP _ hC]

private instance (P : Finset ℕ) : Fintype (cuspsOver P) := Fintype.ofFinite _

/-- The points of the curve at the cusps over `P`. -/
def layerPoints (P : Finset ℕ) : Finset XX := by
  classical
  exact Finset.univ.image (fun C : cuspsOver P => ofCusp C.val)

theorem layerPoints_card (P : Finset ℕ) : (layerPoints P).card = Nat.card (cuspsOver P) := by
  classical
  unfold layerPoints
  rw [Finset.card_image_of_injective _ (fun C D h => Subtype.ext (ofCusp.inj h)),
    Finset.card_univ, ← Nat.card_eq_fintype_card]

private theorem cusp_map_rep (s : SL(2, ℤ)) :
    Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s) = (Gamma0 60).cuspOrbitOfSL2Z s := by
  apply Subtype.ext
  rfl

theorem mem_layerPoints (P : Finset ℕ) (s : SL(2, ℤ)) :
    ofCusp (H.cuspOrbitOfSL2Z s) ∈ layerPoints P ↔ (60 : ℕ).gcd (s 1 0).natAbs ∈ P := by
  classical
  constructor
  · intro hm
    obtain ⟨D, -, hD⟩ := Finset.mem_image.mp hm
    have hDs : D.val = H.cuspOrbitOfSL2Z s := ofCusp.inj hD
    have hD2 := D.property
    rw [hDs] at hD2
    simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using hD2
  · intro h
    have hbad : ((gamma0CuspOrbitEquiv 60
        (Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s))).1 : ℕ) ∈ P := by
      simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using h
    exact Finset.mem_image.mpr ⟨⟨H.cuspOrbitOfSL2Z s, hbad⟩, Finset.mem_univ _, rfl⟩

theorem not_mem_layerPoints (P : Finset ℕ) (τ : ℍ) :
    (ofQuotient (Quotient.mk _ τ) : XX) ∉ layerPoints P := by
  classical
  intro hm
  obtain ⟨D, -, hD⟩ := Finset.mem_image.mp hm
  cases hD

local instance : CompactSpace XX :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : FiniteCWType XX :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The layer of the cusps over `P`, as a divisor on the places. -/
def layerDiv (P : Finset ℕ) : Divisor ℂ (MeromorphicFunction XX) :=
  ∑ Q ∈ (layerPoints P).map MeromorphicFunction.placeEquiv.toEmbedding, WeilDivisor.ofPoint Q

theorem layerDiv_degree (P : Finset ℕ) : Divisor.degree (layerDiv P) = (layerPoints P).card := by
  classical
  simp [layerDiv, map_sum, Finset.sum_map]

theorem layerDiv_coeff (P : Finset ℕ) (x : XX) [Decidable (x ∈ layerPoints P)] :
    (layerDiv P).coeff (MeromorphicFunction.place x) = if x ∈ layerPoints P then 1 else 0 := by
  classical
  have hm : MeromorphicFunction.place x ∈ (layerPoints P).map
      MeromorphicFunction.placeEquiv.toEmbedding ↔ x ∈ layerPoints P :=
    Finset.mem_map' MeromorphicFunction.placeEquiv.toEmbedding
  simp only [layerDiv, WeilDivisor.coeff_sum_ofPoint, hm]

theorem layerDiv_nonneg (P : Finset ℕ) : 0 ≤ layerDiv P := by
  classical
  apply (WeilDivisor.nonneg_iff _).mpr
  intro Q
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective Q
  change 0 ≤ (layerDiv P).coeff (MeromorphicFunction.place x)
  rw [layerDiv_coeff]
  split_ifs <;> decide
{card_lemmas}
/-- The pole divisor: the sum of the layers. -/
def poles : Divisor ℂ (MeromorphicFunction XX) :=
  {pole_terms}

theorem poles_degree : Divisor.degree poles = {Z(sum(layer_cards))} := by
  simp only [poles, {"map_add, " if len(C["layers"]) > 1 else ""}layerDiv_degree, {deg_rw}]{NORMNUM}

theorem poles_nonneg : 0 ≤ poles := by
{NONNEG}

/-- At every point the order is bounded below by the negative pole coefficient. -/
theorem ratio_order_ge (f : SX) (x : XX) :
    ((-poles.coeff (MeromorphicFunction.place x) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order x (ratio f) := by
  classical
  have hnonpos (y : XX) :
      ((-poles.coeff (MeromorphicFunction.place y) : ℤ) : WithTop ℤ) ≤ 0 := by
    exact_mod_cast neg_nonpos.mpr (WeilDivisor.coeff_nonneg poles_nonneg _)
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h τ =>
      exact le_trans (hnonpos _) (MeromorphicFunction.order_nonneg_iff.mpr (by simp))
  | ofCusp C =>
    obtain ⟨s, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    have ho := ratio_order_cuspOrbitOfSL2Z f s
    have hc : -poles.coeff (MeromorphicFunction.place (ofCusp (H.cuspOrbitOfSL2Z s))) =
        1 - (etaDenominatorOrder (s 1 0) : ℤ) := by
      simp only [poles, {"WeilDivisor.coeff_add, " if len(C["layers"]) > 1 else ""}layerDiv_coeff, mem_layerPoints,
        etaDenominatorOrder, layerCount]
      push_cast
      ring
    rw [hc]
    exact ho

/-- Dividing any weight-two cusp form by the denominator gives a function in the Riemann–Roch
space of the pole divisor. -/
theorem ratio_mem (f : SX) : ratio f ∈ riemannRochSpace poles := by
  by_cases hf : ratio f = 0
  · rw [hf]
    exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord hf).mpr
  intro Q
  obtain ⟨x, rfl⟩ := MeromorphicFunction.placeEquiv.surjective Q
  change -poles.coeff (MeromorphicFunction.place x) ≤ (MeromorphicFunction.place x).ord (ratio f)
  rw [← WithTop.coe_le_coe, MeromorphicFunction.coe_ord_place x hf]
  exact ratio_order_ge f x

""" + dx[b:]
dx = port(dx, [
    ("theorem k_genus : TauCeti.genus ℂ (MeromorphicFunction XX) = 15 :=",
     f"theorem k_genus : TauCeti.genus ℂ (MeromorphicFunction XX) = {C['genus']} :=", 1),
    ("/-- **dim S₂(Γ_Δ(48)) ≤ 15.** -/", f"/-- **dim S₂(Γ_Δ(60)) ≤ {C['genus']}.** -/", 0),
    ("theorem finrank_SX_le : Module.finrank ℂ SX ≤ 15 := by",
     f"theorem finrank_SX_le : Module.finrank ℂ SX ≤ {C['genus']} := by", 1),
])
dx = dx.replace("/-- **dim S₂(Γ_Δ(60)) ≤ 15.** -/", f"/-- **dim S₂(Γ_Δ(60)) ≤ {C['genus']}.** -/")
dx = dx.replace("genus-15", f"genus-{C['genus']}")
dx = dx.replace("DEN", Z(C["den"])).replace("RAMSET", "{" + ", ".join(map(Z, RAM)) + "}")
dx = dx.replace("RAMNS", C["gns"])
dx = level(common(dx)).translate(UNZ)
# sanity check: the layers in the final file are the configured ones
got = re.findall(r"\(if g ∈ \(\{([0-9, ]*)\} : Finset ℕ\) then 1 else 0\)", dx)
assert [tuple(int(x) for x in t.split(", ")) for t in got] == [tuple(L) for L in C["layers"]], got
(out / "DimensionX.lean").write_text(dx, encoding="utf-8")

def poly_block(fam):
    """The polynomial annihilator of T on one diamond eigenspace, as Lean text."""
    ANN = C["ann"] if fam == "plus" else C["mann"]
    ANNOP = C["annop"] if fam == "plus" else C["mannop"]
    FAM, CAP, SUF = fam, fam.capitalize(), "" if fam == "plus" else "_minus"
    NF = NP if fam == "plus" else NM
    DF = "f" if fam == "plus" else "-f"
    EIG = "δ = 1" if fam == "plus" else "δ = −1"
    WMEM = "mem_Wp_of_delta" if fam == "plus" else "mem_Wm_of_delta"
    dd = len(ANN) - 1
    OP = ANNOP.replace("T", "T13X")
    SIMPS = "".join(f"{lem}, " for op, lem in (("*", "map_mul"), ("+", "map_add"), ("-", "map_sub"),
                                               ("^", "map_pow")) if op in ANNOP)
    OPX = re.sub(r"(?<!\^ )\b(\d+)\b", r"((\1 : ℕ) : Polynomial ℂ)", ANNOP.replace("T", "Polynomial.X"))
    return f"""/-- Powers of T₁₃ on the {FAM} basis. -/
theorem T13X_pow_{FAM}Piece (k : Fin {dd + 1}) :
    ∀ i : Fin {NF}, (T13X ^ (k : ℕ)) ({FAM}Piece i) =
      ∑ j, ({CAP}.heckePow k j i : ℂ) • {FAM}Piece j := by
  induction k using Fin.induction with
  | zero =>
    intro i
    rw [Fin.val_zero, pow_zero, one_apply_eq_self]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [{CAP}.heckePow_zero j i, hj]) (by simp)]
    simp [{CAP}.heckePow_zero i i]
  | succ k ih =>
    intro i
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, mul_apply_eq_comp, T13X_{FAM}Piece, map_sum]
    simp only [map_smul, ih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, {CAP}.heckePow_succ k j i]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- The {FAM} annihilator as a polynomial. -/
theorem annPoly{SUF}_eq : ({OPX} : Polynomial ℂ) =
    ∑ k : Fin {dd + 1}, Polynomial.C ({CAP}.annCoeff k : ℂ) * Polynomial.X ^ (k : ℕ) := by
  simp [Fin.sum_univ_succ, {CAP}.annCoeff]
  ring

/-- The {FAM} annihilator `{ANNOP}` as a sum of powers of T₁₃. -/
theorem annop{SUF}_eq : ({OP} : Module.End ℂ SX) =
    ∑ k : Fin {dd + 1}, ({CAP}.annCoeff k : ℂ) • T13X ^ (k : ℕ) := by
  rw [show ({OP} : Module.End ℂ SX) = Polynomial.aeval T13X ({OPX} : Polynomial ℂ) by
      simp only [{SIMPS}Polynomial.aeval_X, map_natCast]
      norm_num,
    annPoly{SUF}_eq, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]

/-- The {FAM} annihilator kills the {FAM} basis. -/
theorem T13X_ann_{FAM}Piece (i : Fin {NF}) : ({OP} : Module.End ℂ SX) ({FAM}Piece i) = 0 := by
  rw [annop{SUF}_eq, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, T13X_pow_{FAM}Piece, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  have h : (∑ k, ({CAP}.annCoeff k : ℂ) * ({CAP}.heckePow k j i : ℂ)) = 0 := by
    exact_mod_cast {CAP}.annihilator j i
  rw [h, zero_smul]

/-- **`{ANNOP.replace("T", "T₁₃")} = 0` on the {EIG} eigenspace of S₂(Γ_Δ(60)).** -/
theorem T13X_{FAM} : ∀ f : SX, delta f = {DF} → ({OP} : Module.End ℂ SX) f = 0 := by
  intro f hf
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ({WMEM} hf)
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, T13X_ann_{FAM}Piece, smul_zero]

"""


# Hecke
hk = (SRC / "Hecke.lean").read_text(encoding="utf-8")
i = hk.index("/-! # T₁₃ on the two diamond eigenspaces")
j = hk.index("namespace Paper60.OpusFour.Row29")
if p_in:
    rule = f"Since {p} ∈ Δ, ⟨{p}⟩ = 1 on SX and aₙ(T_{p}f) = a_{{{p}n}}(f) + {p}·[{p} ∣ n]·a_{{n/{p}}}(f)."
else:
    rule = f"Since {p} ∉ Δ, ⟨{p}⟩ = δ on SX and aₙ(T_{p}f) = a_{{{p}n}}(f) + {p}·[{p} ∣ n]·a_{{n/{p}}}(δf)."
if "mann" in C:
    MINUSDOC = f"""* `T{p}X_minusPiece`: T_{p} acts on the minus basis by `Minus.heckeMat`, which satisfies
  `{C["mannop"].replace("T", "M")} = 0`, so `T{p}X_minus`: `{C["mannop"].replace("T", "T_" + str(p))} = 0` on δ = −1."""
else:
    MINUSDOC = f"* `T{p}X_minus`: T_{p} = 0 on δ = −1."
if "sq" in C:
    PLUSDOC = f"""* `T{p}X_plusPiece`: T_{p} acts on the plus basis by the integer matrix `Plus.heckeMat`, whose
  square is {C["sq"]}, so `T{p}X_plus`: T_{p}² = {C["sq"]} on δ = 1;"""
else:
    PLUSDOC = f"""* `T{p}X_plusPiece`: T_{p} acts on the plus basis by the integer matrix `Plus.heckeMat`, which
  satisfies `{C["annop"].replace("T", "M")} = 0` (`Plus.annihilator`), so `T{p}X_plus`:
  `{C["annop"].replace("T", "T_" + str(p))} = 0` on δ = 1;"""
hk = hk[:i] + f"""/-! # T_{p} on the two diamond eigenspaces, Table 1 row {ROW}

Generated by `certificates/opusfour/heckerow.py` from `Row29/Hecke.lean`. `SX` is the space of
weight-two cusp forms on Γ_Δ({N}), Δ = ⟨−1, {gens_doc}⟩, `delta` = ⟨{D}⟩, and `T{p}X` is Tau Ceti's
T_{p} restricted to it. {rule}

The {WORDS[NP]} plus and {WORDS[NM]} minus eta quotients are independent on their sample coefficients;
since dim S₂(Γ_Δ({N})) ≤ {C["genus"]} (`DimX.finrank_SX_le`) they span the δ = 1 and δ = −1
eigenspaces. Comparing sample coefficients (up to q^{P}) with `Samples` gives

{PLUSDOC}
{MINUSDOC} -/

""" + hk[j:]
steps = [
    ("delta_T13X (f : SX) : delta (T13X f) = T13X (delta f) := diamondH_heckeH d13 13 f",
     f"delta_T13X (f : SX) : delta (T13X f) = T13X (delta f) := diamondH_heckeH d{D} 13 f", 1),
    ("(fun k j => (Plus.sampleInv k j : ℂ)) 3 (by norm_num)",
     f"(fun k j => (Plus.sampleInv k j : ℂ)) {scales['plus']} (by norm_num)", 1),
    ("(fun k j => (Minus.sampleInv k j : ℂ)) 30 (by norm_num)",
     f"(fun k j => (Minus.sampleInv k j : ℂ)) {scales['minus']} (by norm_num)", 1),
    ("/-- The span of the seven plus forms. -/", f"/-- The span of the {WORDS[NP]} plus forms. -/", 1),
    ("/-- The span of the eight minus forms. -/", f"/-- The span of the {WORDS[NM]} minus forms. -/", 1),
    ("spanned by the seven plus eta quotients", f"spanned by the {WORDS[NP]} plus eta quotients", 1),
    ("spanned by the eight minus eta quotients", f"spanned by the {WORDS[NM]} minus eta quotients", 1),
    ("Fin 8", f"Fin {NM}", 3),
]
if "sq" in C:
    steps += [
        ("Fin 7", f"Fin {NP}", 5),
        ("T13X (T13X (plusPiece i)) = (4 : ℂ) • plusPiece i",
         f"T13X (T13X (plusPiece i)) = ({C['sq']} : ℂ) • plusPiece i", 1),
        ("((if l = i then 4 else 0 : ℤ) : ℂ) • plusPiece l", f"((if l = i then {C['sq']} else 0 : ℤ) : ℂ) • plusPiece l", 1),
        ("/-- T₁₃² = 4 on the plus basis. -/", f"/-- T_{p}² = {C['sq']} on the plus basis. -/", 1),
        ("/-- **T₁₃² = 4 on the δ = 1 eigenspace of S₂(Γ_Δ(60)).** -/",
         f"/-- **T_{p}² = {C['sq']} on the δ = 1 eigenspace of S₂(Γ_Δ(60)).** -/", 1),
        ("delta f = f → T13X (T13X f) = (4 : ℂ) • f", f"delta f = f → T13X (T13X f) = ({C['sq']} : ℂ) • f", 1),
    ]
else:
    a = hk.index("/-- T₁₃² = 4 on the plus basis. -/")
    b = hk.index("/-- **T₁₃ = 0 on the δ = −1 eigenspace")
    hk = hk[:a] + poly_block("plus") + hk[b:]
    # the polynomial block is written with the final family size already
    steps += [("Fin 7", f"Fin {NP}", 3 + (2 if NP == 7 else 0))]
if p_in:
    a = hk.index("/-- ⟨13⟩ is the relative diamond δ on S₂(Γ_Δ(60)). -/")
    b = hk.index("/-- Diamond operators commute with the Hecke operators")
    hk = hk[:a] + f"""/-- ⟨13⟩ is trivial on S₂(Γ_Δ(60)), since 13 ∈ Δ. -/
theorem diamond_p (f : SX) :
    diamondOpCuspNat 2 13 (resH gamma1_le_row29 f) = resH gamma1_le_row29 f := by
  rw [diamondOpCuspNat_of_coprime 2 (by decide : Nat.Coprime 13 60)]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective (N := 60)
    (ZMod.unitOfCoprime 13 (by decide : Nat.Coprime 13 60))
  have hmemD : (Gamma0Map 60).toHomUnits b ∈ Da := by
    rw [hb]
    exact Paper60.X0Batch.Ramified60.mem_Da_iff.mpr (by decide +kernel)
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta 60 Da := Subgroup.mem_map_of_mem _ hmemD
  have h := (mem_range_resH_iff gamma1_le_row29 row29_le_gamma0 _).mp ⟨f, rfl⟩ b hbH
  rw [hb] at h
  exact h

theorem coeffX_T13X (f : SX) (m : ℕ) :
    coeffX m (T13X f) = coeffX (13 * m) f +
      if 13 ∣ m then 13 * coeffX (m / 13) f else 0 := by
  rw [T13X, coeffX_heckeH 13 (by norm_num), diamond_p]
  rfl

""" + hk[b:]
    a = hk.index("private theorem coeffX_T13X_sample")
    b = hk.index("/-- **T₁₃ on the plus basis**")
    hk = hk[:a] + """private theorem coeffX_T13X_sample (b : SX) (jet : Fin 118 → ℤ)
    (hb : ∀ n : Fin 118, coeffX n b = (jet n : ℂ)) (n : ℕ) (hn : 13 * n < 118) :
    coeffX n (T13X b) =
      ((jet ⟨13 * n, hn⟩ + if 13 ∣ n then 13 * jet (Fin.ofNat 118 (n / 13)) else 0 : ℤ) : ℂ) := by
  have h1 : coeffX (13 * n) b = (jet ⟨13 * n, hn⟩ : ℂ) := hb ⟨13 * n, hn⟩
  rw [coeffX_T13X, h1]
  split_ifs with hp
  · have h2 : coeffX (n / 13) b = (jet (Fin.ofNat 118 (n / 13)) : ℂ) := by
      rw [← hb]
      congr 1
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    push_cast
    ring
  · simp

""" + hk[b:]
    steps += [
        ("coeffX_T13X_sample _ (Plus.jet i) 1 (coeffX_plusPiece i)\n    (by rw [delta_plusPiece]; norm_num) _ (Plus.sample_bound k)",
         "coeffX_T13X_sample _ (Plus.jet i) (coeffX_plusPiece i) _\n    (Plus.sample_bound k)", 1),
        ("coeffX_T13X_sample _ (Minus.jet i) (-1) (coeffX_minusPiece i)\n    (by rw [delta_minusPiece]; norm_num) _ (Minus.sample_bound k)",
         "coeffX_T13X_sample _ (Minus.jet i) (coeffX_minusPiece i) _\n    (Minus.sample_bound k)", 1),
        ("rw [show (1 : ℤ) * 13 = 13 by norm_num, ← e]", "rw [← e]", 1),
        ("rw [show (-1 : ℤ) * 13 = -13 by norm_num, ← e]", "rw [← e]", 1),
    ]
hk = port(hk, steps)
if "mann" in C:
    # T on the minus basis through a matrix and a polynomial annihilator, as on the plus side
    a = hk.index("/-- **T₁₃ on the plus basis**")
    b = hk.index("theorem T13X_minusPiece")
    c = hk.index("/-- Powers of T₁₃ on the plus basis. -/")
    minus_thm = port(hk[a:b], [
        ("/-- **T₁₃ on the plus basis**", "/-- **T₁₃ on the minus basis**", 1),
        ("mem_Wp_of_delta (by rw [delta_T13X, delta_plusPiece, one_smul])",
         "mem_Wm_of_delta (by rw [delta_T13X, delta_minusPiece, neg_one_smul, map_neg])", 1),
        ("eq_zero_of_plus_samples", "eq_zero_of_minus_samples", 1),
        (f"(i : Fin {NP})", f"(i : Fin {NM})", 1),
    ]).replace("plusPiece", "minusPiece").replace("Plus.", "Minus.").replace("∈ Wp", "∈ Wm")
    if RATIONAL.get("minus"):
        minus_thm = port(minus_thm, [("  rw [← e]\n  push_cast\n  rfl\n",
            "  have e' := congrArg (fun q : ℚ ↦ (q : ℂ)) e\n"
            "  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at e'\n"
            "  exact e'.symm\n", 1)])
    hk = hk[:b] + minus_thm + hk[c:]
    a = hk.index("/-- **T₁₃ = 0 on the δ = −1 eigenspace")
    b = hk.index("end\nend Paper60.OpusFour.Row29")
    hk = hk[:a] + poly_block("minus") + hk[b:]
hk = hk.replace("118", str(P + 1))
hk = re.sub(r"(?<!\d)13(?!\d)", str(p), hk) if p != 13 else hk
hk = level(common(hk))
(out / "Hecke.lean").write_text(hk, encoding="utf-8")

# Cover
cv = (SRC / "Cover.lean").read_text(encoding="utf-8")
i = cv.index("/-! # The ramified double cover")
j = cv.index("noncomputable section")
ramdoc = (f"ramified at the cusps over gcd({N}, c) ∈ {{{', '.join(map(str, RAM))}}}" if RAM
          else "unramified")
cv = cv[:i] + f"""/-! # The double cover X_Δ({N}) → X₀({N}), Table 1, row {ROW}

Generated by `certificates/opusfour/heckerow.py` from `Row29/Cover.lean`. Zero-based Table 1 row
{ROW} is the genus-{C["genus"]} curve X for Δ = ⟨−1, {gens_doc}⟩. The base is X₀({N}), of genus
{C["g0"]}. Its full automorphism group is not known here, so `row{ROW}_of_commute` takes the modularity
of every automorphism of X₀({N}) as the hypothesis `hbase`. The cover has degree two and is
{ramdoc}. Fibres are diamond orbits (`Row48Hecke.exists_deck_of_forget_eq`), ⟨{D}⟩ is the only
nontrivial automorphism over the base (`deck_eq`), and an automorphism commuting with ⟨{D}⟩
descends (`descends_of_commute`). -/

""" + cv[j:]
cv = port(cv, [
    ("Analytic.genus (gammaDelta 60 Da) = 15 ∧ Nat.card (Aut (gammaDelta 60 Da)) = 16 ∧",
     f"Analytic.genus (gammaDelta 60 Da) = {C['genus']} ∧ Nat.card (Aut (gammaDelta 60 Da)) = {C['modcount']} ∧", 1),
    ("have hc : Nat.card {u : Aut (gammaDelta 60 Da) // IsModular u} = 16 := h",
     f"have hc : Nat.card {{u : Aut (gammaDelta 60 Da) // IsModular u}} = {C['modcount']} := h", 1),
    ("(29 : Fin 42)", f"({ROW} : Fin 42)", 1),
    ("/-! ### The cover of row 29 -/", f"/-! ### The cover of row {ROW} -/", 1),
    ("/-- **Table 1, row 29, conditional", f"/-- **Table 1, row {ROW}, conditional", 1),
    ("open Paper60.X0Batch\n", "open Paper60.X0Batch Paper60.OpusFour\n", 1),
])
cv = cv.replace("13", str(D))
cv = level(common(cv))
(out / "Cover.lean").write_text(cv, encoding="utf-8")

# Assembly
E = "1" if p_in else "δ"
hq = f"G ^ 2 - H * G + {p} = 0" if p_in else f"G ^ 2 - H * G + {p} * δ = 0"
dsq = D * D % N
if "mann" in C:
    HMINUS = f"({C['mannop'].replace('T', 'H')} : Module.End K V) x = 0"
    HMINUSDOC = C["mannop"].replace("T", "H") + " = 0"
    HECKEMINUS = f"(∀ f : SX, delta f = -f → ({C['mannop'].replace('T', f'T{p}X')} : Module.End ℂ SX) f = 0)"
else:
    HMINUS = "H x = 0"
    HMINUSDOC = "H = 0"
    HECKEMINUS = f"(∀ f : SX, delta f = -f → T{p}X f = 0)"
if "sq" in C:
    HPLUS = f"H ^ 2 - {C['sq']}"
    HPLUSDOC = f"H² = {C['sq']}"
    HECKEPLUS = f"(∀ f : SX, delta f = f → T{p}X (T{p}X f) = ({C['sq']} : ℂ) • f)"
else:
    HPLUS = C["annop"].replace("T", "H")
    HPLUSDOC = HPLUS + " = 0"
    HECKEPLUS = f"(∀ f : SX, delta f = f → ({C['annop'].replace('T', f'T{p}X')} : Module.End ℂ SX) f = 0)"
assembly = f"""import Paper60.OpusFour.Row{ROW}.Cover
import Paper60.OpusFour.Row{ROW}.Hecke
import {C.get("sepmod", "Paper60.OpusFour.Separation")}

/-! # Table 1, row {ROW}: assembly from a Frobenius realization at {p}

Generated by `certificates/opusfour/heckerow.py`. X = X_Δ({N}), Δ = ⟨−1, {gens_doc}⟩, genus
{C["genus"]}, a double cover of X₀({N}).

The remaining inputs are

* a faithful representation ρ of Aut(X) with a Frobenius-type operator G at {p} (for instance
  Frobenius on a rational Tate module), equivariant up to an automorphism σ of Aut(X), and
  commuting operators H and δ with `{hq.replace(" = 0", "")} = 0` (Eichler–Shimura;
  ⟨{p}⟩ = {E} since {p} {"∈" if p_in else "∉"} Δ), `δ² = 1`, `{HPLUSDOC}` on δ = 1 and `{HMINUSDOC}` on δ = −1,
  where some nontrivial automorphism over X₀({N}) acts as δ;
* the base: every automorphism of X₀({N}) is modular.

The two eigenspace identities are the operator forms of `T{p}X_plus` and `T{p}X_minus`, proved on
S₂(Γ_Δ({N})) in `Hecke`. Transferring them to the Tate module and the base hypothesis are not done
here. -/

namespace Paper60.OpusFour.Row{ROW}

open Analytic ClaudeWork.DescentModular Yang37.Descent
open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.X0Batch Paper60.OpusFour
open scoped MatrixGroups

noncomputable section

local instance : CompactSpace DimX.XX :=
  (gammaDelta {N} Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType DimX.XX :=
  (gammaDelta {N} Da).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

instance finiteFieldAut : Finite (MeromorphicFunction DimX.XX ≃ₐ[ℂ] MeromorphicFunction DimX.XX) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [DimX.k_genus]; decide)

instance finiteAut : Finite (Aut (gammaDelta {N} Da)) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := DimX.XX) (Y := DimX.XX)).injective

/-- **Table 1, row {ROW}, from a Frobenius realization at {p} and the base.** X_Δ({N}),
Δ = ⟨−1, {gens_doc}⟩, has genus {C["genus"]} and exactly {C["modcount"]} automorphisms, all modular, if every
automorphism of X₀({N}) is modular and the Frobenius hypotheses hold for a representation in which
some nontrivial automorphism over X₀({N}) acts as δ. -/
theorem row{ROW}_of_frobenius_realization {{K V : Type*}} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (hbase : ∀ v : Aut (gammaDelta {N} ⊤), IsModular v)
    (G H δ : Module.End K V) (ρ : Aut (gammaDelta {N} Da) →* Module.End K V)
    (σ : Aut (gammaDelta {N} Da) ≃* Aut (gammaDelta {N} Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : {hq}) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → ({HPLUS} : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → {HMINUS})
    {{d : Aut (gammaDelta {N} Da)}} (hd : ∀ x, forget Da_le_Db (d x) = forget Da_le_Db x)
    (hd1 : d ≠ 1) (hρd : ρ d = δ) :
    Analytic.genus (gammaDelta {N} Da) = {C["genus"]} ∧ Nat.card (Aut (gammaDelta {N} Da)) = {C["modcount"]} ∧
      ∀ u : Aut (gammaDelta {N} Da), IsModular u := by
  obtain rfl := deck_eq hd hd1
  exact row{ROW}_of_commute hbase fun u ↦ Separation.{C["sep"]} G H δ ρ σ deck{D} hfaith heq
    hGH hGδ hHδ hq hδ2 hminus hplus (Or.inl hρd) u

/-- δ² = 1 on S₂(Γ_Δ({N})): ⟨{D}⟩² = ⟨{D * D}⟩ = ⟨{dsq}⟩ and {dsq} ∈ Δ. -/
theorem delta_sq : delta ^ 2 = 1 := by
  apply LinearMap.ext
  intro f
  apply resH_injective gamma1_le_row{ROW}
  rw [pow_two, mul_apply_eq_comp, delta, resH_diamondH, resH_diamondH, ← LinearMap.comp_apply,
    ← diamondOpCusp_mul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective (N := {N}) (d{D} * d{D})
  have hmemD : (Gamma0Map {N}).toHomUnits b ∈ Da := by
    rw [hb]
    exact {C["gshort"]}.mem_Da_iff.mpr (by decide +kernel)
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta {N} Da := Subgroup.mem_map_of_mem _ hmemD
  have h := (mem_range_resH_iff gamma1_le_row{ROW} row{ROW}_le_gamma0 _).mp ⟨f, rfl⟩ b hbH
  rw [hb] at h
  exact h

/-- **The cusp-form identities at {p}, on the δ-eigenspaces of S₂(Γ_Δ({N})).** -/
theorem hecke{p} :
    {HECKEPLUS} ∧
      {HECKEMINUS} :=
  ⟨T{p}X_plus, T{p}X_minus⟩

end
end Paper60.OpusFour.Row{ROW}

#print axioms Paper60.OpusFour.Row{ROW}.row{ROW}_of_frobenius_realization
#print axioms Paper60.OpusFour.Row{ROW}.delta_sq
#print axioms Paper60.OpusFour.Row{ROW}.hecke{p}
#print axioms Paper60.OpusFour.Row{ROW}.row{ROW}_of_commute
"""
(out / "Assembly.lean").write_text(assembly, encoding="utf-8")
print("ok", P, scales)
