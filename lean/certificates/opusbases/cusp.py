"""Table 2 rows narrowed by a modular automorphism fixing a cusp `a/c ≠ ∞`.

Run from lean/ with `python3 -B certificates/opusbases/cusp.py ROW [T1]`; writes
Paper60/OpusBases/T2Row<ROW>Cusp.lean (Table 2) or T1Row<ROW>Cusp.lean (Table 1, with `T1`). (`row7.py` is the case that closes row 7 completely.)

With `A = [[a, 0], [c, 1]]` (`a = 1`) and the translation `T = [[1, s], [0, 1]]`, the parabolic element
`G = A·T·A⁻¹ = [[1 − acs, a²s], [−c²s, 1 + acs]]` fixes the cusp `A∞ = a/c`. For the rows below it
normalizes `Γ_Δ(N)`: writing `γ = [[d + qe, b], [Nc₀, d]]` (where `q ∣ N` is forced by `ad ≡ 1`,
`d ∈ Δ`), both conjugates `G^{±1}γG^{∓1}` are integral, divisible by `N` in the lower left, and change
the lower-right entry by a multiple of `q`; `Δ` is stable under adding multiples of `q`. The order of the
induced automorphism is computed from `G^k = [[1 − acsk, a²sk], [−c²sk, 1 + acsk]]`. Every candidate
whose Riemann–Hurwitz signatures have no period divisible by that order is excluded.
"""
from fractions import Fraction as Fr
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import re
import sys

import sympy

ROW = int(sys.argv[1])
TAB = sys.argv[2] if len(sys.argv) > 2 else "T2"
CONFIG = {
    ("T1", 12): dict(a=1, c=6, s=Fr(1, 2), order=6),
    22: dict(a=1, c=14, s=Fr(1, 14), order=28),
    23: dict(a=1, c=10, s=Fr(2, 5), order=10),
    25: dict(a=1, c=10, s=Fr(2, 5), order=10),
    27: dict(a=1, c=10, s=Fr(2, 5), order=10),
}
C = CONFIG[(TAB, ROW)] if TAB == "T1" else CONFIG[ROW]
MASK = "Table1Mask" if TAB == "T1" else "Table2Mask"
TB = "Table 1" if TAB == "T1" else "Table 2"
txt = Path(f"Paper60/OpusFour/{MASK}.lean").read_text()
sec = txt[txt.index(f"namespace {TAB}Row{ROW}\n"):txt.index(f"end {TAB}Row{ROW}\n")]
N = int(re.search(r"gammaDelta (\d+) Da", sec).group(1))
mask = int(re.search(r"def m : ℕ := (\d+)", sec).group(1))
g = int(re.search(r"genus H = (\d+)", sec).group(1))
cands = [int(x) for x in re.search(r"candidates : Nat.card \(Aut H\) ∈ \(\[([\d, ]+)\]", sec).group(1).split(",")]
S = sorted(d for d in range(N) if (mask >> d) & 1)
K = 2 * g - 2
a, c, s, o = C["a"], C["c"], C["s"], C["order"]
q = max(x for x in range(1, N + 1) if N % x == 0 and all((pow(d, -1, N) - d) % x == 0 for d in S))
assert all((d + q) % N in S for d in S)
# symbolic conjugates
b_, c_, d_, e_ = sympy.symbols("b c d e")
Gm = sympy.Matrix([[1 - a * c * sympy.Rational(s.numerator, s.denominator), a * a * sympy.Rational(s.numerator, s.denominator)],
                   [-c * c * sympy.Rational(s.numerator, s.denominator), 1 + a * c * sympy.Rational(s.numerator, s.denominator)]])
gam = sympy.Matrix([[d_ + q * e_, b_], [N * c_, d_]])
conj = []
for M in (Gm * gam * Gm.inv(), Gm.inv() * gam * Gm):
    M = M.applyfunc(sympy.expand)
    for x in M:
        assert all(v.is_integer for v in sympy.Poly(x, b_, c_, d_, e_).coeffs()), x
    ll = sympy.expand(M[1, 0] / N)
    lr = sympy.expand((M[1, 1] - d_) / q)
    assert all(v.is_integer for v in sympy.Poly(ll, b_, c_, d_, e_).coeffs())
    assert all(v.is_integer for v in sympy.Poly(lr, b_, c_, d_, e_).coeffs())
    conj.append((M[0, 0], M[0, 1], ll, lr))
def lean_lin(x):
    x = sympy.expand(x)
    sub = {b_: sympy.Symbol("B"), c_: sympy.Symbol("c"), d_: sympy.Symbol("D"), e_: sympy.Symbol("k")}
    t = str(x.subs(sub))
    return t.replace("B", "h 0 1").replace("D", "h 1 1").replace("**", "^")
def fr(x):
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator} / {x.denominator}"
acs, a2s, c2s = a * c * s, a * a * s, c * c * s
Gs = f"!![{fr(1 - acs)}, {fr(a2s)}; {fr(-c2s)}, {fr(1 + acs)}]"
Gis = f"!![{fr(1 + acs)}, {fr(-a2s)}; {fr(c2s)}, {fr(1 - acs)}]"
As = f"!![{a}, 0; {c}, 1]"
Ts = f"!![1, {fr(s)}; 0, 1]"
def Gpow(k):
    return [1 - acs * k, a2s * k, -c2s * k, 1 + acs * k]
P = Gpow(o)
assert all(Fr(x).denominator == 1 for x in P) and int(P[2]) % N == 0 and int(P[3]) % N in S
maxdiv = [o // p for p in sympy.primefactors(o)]
nonmem = []
for mm in maxdiv:
    Q = Gpow(mm)
    if Fr(Q[1]).denominator != 1:
        nonmem.append((mm, "frac", Fr(Q[1])))
    else:
        assert all(Fr(x).denominator == 1 for x in Q)
        if int(Q[2]) % N != 0:
            nonmem.append((mm, "ll", int(Q[2])))
        else:
            assert int(Q[3]) % N not in S
            nonmem.append((mm, "lr", int(Q[3])))
m = cands[0]
exps, kept = [], []
for n in cands[1:]:
    if 6 * K >= n:
        kept.append(n); continue
    D = [x for x in range(2, n + 1) if n % x == 0]
    sigs = [t for t in combinations_with_replacement(D, 3) if sum(n // e for e in t) + K == n]
    per = sorted({e for t in sigs for e in t})
    if sigs and all(e % o for e in per):
        exps.append((n, D, sigs, per))
    else:
        kept.append(n)
assert exps
phi = sum(1 for x in range(1, N) if gcd(x, N) == 1)
lst = lambda xs: "[" + ", ".join(map(str, xs)) + "]"
ns = f"Paper60.OpusBases.{TAB}Row{ROW}Cusp"
mods = f"Paper60.OpusFour.{MASK}.{TAB}Row{ROW}"
newc = [m] + kept

def order_block():
    out = f"""theorem G_pow_mem : G ^ {o} ∈ K0 := by
  refine mem_K0_of _ ({int(P[0])}) ({int(P[1])}) ({int(P[2])}) ({int(P[3])}) (by norm_num) ?_ (by decide) (by decide +kernel)
  rw [G_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

"""
    for (mm, kind, val) in nonmem:
        if kind == "frac":
            out += f"""theorem G_pow{mm}_not_mem : G ^ {mm} ∉ K0 := by
  intro h
  obtain ⟨γ, -, he⟩ := Subgroup.mem_map.mp h
  have h01 := congrArg (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) he
  simp only [coe_map, G_pow] at h01
  norm_num at h01
  have h5 : (({val.denominator} * γ 0 1 : ℤ) : ℝ) = (({val.numerator} : ℤ) : ℝ) := by push_cast; linarith
  have h5' : {val.denominator} * γ 0 1 = {val.numerator} := by exact_mod_cast h5
  omega

"""
        else:
            out += f"""theorem G_pow{mm}_not_mem : G ^ {mm} ∉ K0 := by
  intro h
  obtain ⟨γ, hγ, he⟩ := Subgroup.mem_map.mp h
  have h11 := congrArg (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) he
  simp only [coe_map, G_pow] at h11
  norm_num at h11
  have h11' : γ 1 1 = {val} := by exact_mod_cast h11
  have hR := ((mem_H_iff' γ).mp hγ).2
  rw [h11'] at hR
  revert hR
  decide

"""
    names = " ".join(f"hn{mm}" for mm, _, _ in nonmem)
    out += f"""/-- **`uAut` has order {o}.** -/
theorem orderOf_uAut : orderOf uAut = {o} := by
  have hk : uAut ^ {o} = 1 := (uAut_pow_eq_one_iff {o}).mpr G_pow_mem
  have hd : orderOf uAut ∣ {o} := orderOf_dvd_of_pow_eq_one hk
"""
    for mm, _, _ in nonmem:
        out += f"""  have hn{mm} : ¬ orderOf uAut ∣ {mm} := fun h ↦
    G_pow{mm}_not_mem ((uAut_pow_eq_one_iff {mm}).mp (orderOf_dvd_iff_pow_eq_one.mp h))
"""
    out += f"""  generalize orderOf uAut = q at hd {names}
  have hq : q ≤ {o} := Nat.le_of_dvd (by norm_num) hd
  interval_cases q <;> first | rfl | (exfalso; revert hd {names}; decide)
"""
    return out


ORDER_BLOCK = order_block()
NQ = N // q
X0 = [lean_lin(x) for x in conj[0]]
X1 = [lean_lin(x) for x in conj[1]]


def memD(i, n, D, per):
    B = n // 8 + 1
    out = f"""def D{i} : List ℕ := {lst(D)}

theorem mem_D{i}_small : ∀ x < {B}, x ∣ {n} → x ≤ 1 ∨ x ∈ D{i} := by
  decide +kernel

theorem mem_D{i} : ∀ x, 2 ≤ x → x ∣ {n} → x ∈ D{i} := by
  intro x h2 hd
  rcases Nat.lt_or_ge x {B} with hx | hx
  · exact (mem_D{i}_small x hx hd).resolve_left (by omega)
  · obtain ⟨q, hq⟩ := hd
    have hq8 : q < 8 := by nlinarith
    interval_cases q
"""
    for qq in range(8):
        if qq > 0 and n % qq == 0:
            out += f"    · have : x = {n // qq} := by omega\n      subst this\n      decide\n"
        else:
            out += "    · omega\n"
    out += f"""
set_option maxRecDepth 100000 in
theorem triple{i} : ∀ a ∈ D{i}, ∀ b ∈ D{i}, ∀ c ∈ D{i},
    {n} / a + {n} / b + {n} / c + {K} = {n} →
      a ∈ ({lst(per)} : List ℕ) ∧ b ∈ ({lst(per)} : List ℕ) ∧ c ∈ ({lst(per)} : List ℕ) := by
  decide +kernel

theorem card_ne{i} : Nat.card (Analytic.Aut H) ≠ {n} := by
  rw [Nat.card_congr (MeromorphicComparison.comapEquiv (X := X) (Y := X))]
  refine card_ne_of_fixed (X := X) ({lst(per)} : List ℕ) D{i} mem_D{i} triple{i} (by norm_num)
    (by norm_num) (by norm_num) (by rw [k_genus]; norm_num) uAut x0 uAut_x0
    (by rw [orderOf_uAut]; norm_num) ?_
  rw [orderOf_uAut]
  decide

"""
    return out



src = f"""import Paper60.OpusFour.{MASK}
import Paper60.OpusFour.Table2Tgap
import Paper60.AutomorphismLiftingWork.L36Six
import Paper60.NearHurwitzWork.Exclude

/-! # {TB}, row {ROW}: candidates narrowed by an automorphism fixing the cusp `{a}/{c}`

Generated by certificates/opusbases/cusp.py {ROW}{" T1" if TAB == "T1" else ""}. `X_Δ({N})` has genus {g}, `Δ` has {len(S)} residues (`RS`) and
the candidates are `{lst(cands)}` (`{MASK}.{TAB}Row{ROW}.candidates`). The parabolic element
`G = {Gs.replace("!!", "")} = A·[[1, {fr(s)}], [0, 1]]·A⁻¹`, `A = {As.replace("!!", "")}`, fixes the cusp `A∞ = {a}/{c}`
and normalizes `Γ_Δ({N})` (`conj_mem`; for `γ = [[d + {q}e, b], [{N}c, d]]` both conjugates are integral and
change `d` by a multiple of `{q}`). By `G_pow`, the induced automorphism has order {o} (`orderOf_uAut`), and it
fixes the cusp (`uAut_x0`). At {", ".join(str(e[0]) for e in exps)} the Riemann–Hurwitz signatures are
{"; ".join(str(e[2]) for e in exps)}, with no period divisible by {o}, so
`Nat.card (Aut H) ∈ {lst(newc)}` (`candidates'`). -/

namespace {ns}

open Matrix Matrix.SpecialLinearGroup TauCeti TauCeti.RiemannSurface MeromorphicFunction
open CongruenceSubgroup NormalizerLean Paper60.NearHurwitzWork {mods}
open scoped MatrixGroups OnePoint

noncomputable section

abbrev X := Analytic.Curve H

local instance : CompactSpace X := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X := H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The residues of `Δ`. -/
def RS : Finset (ZMod {N}) := {{{", ".join(map(str, S))}}}

theorem mask_iff : ∀ x : ZMod {N}, (m.testBit x.val = true ↔ x ∈ RS) := by
  decide +kernel

theorem mem_Da_iff' {{u : (ZMod {N})ˣ}} : u ∈ Da ↔ (u : ZMod {N}) ∈ RS := by
  rw [Da_eq, Paper60.IndependentWork.GenusEnumeration.mem_maskSub]
  exact mask_iff _

theorem mem_H_iff' (γ : SL(2, ℤ)) :
    γ ∈ H ↔ ((γ 1 0 : ℤ) : ZMod {N}) = 0 ∧ ((γ 1 1 : ℤ) : ZMod {N}) ∈ RS := by
  rw [mem_gammaDelta_entries_iff]
  constructor
  · rintro ⟨h0, u, hu, he⟩
    exact ⟨h0, he ▸ mem_Da_iff'.mp hu⟩
  · rintro ⟨h0, h1⟩
    have h4 : ∀ x ∈ RS, x ^ {phi} = 1 := by decide +kernel
    refine ⟨h0, Units.ofPowEqOne _ {phi} (h4 _ h1) (by decide), ?_, ?_⟩
    · exact mem_Da_iff'.mpr (by rw [Units.val_ofPowEqOne]; exact h1)
    · rw [Units.val_ofPowEqOne]

abbrev K0 : Subgroup SL(2, ℝ) := gammaDeltaReal {N} Da

theorem mem_K0_of (g : SL(2, ℝ)) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; c, d])
    (hc : ((c : ℤ) : ZMod {N}) = 0) (hd : ((d : ℤ) : ZMod {N}) ∈ RS) : g ∈ K0 := by
  let h' : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact hdet⟩
  have h'10 : h' 1 0 = c := rfl
  have h'11 : h' 1 1 = d := rfl
  refine Subgroup.mem_map.mpr ⟨h', (mem_H_iff' h').mpr ⟨by rw [h'10]; exact hc,
    by rw [h'11]; exact hd⟩, ?_⟩
  apply Subtype.ext
  rw [hg]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem coe_map (h : SL(2, ℤ)) :
    ((map (Int.castRingHom ℝ) h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((h 0 0 : ℤ) : ℝ), (h 0 1 : ℝ); (h 1 0 : ℝ), (h 1 1 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The parabolic element fixing the cusp `{a}/{c}`. -/
def G : SL(2, ℝ) := ⟨{Gs}, by rw [det_fin_two_of]; norm_num⟩

theorem coe_G : (G : Matrix (Fin 2) (Fin 2) ℝ) = {Gs} := rfl

theorem coe_G_inv : ((G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = {Gis} := by
  rw [coe_inv, coe_G, adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

set_option maxHeartbeats 4000000 in
/-- **Conjugation by `G^{{±1}}` preserves `Γ_Δ({N})`.** -/
theorem conj_mem {{γ : SL(2, ℝ)}} (hγ : γ ∈ K0) : G * γ * G⁻¹ ∈ K0 ∧ G⁻¹ * γ * G ∈ K0 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hγ
  obtain ⟨h0, h1⟩ := (mem_H_iff' h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod {N}) hdetZ
  push_cast at hdet
  have had : ((h 0 0 : ℤ) : ZMod {N}) * ((h 1 1 : ℤ) : ZMod {N}) = 1 := by
    linear_combination hdet + ((h 0 1 : ℤ) : ZMod {N}) * h0
  have check : ∀ d ∈ RS, ∀ a : ZMod {N}, a * d = 1 →
      {NQ} * (a - d) = 0 ∧ ∀ x : ZMod {N}, d + {q} * x ∈ RS := by
    decide +kernel
  obtain ⟨hae, hres⟩ := check _ h1 _ had
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ {N}).mp h0
  have hae' : (({NQ} * (h 0 0 - h 1 1) : ℤ) : ZMod {N}) = 0 := by push_cast; exact hae
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ {N}).mp hae'
  have ha : h 0 0 = h 1 1 + {q} * k := by push_cast at hk; omega
  push_cast at hc
  constructor
  · refine mem_K0_of _ ({X0[0]}) ({X0[1]})
      ({N} * ({X0[2]})) (h 1 1 + {q} * ({X0[3]})) ?_ ?_ ?_ ?_
    · linear_combination hdetZ - h 1 1 * ha + h 0 1 * hc
    · rw [coe_mul, coe_mul, coe_map, coe_G, coe_G_inv, hc, ha, mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · push_cast
      rw [show ({N} : ZMod {N}) = 0 by decide]
      ring
    · have := hres (({X0[3]} : ℤ) : ZMod {N})
      push_cast at this ⊢
      exact this
  · refine mem_K0_of _ ({X1[0]}) ({X1[1]})
      ({N} * ({X1[2]})) (h 1 1 + {q} * ({X1[3]})) ?_ ?_ ?_ ?_
    · linear_combination hdetZ - h 1 1 * ha + h 0 1 * hc
    · rw [coe_mul, coe_mul, coe_map, coe_G, coe_G_inv, hc, ha, mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · push_cast
      rw [show ({N} : ZMod {N}) = 0 by decide]
      ring
    · have := hres (({X1[3]} : ℤ) : ZMod {N})
      push_cast at this ⊢
      exact this

theorem G_mem_normalizer : G ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ (conj_mem hh).1, fun hh ↦ ?_⟩
  have := (conj_mem hh).2
  simpa [mul_assoc] using this

abbrev piZ : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

theorem ker_piZ_le : piZ.ker ≤ K0 := by
  rw [QuotientGroup.ker_mk']
  intro g hg
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
  · exact K0.one_mem
  · exact neg_one_mem_gammaDeltaReal {N} Da neg_one_mem_Da

theorem image_K0 : K0.map piZ = Analytic.projectiveGroup H := by
  change (gammaDeltaReal {N} Da).map piZ = _
  rw [gammaDeltaReal, Subgroup.map_map]
  rfl

theorem comap_image_K0 : (K0.map piZ).comap piZ = K0 :=
  Subgroup.comap_map_eq_self ker_piZ_le

theorem piG_mem : piZ G ∈ Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) := by
  rw [← image_K0]
  change G ∈ (Subgroup.normalizer ((K0.map piZ : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))).comap piZ
  rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    comap_image_K0]
  exact G_mem_normalizer

abbrev gT : Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) := ⟨piZ G, piG_mem⟩

/-- **The modular automorphism induced by `G`.** -/
def uAut : Analytic.Aut H := Analytic.normalizerAut gT

theorem uAut_isModular : Analytic.IsModular uAut := Analytic.normalizerAut_isModular gT

theorem uAut_pow_eq_one_iff (n : ℕ) : uAut ^ n = 1 ↔ G ^ n ∈ K0 := by
  rw [uAut, ← L36.normalizerAut_pow, ← L36.normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, ← comap_image_K0, image_K0]
  rw [Subgroup.mem_comap, Subgroup.coe_pow, map_pow]

theorem G_pow (n : ℕ) : ((G ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![1 - ({fr(acs)} : ℝ) * (n : ℝ), ({fr(a2s)} : ℝ) * (n : ℝ); -({fr(c2s)} : ℝ) * (n : ℝ),
      1 + ({fr(acs)} : ℝ) * (n : ℝ)] := by
  induction n with
  | zero =>
    rw [pow_zero, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, coe_mul, ih, coe_G, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

{ORDER_BLOCK}
/-- `A`, with `A∞ = {a}/{c}`. -/
def A : SL(2, ℤ) := ⟨{As}, by rw [det_fin_two_of]; norm_num⟩

/-- The translation `τ ↦ τ + {fr(s)}`. -/
def T : SL(2, ℝ) := ⟨{Ts}, by rw [det_fin_two_of]; norm_num⟩

theorem G_mul_A : G * map (Int.castRingHom ℝ) A = map (Int.castRingHom ℝ) A * T := by
  apply Subtype.ext
  rw [coe_mul, coe_mul, coe_map, coe_G]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, T] <;> norm_num

/-- The cusp `{a}/{c}`. -/
abbrev x0 : Analytic.Curve H := Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z A)

/-- **`uAut` fixes the cusp `{a}/{c}`.** -/
theorem uAut_x0 : uAut x0 = x0 := by
  change Subgroup.compactifiedQuotientConj _
    (Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z A)) = _
  rw [Subgroup.compactifiedQuotientConj_ofCusp]
  unfold Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  change (gT : PSL(2, ℝ)) • (sl2zToPSL2R A • (OnePoint.infty : OnePoint ℝ)) =
    sl2zToPSL2R A • OnePoint.infty
  rw [sl2zToPSL2R_apply, smul_smul]
  change ((QuotientGroup.mk G : PSL(2, ℝ)) * QuotientGroup.mk (map (Int.castRingHom ℝ) A)) • _ = _
  rw [← QuotientGroup.mk_mul, G_mul_A, QuotientGroup.mk_mul, mul_smul]
  congr 1
  exact (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff T).mpr rfl

/-! ### The exclusions -/

theorem k_genus : genus ℂ (MeromorphicFunction X) = {g} :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans genus_H)

instance finiteFieldAut : Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [k_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X) (Y := X)).injective

"""
for i, (n, D, sigs, per) in enumerate(exps):
    src += memD(i, n, D, per)
src += f"""/-- **{TB}, row {ROW}: the candidate list narrowed to {lst(newc)}.** -/
theorem candidates' : Nat.card (Analytic.Aut H) ∈ ({lst(newc)} : List ℕ) := by
  have hmem := candidates
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
  rcases hmem with {" | ".join("h" for _ in cands)}
""" + "".join(f"  · exact absurd h card_ne{exps.index(e)}\n" if (e := next((x for x in exps if x[0] == n), None)) else "  · omega\n" for n in cands) + f"""
end

end {ns}

#print axioms {ns}.conj_mem
#print axioms {ns}.orderOf_uAut
#print axioms {ns}.uAut_x0
#print axioms {ns}.candidates'
"""
Path(f"Paper60/OpusBases/{TAB}Row{ROW}Cusp.lean").write_text(src)
print("ok", ROW, N, "q", q, "order", o, "excluded", [(e[0], e[2]) for e in exps], "left", newc)
