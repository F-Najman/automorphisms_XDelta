"""Generate Paper60/X0Batch/Cover69.lean and Cover120.lean: the unramified double covers
X_Δ(N) → X₀(N) of Table 1, zero-based rows 32 (N = 69) and 38 (N = 120).

Run from lean/ with `python3 -B certificates/x0batch/covers.py`. The script computes the residue set
of Δ, the indices, cusp counts and genera, and writes Lean files in which every number is checked
by evaluation. The cusp generator of Γ₀(N) at γ∞ has lower-right entry 1 + w a c with N ∣ w c²;
at 69 this forces 69 ∣ w c, at 120 it forces 60 ∣ w c, and 1, 61 ∈ Δ, so every cusp stabilizer lies
in Γ_Δ(N) and each cusp of X₀(N) has two preimages.
"""
from math import gcd
from pathlib import Path

CASES = [
    # row, N, generators besides -1, constant K with N | w c^2 => K * (w c) = 0 mod N
    (32, 69, [44], 1),
    (38, 120, [7, 71, 61], 2),
]


def subgroup(n, gens):
    s, todo = {1}, [1]
    while todo:
        x = todo.pop()
        for g in gens + [n - 1]:
            y = x * g % n
            if y not in s:
                s.add(y)
                todo.append(y)
    return sorted(s)


def order(x, n):
    return next(k for k in range(1, n + 1) if pow(x, k, n) == 1)


def primes(n):
    out, p = [], 2
    while n > 1:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    return out


def phi(m):
    return sum(1 for k in range(1, m + 1) if gcd(k, m) == 1)


for row, n, gens, k in CASES:
    S = subgroup(n, gens)
    units = [d for d in range(n) if gcd(d, n) == 1]
    assert 2 * len(S) == len(units)
    expo = next(e for e in range(1, n) if all(pow(x, e, n) == 1 for x in S))
    ps = primes(n)
    mu = n
    for p in ps:
        mu = mu * (p + 1) // p
    c0 = sum(phi(gcd(d, n // d)) for d in range(1, n + 1) if n % d == 0)
    e2 = sum(1 for x in range(n) if (x * x + 1) % n == 0)
    e3 = sum(1 for x in range(n) if (x * x - x + 1) % n == 0)
    assert e2 == 0 and e3 == 0
    g0 = (12 + mu - 6 * c0) // 12
    g = (12 + 2 * mu - 12 * c0) // 12
    assert 12 * g0 == 12 + mu - 6 * c0 and 12 * g == 12 + 2 * mu - 12 * c0
    assert 2 * g - 2 == 2 * (2 * g0 - 2)
    # every cusp stabilizer lifts: K * x = 0 forces 1 + x in S
    assert all((1 + x) % n in S for x in range(n) if k * x % n == 0)
    assert all(k * (a * b) % n == 0 for a in range(n) for b in range(n) if a * b * b % n == 0)
    sset = "{" + ", ".join(map(str, S)) + "}"
    pset = "{" + ", ".join(map(str, ps)) + "}"
    if len(gens) == 1:
        (u1,) = gens
        o1 = order(u1, n)
        assert len({pow(u1, j, n) for j in range(o1)} ^ set(S)) == 0
        memof = f"""theorem mem_Da_of {{u : (ZMod {n})ˣ}} (hu : (u : ZMod {n}) ∈ S) : u ∈ Da := by
  let v : (ZMod {n})ˣ := (NormalizerLean.Table1.entries {row}).unit₁
  have hv : Subgroup.zpowers v ≤ Da :=
    le_trans le_sup_right (le_trans le_sup_left le_sup_left)
  have h1 : (v : ZMod {n}) = {u1} := by
    decide +kernel
  have check : ∀ x ∈ S, ∃ j, j < {o1} ∧ ({u1} : ZMod {n}) ^ j = x := by
    decide +kernel
  obtain ⟨j, -, hj⟩ := check _ hu
  have hu' : u = v ^ j := Units.ext (by rw [Units.val_pow_eq_pow_val, h1, hj])
  rw [hu']
  exact hv (Subgroup.npow_mem_zpowers _ j)
"""
    else:
        u1, u2, u3 = gens
        o1, o2, o3 = (order(x, n) for x in gens)
        memof = f"""theorem mem_Da_of {{u : (ZMod {n})ˣ}} (hu : (u : ZMod {n}) ∈ S) : u ∈ Da := by
  let m : (ZMod {n})ˣ := -1
  let v : (ZMod {n})ˣ := (NormalizerLean.Table1.entries {row}).unit₁
  let w : (ZMod {n})ˣ := (NormalizerLean.Table1.entries {row}).unit₂
  let z : (ZMod {n})ˣ := (NormalizerLean.Table1.entries {row}).unit₃
  have hm : Subgroup.zpowers m ≤ Da :=
    le_trans le_sup_left (le_trans le_sup_left le_sup_left)
  have hv : Subgroup.zpowers v ≤ Da :=
    le_trans le_sup_right (le_trans le_sup_left le_sup_left)
  have hw : Subgroup.zpowers w ≤ Da := le_trans le_sup_right le_sup_left
  have hz : Subgroup.zpowers z ≤ Da := le_sup_right
  have h1 : (v : ZMod {n}) = {u1} := by
    decide +kernel
  have h2 : (w : ZMod {n}) = {u2} := by
    decide +kernel
  have h3 : (z : ZMod {n}) = {u3} := by
    decide +kernel
  have check : ∀ x ∈ S, ∃ i, i < 2 ∧ ∃ j, j < {o1} ∧ ∃ k, k < {o2} ∧ ∃ l, l < {o3} ∧
      (-1 : ZMod {n}) ^ i * ({u1} : ZMod {n}) ^ j * ({u2} : ZMod {n}) ^ k *
        ({u3} : ZMod {n}) ^ l = x := by
    decide +kernel
  obtain ⟨i, -, j, -, k, -, l, -, hijkl⟩ := check _ hu
  have hu' : u = m ^ i * v ^ j * w ^ k * z ^ l :=
    Units.ext (by
      rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, h1, h2,
        h3, Units.val_neg, Units.val_one, hijkl])
  rw [hu']
  exact Da.mul_mem (Da.mul_mem (Da.mul_mem (hm (Subgroup.npow_mem_zpowers _ i))
    (hv (Subgroup.npow_mem_zpowers _ j))) (hw (Subgroup.npow_mem_zpowers _ k)))
    (hz (Subgroup.npow_mem_zpowers _ l))
"""
    gens_doc = ", ".join(map(str, gens))
    src = f"""import Paper60.X0Batch.Starter
import Paper60.AutomorphismLiftingWork.L48Genus
import Paper60.SectionEight.DiamondNormalizer
import Paper60.SectionEight.DiamondCovers

/-! # Table 1, row {row}: the unramified double cover `X_Δ({n}) → X₀({n})`

Generated by certificates/x0batch/covers.py. `Δ = ⟨−1, {gens_doc}⟩` is the exact subgroup of
`NormalizerLean.Table1.entries {row}`, with residue set `S` of order {len(S)} and index two.

* `Γ_Δ({n})` has index `2 · {mu} = {2 * mu}` and no elliptic points (already `Γ₀({n})` has none).
* The stabilizer of the cusp `γ ∞` of `Γ₀({n})` is generated by a matrix with lower-right entry
  `1 + w a c`, where `{n} ∣ w c²`. A finite check gives `{k} · w c ≡ 0` and then `1 + w a c ∈ Δ`, so
  each of the {c0} cusps of `X₀({n})` has two preimages: `X_Δ({n})` has {2 * c0} cusps and genus {g}.
* `X₀({n})` has genus {g0}. Since `2 · {g} − 2 = 2 (2 · {g0} − 2)`, the forgetful map of degree two
  is unramified, so it is a covering map (`cover`), and its deck group has order two
  (`card_deckGroup`). -/

namespace Paper60.X0Batch.Cover{n}

open Matrix.SpecialLinearGroup MulAction TauCeti TauCeti.RiemannSurface CongruenceSubgroup
open Paper60.Analytic Paper60.ClaudeWork.DescentModular Paper60.SectionEight
open scoped MatrixGroups OnePoint UpperHalfPlane

noncomputable section

/-- The subgroup of Table 1, row {row}. -/
abbrev Da : Subgroup (ZMod {n})ˣ := (NormalizerLean.Table1.entries {row}).subgroup

abbrev H : Subgroup SL(2, ℤ) := gammaDelta {n} Da

theorem Da_index : Da.index = 2 := (NormalizerLean.Table1.indices {row}).1

/-- The residues of `Δ`. -/
def S : Finset (ZMod {n}) := {sset}

/-- The units with residue in `S`. -/
def Sg : Subgroup (ZMod {n})ˣ where
  carrier := {{u | (u : ZMod {n}) ∈ S}}
  one_mem' := by
    show ((1 : (ZMod {n})ˣ) : ZMod {n}) ∈ S
    decide +kernel
  mul_mem' := by
    intro a b ha hb
    have key : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by decide +kernel
    show ((a * b : (ZMod {n})ˣ) : ZMod {n}) ∈ S
    rw [Units.val_mul]
    exact key _ ha _ hb
  inv_mem' := by
    intro a ha
    have key : ∀ x ∈ S, ∀ y : ZMod {n}, x * y = 1 → y ∈ S := by decide +kernel
    show ((a⁻¹ : (ZMod {n})ˣ) : ZMod {n}) ∈ S
    exact key _ ha _ (Units.mul_inv a)

theorem mem_Sg {{u : (ZMod {n})ˣ}} : u ∈ Sg ↔ (u : ZMod {n}) ∈ S := Iff.rfl

theorem Da_le_Sg : Da ≤ Sg := by
  change NormalizerLean.Table1.delta _ _ _ ≤ _
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
    exact (Subgroup.zpowers_le).mpr (mem_Sg.mpr (by decide +kernel))

{memof}
theorem mem_Da_iff {{u : (ZMod {n})ˣ}} : u ∈ Da ↔ (u : ZMod {n}) ∈ S :=
  ⟨fun h ↦ Da_le_Sg h, mem_Da_of⟩

theorem neg_one_mem_Da : (-1 : (ZMod {n})ˣ) ∈ Da :=
  mem_Da_iff.mpr (by decide +kernel)

theorem mem_H_iff (g : SL(2, ℤ)) :
    g ∈ H ↔ ((g 1 0 : ℤ) : ZMod {n}) = 0 ∧ ((g 1 1 : ℤ) : ZMod {n}) ∈ S := by
  rw [mem_gammaDelta_entries_iff]
  constructor
  · rintro ⟨h0, u, hu, he⟩
    exact ⟨h0, he ▸ mem_Da_iff.mp hu⟩
  · rintro ⟨h0, h1⟩
    have hx : ∀ x ∈ S, x ^ {expo} = 1 := by decide +kernel
    refine ⟨h0, Units.ofPowEqOne _ {expo} (hx _ h1) (by decide), ?_, ?_⟩
    · exact mem_Da_iff.mpr (by rw [Units.val_ofPowEqOne]; exact h1)
    · rw [Units.val_ofPowEqOne]

theorem center_le_H : Subgroup.center SL(2, ℤ) ≤ H :=
  center_le_iff_neg_one_mem.mpr ((neg_one_mem_gammaDelta_iff {n} Da).mpr neg_one_mem_Da)

theorem residues_of_mem {{g : SL(2, ℤ)}} (hg : g ∈ H) :
    ((g 1 1 : ℤ) : ZMod {n}) ∈ S ∧
      (((g 0 0 + g 1 1 : ℤ) : ZMod {n}) - ((g 1 1 : ℤ) : ZMod {n})) * ((g 1 1 : ℤ) : ZMod {n}) =
        1 := by
  obtain ⟨h1, h2⟩ := (mem_H_iff g).mp hg
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod {n}) hdetZ
  push_cast at hdet ⊢
  rw [h1, mul_zero, sub_zero] at hdet
  exact ⟨h2, by rw [add_sub_cancel_right]; exact hdet⟩

theorem ellipticTwo :
    Nat.card {{q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2}} = 0 := by
  apply H.card_orderTwoElliptic_map_eq_zero
  intro γ h
  obtain ⟨h1, h2⟩ := residues_of_mem h
  rw [L48.trace_conj] at h2
  have hS : (ModularGroup.S 0 0 + ModularGroup.S 1 1 : ℤ) = 0 := by
    simp [ModularGroup.coe_S]
  rw [hS] at h2
  push_cast at h2
  have check : ∀ d ∈ S, (0 - d) * d = 1 → False := by decide +kernel
  exact check _ h1 h2

theorem ellipticThree :
    Nat.card {{q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3}} = 0 := by
  apply H.card_orderThreeElliptic_map_eq_zero
  intro γ h
  obtain ⟨h1, h2⟩ := residues_of_mem h
  rw [L48.trace_conj] at h2
  have hS : ((ModularGroup.T⁻¹ * ModularGroup.S) 0 0 +
      (ModularGroup.T⁻¹ * ModularGroup.S) 1 1 : ℤ) = -1 := by
    simp only [coe_mul, ModularGroup.coe_T_inv, ModularGroup.coe_S]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hS] at h2
  push_cast at h2
  have check : ∀ d ∈ S, (-1 - d) * d = 1 → False := by decide +kernel
  exact check _ h1 h2

theorem subgroupOf_eq : H.subgroupOf (Gamma0 {n}) = Da.comap (gamma0UnitMap {n}) :=
  Level37.gammaDelta_subgroupOf {n} Da

theorem relIndex_H : H.relIndex (Gamma0 {n}) = 2 := by
  rw [Subgroup.relIndex, subgroupOf_eq,
    Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap {n}) from
      Gamma0Map_toHomUnits_surjective (N := {n})),
    Da_index]

theorem gamma0_index : (Gamma0 {n}).index = {mu} := by
  have h := Gamma0_index_mul_prod_primeFactors (N := {n})
  have hp : ({n} : ℕ).primeFactors = {pset} := by decide +kernel
  rw [hp] at h
  simp at h
  omega

theorem H_le : H ≤ Gamma0 {n} := gammaDelta_le_gamma0 {n} Da

theorem H_index : H.index = {2 * mu} := by
  rw [← Subgroup.relIndex_mul_index H_le, relIndex_H, gamma0_index]

theorem H_withCenter : H.withCenter = H :=
  Subgroup.withCenter_eq_self_iff.mpr center_le_H

theorem gamma0_cusps : Nat.card ((Gamma0 {n}).map sl2zToPSL2R).CuspOrbit = {c0} := by
  rw [card_cuspOrbit_Gamma0]
  decide +kernel

abbrev HR : Subgroup PSL(2, ℝ) := H.map sl2zToPSL2R
abbrev GR : Subgroup PSL(2, ℝ) := (Gamma0 {n}).map sl2zToPSL2R

theorem cover_le : HR ≤ GR := Subgroup.map_mono H_le

theorem projectiveRelIndex : HR.relIndex GR = 2 := by
  have hh := H.relIndex_map_sl2zToPSL2R
  rw [H_withCenter, H_index] at hh
  have hg := (Gamma0 {n}).relIndex_map_sl2zToPSL2R
  rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    (CongruenceSubgroup.neg_one_mem_Gamma0 (N := {n}))), gamma0_index] at hg
  have hm := Subgroup.relIndex_mul_relIndex HR GR psl2zToPSL2R.range
    cover_le (Gamma0 {n}).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [hg, hh] at hm
  generalize HR.relIndex GR = r at hm ⊢
  omega

instance : HR.IsFiniteRelIndex GR := ⟨by rw [projectiveRelIndex]; decide⟩

instance : (HR.subgroupOf GR).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer cover_le).mpr (Level37.map_le_normalizer {n} Da)

/-! ### Cusps -/

/-- The image of a cusp generator of `Γ₀({n})` in `(ℤ/{n})ˣ` is `1 + w a c` with `{n} ∣ w c²`, and
it lies in `Δ`. -/
theorem cuspGenerator_mem (γ : SL(2, ℤ)) : (cuspGeneratorGamma0 {n} γ : SL(2, ℤ)) ∈ H := by
  let g := cuspGeneratorGamma0 {n} γ
  let u := gamma0UnitMap {n} g
  apply mem_gammaDelta_iff.mpr
  refine ⟨g.property, u, ?_, rfl⟩
  let w : ℤ := cuspWidthGamma0 {n} γ
  let c : ℤ := γ 1 0
  have hd : ({n} : ℤ) ∣ w * c ^ 2 := natCast_dvd_cuspWidthGamma0_mul_sq {n} γ
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ {n}).mpr hd
  push_cast at he
  have check : ∀ a b : ZMod {n}, a * b ^ 2 = 0 → {k} * (a * b) = 0 := by decide +kernel
  have check2 : ∀ x : ZMod {n}, {k} * x = 0 → 1 + x ∈ S := by decide +kernel
  have hwc := check _ _ he
  apply mem_Da_of
  change (Gamma0Map {n} g : ZMod {n}) ∈ S
  rw [Gamma0Map_cuspGeneratorGamma0]
  change ((1 + w * γ 0 0 * c : ℤ) : ZMod {n}) ∈ S
  push_cast
  apply check2
  linear_combination ((γ 0 0 : ℤ) : ZMod {n}) * hwc

theorem cusp_stabilizer_le (γ : SL(2, ℤ)) :
    stabilizer GR (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) ≤ HR.subgroupOf GR := by
  let D := cuspDatumGamma0 {n} γ
  change stabilizer GR D.cusp ≤ HR.subgroupOf GR
  rw [← D.zpowers_generator, Subgroup.zpowers_le]
  change ((D.generator : GR) : PSL(2, ℝ)) ∈ HR
  rw [cuspDatumGamma0_generator]
  exact Subgroup.mem_map_of_mem _ (cuspGenerator_mem γ)

theorem cuspFiber_card (C : GR.CuspOrbit) :
    Nat.card {{D : HR.CuspOrbit // Subgroup.cuspOrbitMap cover_le D = C}} = 2 := by
  obtain ⟨γ, rfl⟩ := (Gamma0 {n}).cuspOrbitOfSL2Z_surjective C
  let x : OnePoint ℝ := sl2zToPSL2R γ • ∞
  let K := HR.subgroupOf GR
  have e := Subgroup.cuspOrbitFiberEquivBoundaryOrbitFiber cover_le
    ((Gamma0 {n}).cuspOrbitOfSL2Z γ)
  have eqBoundary : ((Gamma0 {n}).cuspOrbitOfSL2Z γ : GR.BoundaryOrbit) = Quotient.mk'' x :=
    (Gamma0 {n}).cuspOrbitOfSL2Z_val γ
  rw [Nat.card_congr e, eqBoundary,
    ← Nat.card_congr (stabilizerOrbitRelQuotientEquivOrbitRelMapFiber cover_le x)]
  have htriv (g : stabilizer GR x) (q : GR ⧸ K) : g • q = q := by
    have hg : (g : GR) ∈ K := cusp_stabilizer_le γ g.property
    induction q using QuotientGroup.induction_on with
    | H a =>
      change (QuotientGroup.mk ((g : GR) * a) : GR ⧸ K) = QuotientGroup.mk a
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hg, one_mul]
  have hi : Function.Injective (Quotient.mk'' :
      GR ⧸ K → orbitRel.Quotient (stabilizer GR x) (GR ⧸ K)) := by
    intro a b hab
    obtain ⟨g, hg⟩ := Quotient.exact hab
    exact hg.symm.trans (htriv g b)
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hi, Quotient.mk''_surjective⟩)]
  exact projectiveRelIndex

theorem cusps : Nat.card HR.CuspOrbit = {2 * c0} := by
  classical
  let _ := Fintype.ofFinite GR.CuspOrbit
  let _ (C : GR.CuspOrbit) := Subgroup.finite_fiber_cuspOrbitMap cover_le C
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Subgroup.cuspOrbitMap cover_le)),
    Nat.card_sigma]
  simp_rw [cuspFiber_card]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    gamma0_cusps]

/-- **`X_Δ({n})` has genus {g}.** -/
theorem genus_H : Analytic.genus H = {g} := by
  have heq := H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [ellipticTwo, ellipticThree, H_withCenter, H_index] at heq
  change 12 * Analytic.genus H + 3 * 0 + 4 * 0 +
    6 * Nat.card HR.CuspOrbit = 12 + {2 * mu} at heq
  rw [cusps] at heq
  generalize Analytic.genus H = x at heq ⊢
  omega

/-! ### The base `X₀({n})` and the cover -/

/-- **`X₀({n})` has genus {g0}.** -/
theorem base_genus : Analytic.genus (gammaDelta {n} ⊤) = {g0} := by
  apply genus_of_checks {n} {g0} {mu} 0 0 {c0} gamma0_index
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · decide +kernel
  · decide

/-- The base `X₀({n})`. -/
abbrev Db : Subgroup (ZMod {n})ˣ := ⊤

theorem Da_le_Db : Da ≤ Db := le_top

/-- **The forgetful map `X_Δ({n}) → X₀({n})` has degree two and is an unramified covering.** -/
theorem cover : degree (forget Da_le_Db) = 2 ∧ IsCoveringMap (forget Da_le_Db) := by
  let := isFiniteRelIndex Da_le_Db
  have hr : (projectiveGroup (gammaDelta {n} Da)).relIndex (projectiveGroup (gammaDelta {n} Db)) =
      2 := by
    have hm := Subgroup.relIndex_mul_relIndex (projectiveGroup (gammaDelta {n} Da))
      (projectiveGroup (gammaDelta {n} Db)) psl2zToPSL2R.range (projectiveGroup_mono Da_le_Db)
      (gammaDelta {n} Db).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    rw [DiamondCovers.projective_index {n} Db (Da_le_Db neg_one_mem_Da),
      DiamondCovers.projective_index {n} Da neg_one_mem_Da, Da_index, Subgroup.index_top,
      one_mul] at hm
    exact Nat.eq_of_mul_eq_mul_right Subgroup.index_pos hm
  have hdeg : degree (forget Da_le_Db) = 2 := by
    rw [show ⇑(forget Da_le_Db) = Subgroup.compactifiedQuotientMap (projectiveGroup_mono Da_le_Db)
      from rfl, Subgroup.degree_compactifiedQuotientMap]
    exact hr
  refine ⟨hdeg, ?_⟩
  have hRH := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    (projectiveGroup_mono Da_le_Db) (gammaDelta {n} Db).isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus (gammaDelta {n} Da) : ℤ) - 2 =
    ((projectiveGroup (gammaDelta {n} Da)).relIndex (projectiveGroup (gammaDelta {n} Db)) : ℤ) *
      (2 * (Analytic.genus (gammaDelta {n} Db) : ℤ) - 2) + ramificationDegree (forget Da_le_Db) at hRH
  rw [hr, genus_H, base_genus] at hRH
  let := (gammaDelta {n} Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  exact (forget Da_le_Db).isCoveringMap_iff_ramificationDegree_eq_zero.mpr (by omega)

/-- The deck group of `X_Δ({n}) → X₀({n})`. -/
abbrev deckGroup := DiamondDeck.group Da_le_Db

/-- **The deck group has order two.** -/
theorem card_deckGroup : Nat.card deckGroup = 2 :=
  (DiamondDeck.card_group _ cover.2).trans cover.1

/-- Every deck transformation comes from a projective diamond, and is modular. -/
theorem deck_modular {{d : Aut (gammaDelta {n} Da)}} (hd : d ∈ deckGroup) : IsModular d :=
  DiamondDeck.modular _ cover.2 hd

end

end Paper60.X0Batch.Cover{n}

#print axioms Paper60.X0Batch.Cover{n}.genus_H
#print axioms Paper60.X0Batch.Cover{n}.base_genus
#print axioms Paper60.X0Batch.Cover{n}.cover
#print axioms Paper60.X0Batch.Cover{n}.card_deckGroup
#print axioms Paper60.X0Batch.Cover{n}.deck_modular
"""
    Path(f"Paper60/X0Batch/Cover{n}.lean").write_text(src, encoding="utf-8")
    print(row, n, len(S), mu, c0, g0, g)
