import MarkedFieldBar

/-!
# Finite fibres of the `j`-map: definitions, coefficients and separation

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue items F1, F2 and F4 of
`queue/HANDOFF.md`.

* F1. `jBar`, the original `j ∈ F_H = xHFunctionFieldBar M H`; `IsOver a v`, a place `v` of
  `F_H` over `ℚbar` with `ord_v (j - a) > 0`; `fibreCurve a = ofJ a` over `ℚbar`; `Marking a`,
  FLT's classes `±H·P` of points of exact order `M` of `E_a(ℚbar)`; `markingPoly s`, the orbit
  polynomial `∏_{u ∈ H} (T - W(u P))` of a marking; `Specializes c v s`, the common coefficient
  specialization predicate.
* F4. `orbitCoeff hM2 n ∈ F_H`, the coefficients of the Fourier orbit polynomial
  `∏_{u ∈ H} (T - w_u)` (Weber expansions at `κ (levelCyclotomicRoot M)`), as one family with
  its q-expansions, and `orbitCoeff_spec`: they and `j` are twisted invariants, generate `F^tw`,
  and generate `F_H` over `ℚbar`.
* F2. `markingPoly_injective`: for `a ≠ 0, 1728` the orbit polynomial determines the marking
  (any `H`, any `M ≥ 2`, including points of order 2 and repeated roots).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine Paper60.OggPort
open scoped MatrixGroups

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq)

local notation "ℚbar" => AlgebraicClosure ℚ

section Defs

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem jqModC_mem_xHFunctionFieldBar : jqModC ℚbar ∈ xHFunctionFieldBar M H := by
  rw [xHFunctionFieldBar_eq]
  exact IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)

/-- The original modular invariant `j ∈ F_H` (q-expansion `jqModC`). -/
def jBar : xHFunctionFieldBar M H := ⟨jqModC ℚbar, jqModC_mem_xHFunctionFieldBar M H⟩

/-- `v` lies over the finite value `j = a`: `ord_v (j - a) > 0`. -/
def IsOver (a : ℚbar) (v : Place ℚbar (xHFunctionFieldBar M H)) : Prop :=
  0 < v.ord (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) a)

/-- The places of `F_H` over `j = a`. -/
abbrev PlaceOver (a : ℚbar) := {v : Place ℚbar (xHFunctionFieldBar M H) // IsOver M H a v}

open scoped Classical in
/-- The fibre curve `E_a = ofJ a` over `ℚbar`. -/
abbrev fibreCurve (a : ℚbar) : WeierstrassCurve ℚbar := WeierstrassCurve.ofJ a

open scoped Classical in
/-- The markings of `E_a`: FLT's classes `±H·P` of points of exact order `M` of `E_a(ℚbar)`. -/
abbrev Marking (a : ℚbar) := XH ((fibreCurve a).baseChange ℚbar).toAffine.Point M H

open scoped Classical in
/-- The orbit polynomial `∏_{u ∈ H} (T - W_{E_a}(u P))` of a marking. -/
def markingPoly {a : ℚbar} (s : Marking M H a) : Polynomial ℚbar :=
  orbitPoly (fibreCurve a) M H s.2.choose

open scoped Classical in
theorem markingPoly_mk {a : ℚbar} (P : ((fibreCurve a).baseChange ℚbar).toAffine.Point)
    (hP : addOrderOf P = M) :
    markingPoly M H (⟨orb H P, P, hP, rfl⟩ : Marking M H a) = orbitPoly (fibreCurve a) M H P := by
  have hs := (⟨orb H P, P, hP, rfl⟩ : Marking M H a).2.choose_spec
  exact orbitPoly_eq_of_orb_eq (fibreCurve a) M H hs.1 hP hs.2.symm

/-- **The common specialization predicate.** The coefficients `c n` are regular at `v` and
their values are the coefficients of the orbit polynomial of the marking `s`. -/
def Specializes {a : ℚbar} (c : ℕ → xHFunctionFieldBar M H)
    (v : Place ℚbar (xHFunctionFieldBar M H)) (s : Marking M H a) : Prop :=
  ∀ n, c n ∈ v.toValuationSubring ∧ v.evalAt (c n) = (markingPoly M H s).coeff n

end Defs

section Coefficients

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
/-- The `n`-th coefficient of `∏_{u ∈ H} (T - W_u)` as a Laurent series, with the Weber
expansions `W_u` at `κ (levelCyclotomicRoot M)`. -/
def orbitCoeffSeries (n : ℕ) : LaurentSeries ℚbar :=
  (∏ u : H, (Polynomial.X - Polynomial.C
    (weberSeries ℚbar M (κ (levelCyclotomicRoot M)) (u : (ZMod M)ˣ)))).coeff n

open scoped Classical in
theorem orbitCoeffSeries_eq (w : (ZMod M)ˣ → qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥))
    (hw : ∀ t, (w t : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) t)
    (n : ℕ) :
    orbitCoeffSeries M H κ n =
      (((∏ u : H, (Polynomial.X - Polynomial.C (w (u : (ZMod M)ˣ)))).coeff n :
        qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) : LaurentSeries ℚbar) := by
  have hmap : (∏ u : H, (Polynomial.X - Polynomial.C (w (u : (ZMod M)ˣ)))).map
      (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)).val.toRingHom =
      ∏ u : H, (Polynomial.X - Polynomial.C
        (weberSeries ℚbar M (κ (levelCyclotomicRoot M)) (u : (ZMod M)ˣ))) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    exact hw u
  rw [orbitCoeffSeries, ← hmap, Polynomial.coeff_map]
  rfl

theorem orbitCoeffSeries_mem (hM2 : 2 ≤ M) (n : ℕ) :
    orbitCoeffSeries M H κ n ∈ xHFunctionFieldBar M H := by
  obtain ⟨w, c, hw, hc, -⟩ := exists_twisted_orbit_coeff M H κ hM2
  rw [orbitCoeffSeries_eq M H κ w hw n, ← hc n]
  exact (c n).2

/-- **F4.** The coefficients `c_n ∈ F_H` of the Fourier orbit polynomial. -/
def orbitCoeff (hM2 : 2 ≤ M) (n : ℕ) : xHFunctionFieldBar M H :=
  ⟨orbitCoeffSeries M H κ n, orbitCoeffSeries_mem M H κ hM2 n⟩

/-- **F4.** `j` and the `c_n` are twisted invariants, they generate `F^tw` as a field, and they
generate `F_H` over `ℚbar` (from `twisted_generation`). -/
theorem orbitCoeff_spec (hM2 : 2 ≤ M) :
    jBar M H ∈ twistedInvariants M H κ ∧
    (∀ n, orbitCoeff M H κ hM2 n ∈ twistedInvariants M H κ) ∧
    twistedInvariants M H κ =
      Subfield.closure (insert (jBar M H) (Set.range (orbitCoeff M H κ hM2))) ∧
    IntermediateField.adjoin ℚbar (insert (jBar M H) (Set.range (orbitCoeff M H κ hM2))) = ⊤ := by
  obtain ⟨w, c, hw, hc, hgen⟩ := twisted_generation M H κ hM2
  have hcc : c = orbitCoeff M H κ hM2 := by
    funext n
    apply Subtype.ext
    show (c n : LaurentSeries ℚbar) = orbitCoeffSeries M H κ n
    rw [hc n, orbitCoeffSeries_eq M H κ w hw n]
  obtain ⟨htw, htop⟩ := hgen (jBar M H) rfl
  subst hcc
  refine ⟨?_, fun n => ?_, htw, htop⟩
  · rw [htw]
    exact Subfield.subset_closure (Set.mem_insert _ _)
  · rw [htw]
    exact Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨n, rfl⟩)

end Coefficients

section Separation

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

open scoped Classical in
theorem fibreCurve_eq {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728) :
    fibreCurve a = WeierstrassCurve.ofJNe0Or1728 a :=
  WeierstrassCurve.ofJ_ne_0_ne_1728 a ha0 ha1

theorem ofJNe0Or1728_c₆ {R : Type*} [CommRing R] (j : R) :
    (WeierstrassCurve.ofJNe0Or1728 j).c₆ = -(j * (j - 1728) ^ 5) := by
  simp only [WeierstrassCurve.ofJNe0Or1728, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

open scoped Classical in
theorem fibreCurve_c₄_c₆_ne_zero {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728) :
    ((fibreCurve a).baseChange ℚbar).c₄ ≠ 0 ∧ ((fibreCurve a).baseChange ℚbar).c₆ ≠ 0 := by
  have h1 : a - 1728 ≠ 0 := sub_ne_zero.2 ha1
  have hc4 : ((fibreCurve a).baseChange ℚbar).c₄ = a * (a - 1728) ^ 3 := by
    change ((fibreCurve a).map (algebraMap ℚbar ℚbar)).c₄ = _
    rw [WeierstrassCurve.map_c₄, fibreCurve_eq ha0 ha1, WeierstrassCurve.ofJNe0Or1728_c₄]
    rfl
  have hc6 : ((fibreCurve a).baseChange ℚbar).c₆ = -(a * (a - 1728) ^ 5) := by
    change ((fibreCurve a).map (algebraMap ℚbar ℚbar)).c₆ = _
    rw [WeierstrassCurve.map_c₆, fibreCurve_eq ha0 ha1, ofJNe0Or1728_c₆]
    rfl
  rw [hc4, hc6]
  exact ⟨mul_ne_zero ha0 (pow_ne_zero _ h1), neg_ne_zero.2 (mul_ne_zero ha0 (pow_ne_zero _ h1))⟩

open scoped Classical in
/-- **F2. Separation of ordinary markings.** For `a ≠ 0, 1728` the orbit polynomial determines
the marking. -/
theorem markingPoly_injective (hM2 : 2 ≤ M) {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728) :
    Function.Injective (markingPoly M H (a := a)) := by
  intro s s' h
  obtain ⟨hc₄, hc₆⟩ := fibreCurve_c₄_c₆_ne_zero ha0 ha1
  have hs := s.2.choose_spec
  have hs' := s'.2.choose_spec
  have hmem := mem_orb_of_orbitPoly_eq (fibreCurve a) M H hM2 hc₄ hc₆ hs.1 hs'.1 h
  apply Subtype.ext
  rw [hs.2, hs'.2]
  exact (orb_eq_of_mem H (nsmul_of_addOrderOf_eq hs.1) hmem).symm

/-- **The finite-fibre target** at `a`: a bijection between the places of `F_H` over `j = a` and
the markings of `E_a`, under which the coefficients `c_n` specialize to the coefficients of the
marking's orbit polynomial. For `a ≠ 0, 1728`, `markingPoly_injective` makes the marking of a
place unique, so the bijection is determined by the coefficients. -/
def FiniteFibreTarget (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) (hM2 : 2 ≤ M) (a : ℚbar) : Prop :=
  ∃ π : PlaceOver M H a ≃ Marking M H a,
    ∀ v : PlaceOver M H a, Specializes M H (orbitCoeff M H κ hM2) v.1 (π v)

end Separation

end Paper60.Descent

#print axioms Paper60.Descent.orbitCoeff_spec
#print axioms Paper60.Descent.markingPoly_injective
