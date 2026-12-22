import FibreMain
import FibreRadHelpers
import FibreDiamond

/-!
# Forgetting from `H` to `H'` at the generic point

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item R2 of
`queue/HANDOFF.md`.

For `H ≤ H'` we have `F_{H'} ⊆ F_H` (`forgetBar`, from `Γ_H ≤ Γ_{H'}`).

* `exists_markedEmb`: FLT's evaluation maps `ψ₁ P : F_{Γ₁(M)} → Ω` send `j` to `X`, the Weber
  series `w_1` to the Weber value of `P`, and the `c^H_n` (through `inclBar`) to the coefficients
  of `∏_{u ∈ H} (T - h(u P))`.
* `generic_forget`: if `φ : F_H → Ω` is the marked embedding of `±H·P` (characterized by
  `φ(j) = X` and `φ(c^H_n) = coeff B^H_P`), then `φ ∘ forgetBar` is the marked embedding of
  `±H'·P`: it sends `j` to `X` and `c^{H'}_n` to the coefficients of `B^{H'}_P`.
* `orbitPoly_dvd_of_le`: `B^H_P ∣ B^{H'}_P`.
-/

set_option autoImplicit false
set_option maxHeartbeats 6400000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
  Paper60.OggPort

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq val_one_nsmul val_mul_nsmul)
open P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD
  (c₆_ne_zero_of_transcendental_j)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

variable (M : ℕ) [NeZero M] (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

theorem xHFunctionFieldBar_anti {H H' : Subgroup (ZMod M)ˣ} (h : H ≤ H') :
    xHFunctionFieldBar M H' ≤ xHFunctionFieldBar M H := by
  rw [xHFunctionFieldBar_eq, xHFunctionFieldBar_eq]
  exact qExpFunctionFieldC_mono ℚbar (ModularCurve.GammaH_mono h)

/-- The inclusion `F_{H'} ⊆ F_H` for `H ≤ H'`. -/
abbrev forgetBar {H H' : Subgroup (ZMod M)ˣ} (h : H ≤ H') :
    xHFunctionFieldBar M H' →ₐ[ℚbar] xHFunctionFieldBar M H :=
  IntermediateField.inclusion (xHFunctionFieldBar_anti M h)

theorem forgetBar_jBar {H H' : Subgroup (ZMod M)ˣ} (h : H ≤ H') :
    forgetBar M h (jBar M H') = jBar M H :=
  Subtype.ext (IntermediateField.coe_inclusion _ _)

theorem coe_inclBar (H : Subgroup (ZMod M)ˣ) (f : xHFunctionFieldBar M H) :
    ((inclBar M H f : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) : LaurentSeries ℚbar) =
      (f : LaurentSeries ℚbar) :=
  IntermediateField.coe_inclusion _ _

theorem inclBar_forgetBar {H H' : Subgroup (ZMod M)ˣ} (h : H ≤ H')
    (f : xHFunctionFieldBar M H') : inclBar M H (forgetBar M h f) = inclBar M H' f := by
  apply Subtype.ext
  rw [coe_inclBar, coe_inclBar]
  exact IntermediateField.coe_inclusion _ _

open scoped Classical in
include κ in
/-- FLT's evaluation maps at a generic point of order `M`. -/
theorem exists_markedEmb (hM2 : 2 ≤ M) (H : Subgroup (ZMod M)ˣ) :
    ∃ ψ₁ : (genericCurve.baseChange Ogen).toAffine.Point →
        (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ogen),
      (∀ P, addOrderOf P = M → ∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥),
        (y : LaurentSeries ℚbar) = jqModC ℚbar → ψ₁ P y = algebraMap BaseJ Ogen genericCurve.j) ∧
      (∀ P, addOrderOf P = M → ∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥),
        (y : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) 1 →
        ∃ (a b : Ogen) (h : (genericCurve.baseChange Ogen).toAffine.Nonsingular a b),
          P = .some a b h ∧
          (genericCurve.baseChange Ogen).c₄ * (12 * a + (genericCurve.baseChange Ogen).b₂) =
            (genericCurve.baseChange Ogen).c₆ * ψ₁ P y) ∧
      (∀ (P) (hP : addOrderOf P = M) n,
        ψ₁ P (inclBar M H (orbitCoeff M H κ hM2 n)) = (orbitPoly genericCurve M H P).coeff n) ∧
      (∀ (P) (hP : addOrderOf P = M) (e : (ZMod M)ˣ) n,
        ψ₁ P (inclBar M H (shiftCoeff M H κ hM2 e n)) =
          (orbitPoly genericCurve M H ((e : ZMod M).val • P)).coeff n) ∧
      (∀ φ φ' : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →ₐ[ℚbar] Ogen,
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥),
          (y : LaurentSeries ℚbar) = jqModC ℚbar → φ y = algebraMap BaseJ Ogen genericCurve.j) →
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥),
          (y : LaurentSeries ℚbar) = jqModC ℚbar → φ' y = algebraMap BaseJ Ogen genericCurve.j) →
        (∀ y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥),
          (y : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) 1 →
            φ y = φ' y) → φ = φ') := by
  obtain ⟨restr, ψ₁, Φ, hr, hweb, hsep, hres, ha, hj, hfield, hbar⟩ :=
    generic_marked_field_bar M H κ hM2
  haveI : CharZero Ogen := charZero_of_injective_algebraMap (algebraMap ℚbar Ogen).injective
  have hjX : algebraMap BaseJ Ogen genericCurve.j = algebraMap Kgen Ogen RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply BaseJ Kgen Ogen, generic_j]
  have hjtr : Transcendental ℚbar (genericCurve.baseChange Ogen).j := by
    change Transcendental ℚbar (genericCurve.map (algebraMap BaseJ Ogen)).j
    rw [WeierstrassCurve.map_j, hjX]
    exact (transcendental_algebraMap_iff (algebraMap Kgen Ogen).injective).2 RatFunc.transcendental_X
  have hc₆ : (genericCurve.baseChange Ogen).c₆ ≠ 0 := c₆_ne_zero_of_transcendental_j _ hjtr
  obtain ⟨w, -, hw, -, -⟩ := exists_twisted_orbit_coeff M H κ hM2
  have hcoeffΦ : ∀ (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M) n,
      (Φ ⟨orb H P, P, hP, rfl⟩).1 (orbitCoeff M H κ hM2 n) =
        (orbitPoly genericCurve M H P).coeff n := by
    intro P hP n
    have hmap : (∏ u : H, (Polynomial.X - Polynomial.C (w (u : (ZMod M)ˣ)))).map
        ((ψ₁ P : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+* Ogen)) =
        orbitPoly genericCurve M H P := by
      unfold orbitPoly
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      obtain ⟨a', b, h, hPa, hra⟩ := hweb P hP u (w u) (hw u)
      rw [hPa, weberValue_some, eq_div_iff hc₆, mul_comm]
      exact hra.symm
    rw [hres P hP (orbitCoeff M H κ hM2 n) _ (orbitCoeffSeries_eq M H κ w hw n), ← hmap,
      Polynomial.coeff_map]
    rfl
  refine ⟨ψ₁, ?_, ?_, ?_, ?_, hsep⟩
  · intro P hP y hy
    rw [← hres P hP (jBar M H) y hy.symm, hj _ (jBar M H) rfl, hjX]
  · intro P hP y hy
    obtain ⟨a, b, h, hPa, hab⟩ := hweb P hP 1 y hy
    refine ⟨a, b, h, ?_, hab⟩
    rw [← hPa, Units.val_one, val_one_nsmul (nsmul_of_addOrderOf_eq hP)]
  · intro P hP n
    rw [← hres P hP (orbitCoeff M H κ hM2 n) _ (coe_inclBar M H _).symm, hcoeffΦ P hP n]
  · intro P hP e n
    have hP0 := nsmul_of_addOrderOf_eq hP
    let poly : Polynomial (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) :=
      ∏ u : H, (Polynomial.X - Polynomial.C (w ((u : (ZMod M)ˣ) * e)))
    have hmap : poly.map ((ψ₁ P : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+* Ogen)) =
        orbitPoly genericCurve M H ((e : ZMod M).val • P) := by
      unfold orbitPoly
      simp only [poly]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      obtain ⟨a', b, h, hPa, hra⟩ := hweb P hP ((u : (ZMod M)ˣ) * e) (w _) (hw _)
      rw [Units.val_mul, val_mul_nsmul hP0] at hPa
      rw [hPa, weberValue_some, eq_div_iff hc₆, mul_comm]
      exact hra.symm
    have hel : inclBar M H (shiftCoeff M H κ hM2 e n) = poly.coeff n := by
      apply Subtype.ext
      rw [coe_inclBar]
      exact shiftCoeffSeries_eq M H κ w hw e n
    rw [hel, ← hmap, Polynomial.coeff_map]
    rfl

open scoped Classical in
include κ in
/-- **R2. The generic forgetful identity.** The marked embedding of `±H·P` restricts on
`F_{H'} ⊆ F_H` to the marked embedding of `±H'·P`. -/
theorem generic_forget (hM2 : 2 ≤ M) {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H')
    (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M)
    (φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ogen)
    (hφj : φ (jBar M H) = algebraMap Kgen Ogen RatFunc.X)
    (hφc : ∀ n, φ (orbitCoeff M H κ hM2 n) = (orbitPoly genericCurve M H P).coeff n) :
    (φ.comp (forgetBar M hHH')) (jBar M H') = algebraMap Kgen Ogen RatFunc.X ∧
      (∀ n, (φ.comp (forgetBar M hHH')) (orbitCoeff M H' κ hM2 n) =
        (orbitPoly genericCurve M H' P).coeff n) ∧
      ∀ (e : (ZMod M)ˣ) n, (φ.comp (forgetBar M hHH')) (shiftCoeff M H' κ hM2 e n) =
        (orbitPoly genericCurve M H' ((e : ZMod M).val • P)).coeff n := by
  have hjX : algebraMap BaseJ Ogen genericCurve.j = algebraMap Kgen Ogen RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply BaseJ Kgen Ogen, generic_j]
  haveI : CharZero Ogen := charZero_of_injective_algebraMap (algebraMap ℚbar Ogen).injective
  have hjtr : Transcendental ℚbar (genericCurve.baseChange Ogen).j := by
    change Transcendental ℚbar (genericCurve.map (algebraMap BaseJ Ogen)).j
    rw [WeierstrassCurve.map_j, hjX]
    exact (transcendental_algebraMap_iff (algebraMap Kgen Ogen).injective).2 RatFunc.transcendental_X
  have hc₆ : (genericCurve.baseChange Ogen).c₆ ≠ 0 := c₆_ne_zero_of_transcendental_j _ hjtr
  obtain ⟨ψ₁, hj₁, hw₁, hc₁, -, hsep⟩ := exists_markedEmb M κ hM2 H
  obtain ⟨ψ₁', hj₁', hw₁', hc₁', hs₁', -⟩ := exists_markedEmb M κ hM2 H'
  -- The two evaluation maps at `P` agree.
  have hψψ : ψ₁ P = ψ₁' P := by
    apply hsep _ _ (hj₁ P hP) (hj₁' P hP)
    intro y hy
    obtain ⟨a, b, h, hPa, hab⟩ := hw₁ P hP y hy
    obtain ⟨a', b', h', hPa', hab'⟩ := hw₁' P hP y hy
    have haa : a = a' := (Point.some.inj (hPa.symm.trans hPa')).1
    subst haa
    exact mul_left_cancel₀ hc₆ (hab.symm.trans hab')
  -- `φ` is the evaluation map on `F_H`.
  have hφ : φ = (ψ₁ P).comp (inclBar M H) := by
    apply algHom_eq_of_coeff M H κ hM2
    · rw [hφj, AlgHom.comp_apply, hj₁ P hP _ ((coe_inclBar M H _).trans rfl), hjX]
    · intro n
      rw [hφc, AlgHom.comp_apply, hc₁ P hP n]
  have hcomp : φ.comp (forgetBar M hHH') = (ψ₁' P).comp (inclBar M H') := by
    rw [hφ, ← hψψ]
    refine AlgHom.ext fun f => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, inclBar_forgetBar]
  rw [hcomp]
  refine ⟨?_, hc₁' P hP, hs₁' P hP⟩
  rw [AlgHom.comp_apply, hj₁' P hP _ ((coe_inclBar M H' _).trans rfl), hjX]

open scoped Classical in
/-- `B^H_P ∣ B^{H'}_P` for `H ≤ H'`. -/
theorem orbitPoly_dvd_of_le {k₀ Ω : Type*} [Field k₀] [Field Ω] [DecidableEq Ω] [Algebra k₀ Ω]
    (E₀ : WeierstrassCurve k₀) {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H')
    (P : (E₀.baseChange Ω).toAffine.Point) :
    orbitPoly E₀ M H P ∣ orbitPoly E₀ M H' P := by
  unfold orbitPoly
  set f : (ZMod M)ˣ → Polynomial Ω := fun u =>
    Polynomial.X - Polynomial.C (weberValue E₀ ((u : ZMod M).val • P)) with hf
  have h1 : ∏ u : H, f u = ∏ u ∈ (H : Set (ZMod M)ˣ).toFinset, f u :=
    (Finset.prod_subtype _ (fun x => by simp) f).symm
  have h2 : ∏ u : H', f u = ∏ u ∈ (H' : Set (ZMod M)ˣ).toFinset, f u :=
    (Finset.prod_subtype _ (fun x => by simp) f).symm
  rw [h1, h2]
  apply Finset.prod_dvd_prod_of_subset
  intro u hu
  simp only [Set.mem_toFinset, SetLike.mem_coe] at hu ⊢
  exact hHH' hu

end Paper60.Descent

#print axioms Paper60.Descent.exists_markedEmb
#print axioms Paper60.Descent.generic_forget
#print axioms Paper60.Descent.orbitPoly_dvd_of_le
