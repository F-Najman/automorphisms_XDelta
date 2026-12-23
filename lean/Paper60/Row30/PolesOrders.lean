import Paper60.Row30.PolesRatios
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
import TauCeti.Analysis.Complex.UpperHalfPlane.QExpansion.Order
import TauCeti.Analysis.Meromorphic.Order

/-! # Local pole orders in the normalized cusp charts at level 30

The map to the full diamond quotient has degree two and is unramified.
This identifies the local parameter with the one for Γ₀(30) and allows us to
read the order of the denominator from the eta calculation.
-/

namespace Paper60.Row30

open SectionEight.ThirtyCovers
open SectionEight.Thirty (Y)
open TauCeti TauCeti.RiemannSurface UpperHalfPlane CongruenceSubgroup Filter
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold BigOperators

noncomputable section

private abbrev H := gammaDelta 30 D
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 30)
theorem coverLe : Γ ≤ Γ₀ := Subgroup.map_mono (gammaDelta_le_gamma0 30 D)

private theorem full_level : Gamma0 30 = gammaDelta 30 ⊤ := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

private instance : Γ.IsFiniteRelIndex Γ₀ := by
  unfold Γ₀
  rw [full_level]
  exact ClaudeWork.DescentModular.isFiniteRelIndex (le_top : D ≤ ⊤)

private def lowerMap : FiniteHolomorphicMap Y (Analytic.Curve (Gamma0 30)) :=
  Fuchsian.compactifiedQuotientFiniteHolomorphicMap coverLe

private theorem lowerMap_properties :
    degree lowerMap = 2 ∧ IsCoveringMap lowerMap := by
  suffices h : ∀ G : Subgroup SL(2, ℤ), ∀ [G.FiniteIndex] [Γ.IsFiniteRelIndex (Analytic.projectiveGroup G)],
      G = gammaDelta 30 ⊤ → ∀ h : Γ ≤ Analytic.projectiveGroup G,
      degree (Subgroup.compactifiedQuotientMap h) = 2 ∧
        IsCoveringMap (Subgroup.compactifiedQuotientMap h) from h _ full_level coverLe
  intro G _ _ hG h
  subst G
  exact cover_lower

private theorem lowerMap_unramified (x : Y) : localMultiplicity lowerMap x = 1 := by
  let _ := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  exact (ramificationDegree_eq_zero_iff lowerMap).mp
    (lowerMap.isCoveringMap_iff_ramificationDegree_eq_zero.mp lowerMap_properties.2) x

theorem lowerMap_card_fiber (y : Analytic.Curve (Gamma0 30)) :
    Nat.card {x // Subgroup.compactifiedQuotientMap coverLe x = y} = 2 := by
  let _ := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have h := (lowerMap.card_fiber_eq_degree_iff y).mpr
    ((lowerMap.notMem_branchValues_iff y).mpr (fun x _ => lowerMap_unramified x))
  rw [lowerMap_properties.1] at h
  change Nat.card ↥(lowerMap ⁻¹' ({y} : Set (Analytic.Curve (Gamma0 30)))) = 2
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (lowerMap.finite_fiber y)]
  exact h

theorem gammaDelta30_cuspGenerator_mem (γ : SL(2, ℤ)) :
    (cuspGeneratorGamma0 30 γ : SL(2, ℤ)) ∈ gammaDelta 30 D := by
  let g := cuspGeneratorGamma0 30 γ
  let u := gamma0UnitMap 30 g
  apply mem_gammaDelta_iff.mpr
  refine ⟨g.property, u, ?_, rfl⟩
  let w : ℤ := cuspWidthGamma0 30 γ
  let c : ℤ := γ 1 0
  have hd : (30 : ℤ) ∣ w * c ^ 2 := natCast_dvd_cuspWidthGamma0_mul_sq 30 γ
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 30).mpr hd
  push_cast at he
  have check : ∀ a b : ZMod 30, a * b ^ 2 = 0 → a * b = 0 := by decide
  have hwc := check _ _ he
  have hu1 : u = 1 := by
    apply Units.ext
    change Gamma0Map 30 g = 1
    rw [Gamma0Map_cuspGeneratorGamma0]
    change ((1 + w * γ 0 0 * c : ℤ) : ZMod 30) = 1
    push_cast
    rw [mul_right_comm, hwc, zero_mul, add_zero]
  rw [hu1]
  exact one_mem _

private theorem normalizedWidth (s : SL(2, ℤ)) (D : Γ.CuspDatum)
    (hD : D.scaling = (sl2zToPSL2R s)⁻¹) : D.width = cuspWidthGamma0 30 s := by
  let E := cuspDatumGamma0 30 s
  have he : D.scaling = E.scaling := hD
  have hl := localMultiplicity_compactifiedQuotientMap_ofCusp_eq_widthIndex coverLe D E he
  have hu : localMultiplicity (Subgroup.compactifiedQuotientMap coverLe) (ofCusp D.cuspOrbit) = 1 :=
    lowerMap_unramified _
  rw [hu] at hl
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul coverLe D E he
  simpa only [← hl, Nat.cast_one, one_mul, E, cuspDatumGamma0_width] using hw

theorem cuspPeriod (f : CuspForm G30 2) (s : SL(2, ℤ)) :
    Function.Periodic (((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ∘ UpperHalfPlane.ofComplex)
      (cuspWidthGamma0 30 s : ℝ) :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    let n := cuspWidthGamma0 30 s
    have hT := TauCeti.ModularForm.slash_T_zpow_apply 2 n ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) τ
    rw [zpow_natCast, Int.cast_natCast] at hT
    change ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ((n : ℝ) +ᵥ τ) = _
    rw [← hT, ← SlashAction.slash_mul,
      show s * ModularGroup.T ^ n = s * ModularGroup.T ^ n * s⁻¹ * s by group,
      SlashAction.slash_mul]
    have hg : s * ModularGroup.T ^ n * s⁻¹ ∈ H := by
      simpa only [coe_cuspGeneratorGamma0, zpow_natCast] using gammaDelta30_cuspGenerator_mem s
    rw [(ModularFormClass.isWeakForm (Γ := H) f).slash_eq _ hg]

private def slashed (f : CuspForm G30 2) (s : SL(2, ℤ)) : ℍ → ℂ :=
  (f : ℍ → ℂ) ∣[(2 : ℤ)] s

private theorem analytic_slashed (f : CuspForm G30 2) (s : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (cuspWidthGamma0 30 s : ℝ) (slashed f s)) 0 := by
  exact analyticAt_cuspFunction_zero (by exact_mod_cast cuspWidthGamma0_pos 30 s)
    (cuspPeriod f s) ((ModularFormClass.isWeakForm (Γ := H) f).slash s).mdifferentiable
    (ModularFormClass.bdd_at_infty_slash f s)

private theorem slashed_cuspFunction_zero (f : CuspForm G30 2) (s : SL(2, ℤ)) :
    cuspFunction (cuspWidthGamma0 30 s : ℝ) (slashed f s) 0 = 0 := by
  rw [cuspFunction_apply_zero (by exact_mod_cast cuspWidthGamma0_pos 30 s)
    (analytic_slashed f s) (cuspPeriod f s)]
  exact (CuspFormClass.zero_at_infty_slash f s).valueAtInfty_eq_zero

/-- At the cusp represented by a normalized integral scaling, the ratio has order
at least one minus the denominator's Fourier order. -/
private theorem ratio_order_at_cusp (f : CuspForm G30 2) (s : SL(2, ℤ))
    (D : Γ.CuspDatum) (hD : D.scaling = (sl2zToPSL2R s)⁻¹) (n : ℕ)
    (hn : (qExpansion (cuspWidthGamma0 30 s : ℝ) (slashed (etaCuspForm 0) s)).order = n) :
    ((1 - (n : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp D.cuspOrbit) (ratio f) := by
  rw [MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D (ratio_finitePart_ofQuotient f)]
  rw [Subgroup.CuspDatum.cuspExtension_def, hD, inv_inv, normalizedWidth s D hD]
  let w : ℝ := cuspWidthGamma0 30 s
  let F := cuspFunction w (slashed f s)
  let G := cuspFunction w (slashed (etaCuspForm 0) s)
  have he : (fun τ : ℍ ↦ f (sl2zToPSL2R s • τ) / etaCuspForm 0 (sl2zToPSL2R s • τ)) =
      slashed f s / slashed (etaCuspForm 0) s := by
    simp_rw [UpperHalfPlane.sl2zToPSL2R_smul]
    simpa [slashed, TauCeti.ModularForm.SL_slash_zero] using
      (_root_.ModularForm.div_slash_SL2 2 2 s (f : ℍ → ℂ) (etaCuspForm 0 : ℍ → ℂ))
  rw [he]
  have hgerm : cuspFunction w (slashed f s / slashed (etaCuspForm 0) s) =ᶠ[nhdsWithin 0 {0}ᶜ] F / G :=
    TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· / ·) (slashed f s) (slashed (etaCuspForm 0) s)
  rw [_root_.meromorphicOrderAt_congr hgerm]
  change _ ≤ _root_.meromorphicOrderAt (F / G) 0
  have hF : AnalyticAt ℂ F 0 := analytic_slashed f s
  have hG : AnalyticAt ℂ G 0 := analytic_slashed (etaCuspForm 0) s
  have hGn : _root_.meromorphicOrderAt G 0 = n := by
    rw [hG.meromorphicOrderAt_eq, ← qExpansion_order_eq_analyticOrderAt_cuspFunction hG, hn]
    rfl
  have hFp : 0 < _root_.meromorphicOrderAt F 0 :=
    (hF.meromorphicOrderAt_pos_iff_eq_zero).mpr (slashed_cuspFunction_zero f s)
  rw [meromorphicOrderAt_div hF.meromorphicAt hG.meromorphicAt, hGn]
  by_cases htop : _root_.meromorphicOrderAt F 0 = ⊤
  · simp [htop]
  lift _root_.meromorphicOrderAt F 0 to ℤ using htop with m hm
  change (↑((1 : ℤ) - (n : ℤ)) : WithTop ℤ) ≤ ↑(m - (n : ℤ))
  have hm' : (0 : ℤ) < m := by exact_mod_cast hFp
  exact_mod_cast (show (1 : ℤ) - n ≤ m - n by omega)

/-- Local order of the first eta quotient at an integral chart of denominator c. -/
def etaDenominatorOrder (c : ℤ) : ℕ :=
  if (30 : ℕ).gcd c.natAbs ∈ ({1, 15} : Finset ℕ) then 3 else 1

/-- At every cusp the pole order is at most the order of the denominator minus one. -/
theorem ratio_order_cuspOrbitOfSL2Z (f : CuspForm G30 2) (s : SL(2, ℤ)) :
    ((1 - (etaDenominatorOrder (s 1 0) : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z s)) (ratio f) := by
  obtain ⟨C, hc, hC⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty s).exists_cuspDatum
    (σ := (sl2zToPSL2R s)⁻¹) (inv_smul_smul _ _)
  have he : C.cuspOrbit = H.cuspOrbitOfSL2Z s := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hc]
  rw [← he]
  exact ratio_order_at_cusp f s C hC _ (etaCuspForm_order s)

end
end Paper60.Row30
