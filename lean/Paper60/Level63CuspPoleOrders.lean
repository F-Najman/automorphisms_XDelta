import Paper60.Level63CuspRatios
import Paper60.Level63Genus
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
import TauCeti.Analysis.Complex.UpperHalfPlane.QExpansion.Order
import TauCeti.Analysis.Meromorphic.Order

/-! Pole bounds for the level-63 cusp ratios in the actual normalized cusp parameters. -/

namespace Paper60.Level63

open TauCeti TauCeti.RiemannSurface UpperHalfPlane CongruenceSubgroup Filter
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold BigOperators

noncomputable section

private abbrev H := gammaDelta 63 delta63
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 63)
private theorem coverLe : Γ ≤ Γ₀ := Subgroup.map_mono (gammaDelta_le_gamma0 63 delta63)

-- The cover is unramified and both charts use the same normalized scaling.
private theorem normalizedWidth (s : SL(2, ℤ)) (D : Γ.CuspDatum)
    (hD : D.scaling = (sl2zToPSL2R s)⁻¹) : D.width = cuspWidthGamma0 63 s := by
  let E := cuspDatumGamma0 63 s
  have he : D.scaling = E.scaling := hD
  have hl := localMultiplicity_compactifiedQuotientMap_ofCusp_eq_widthIndex coverLe D E he
  have hu : localMultiplicity (Subgroup.compactifiedQuotientMap coverLe) (ofCusp D.cuspOrbit) = 1 :=
    level63Forgetful_unramified _
  rw [hu] at hl
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul coverLe D E he
  simpa only [← hl, Nat.cast_one, one_mul, E, cuspDatumGamma0_width] using hw

private theorem cuspPeriod (f : CuspForm etaLevel63 2) (s : SL(2, ℤ)) :
    Function.Periodic (((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ∘ UpperHalfPlane.ofComplex)
      (cuspWidthGamma0 63 s : ℝ) :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    let n := cuspWidthGamma0 63 s
    have hT := TauCeti.ModularForm.slash_T_zpow_apply 2 n ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) τ
    rw [zpow_natCast, Int.cast_natCast] at hT
    change ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ((n : ℝ) +ᵥ τ) = _
    rw [← hT, ← SlashAction.slash_mul,
      show s * ModularGroup.T ^ n = s * ModularGroup.T ^ n * s⁻¹ * s by group,
      SlashAction.slash_mul]
    have hg : s * ModularGroup.T ^ n * s⁻¹ ∈ H := by
      simpa only [coe_cuspGeneratorGamma0, zpow_natCast] using gammaDelta63_cuspGenerator_mem s
    rw [(ModularFormClass.isWeakForm (Γ := H) f).slash_eq _ hg]

private def slashed (f : CuspForm etaLevel63 2) (s : SL(2, ℤ)) : ℍ → ℂ :=
  (f : ℍ → ℂ) ∣[(2 : ℤ)] s

private theorem analytic_slashed (f : CuspForm etaLevel63 2) (s : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (cuspWidthGamma0 63 s : ℝ) (slashed f s)) 0 := by
  exact analyticAt_cuspFunction_zero (by exact_mod_cast cuspWidthGamma0_pos 63 s)
    (cuspPeriod f s) ((ModularFormClass.isWeakForm (Γ := H) f).slash s).mdifferentiable
    (ModularFormClass.bdd_at_infty_slash f s)

private theorem slashed_cuspFunction_zero (f : CuspForm etaLevel63 2) (s : SL(2, ℤ)) :
    cuspFunction (cuspWidthGamma0 63 s : ℝ) (slashed f s) 0 = 0 := by
  rw [cuspFunction_apply_zero (by exact_mod_cast cuspWidthGamma0_pos 63 s)
    (analytic_slashed f s) (cuspPeriod f s)]
  exact (CuspFormClass.zero_at_infty_slash f s).valueAtInfty_eq_zero

/-- At the cusp represented by a normalized integral scaling, the ratio has order
at least one minus the denominator's Fourier order. -/
private theorem etaCuspRatio_order_at_cusp (f : CuspForm etaLevel63 2) (s : SL(2, ℤ))
    (D : Γ.CuspDatum) (hD : D.scaling = (sl2zToPSL2R s)⁻¹) (n : ℕ)
    (hn : (qExpansion (cuspWidthGamma0 63 s : ℝ) (slashed (etaCuspForm 0) s)).order = n) :
    ((1 - (n : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp D.cuspOrbit) (etaCuspRatio f) := by
  rw [MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D (etaCuspRatio_finitePart_ofQuotient f)]
  rw [Subgroup.CuspDatum.cuspExtension_def, hD, inv_inv, normalizedWidth s D hD]
  let w : ℝ := cuspWidthGamma0 63 s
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

/-- The order of the first eta quotient in the normalized cusp parameter (q). -/
def etaDenominatorOrder (c : ℤ) : ℕ :=
  if (63 : ℕ).gcd c.natAbs ∈ ({3, 7, 63} : Finset ℕ) then 3 else 1

private theorem etaDenominatorOrder_eq (s : SL(2, ℤ)) :
    (cuspWidthGamma0 63 s : ℚ) * TauCeti.ModularForm.etaQuotientOrder 63 (etaExponent 0) (s 1 0) =
      etaDenominatorOrder (s 1 0) := by
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 63,
      ((63 / (63 : ℕ).gcd (a.val ^ 2) : ℕ) : ℚ) *
        TauCeti.ModularForm.etaQuotientOrder 63 (etaExponent 0) ((63 : ℕ).gcd a.val) =
      if (63 : ℕ).gcd a.val ∈ ({3, 7, 63} : Finset ℕ) then 3 else 1 := by decide +kernel
  have hg : (63 : ℕ).gcd c = (63 : ℕ).gcd (c % 63) := by
    exact (Nat.gcd_rec 63 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (63 : ℕ).gcd (c ^ 2) = (63 : ℕ).gcd ((c % 63) ^ 2) := by
    rw [Nat.gcd_rec 63 (c ^ 2), Nat.gcd_rec 63 ((c % 63) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← TauCeti.ModularForm.etaQuotientOrder_gcd]
  change ((63 / (63 : ℕ).gcd (c ^ 2) : ℕ) : ℚ) *
    TauCeti.ModularForm.etaQuotientOrder 63 (etaExponent 0) ((63 : ℕ).gcd c) =
      ((if (63 : ℕ).gcd c ∈ ({3,7,63} : Finset ℕ) then 3 else 1 : ℕ) : ℚ)
  rw [hg₂, hg]
  push_cast
  exact check ⟨c % 63, Nat.mod_lt _ (by decide)⟩

/-- At every cusp represented by (s∞), the pole order is at most the order of the
denominator minus one. The order of the denominator is one or three. -/
theorem etaCuspRatio_order_cuspOrbitOfSL2Z (f : CuspForm etaLevel63 2) (s : SL(2, ℤ)) :
    ((1 - (etaDenominatorOrder (s 1 0) : ℤ) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z s)) (etaCuspRatio f) := by
  have hweight : (∑ δ ∈ (63 : ℕ).divisors, etaExponent 0 δ) = 2 * (2 : ℤ) := by
    decide +kernel
  have hq := TauCeti.ModularForm.etaQuotient_slash_qExpansion_order 63 (etaExponent 0)
    hweight s (etaDenominatorOrder_eq s)
  obtain ⟨D, hc, hD⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty s).exists_cuspDatum
    (σ := (sl2zToPSL2R s)⁻¹) (inv_smul_smul _ _)
  have he : D.cuspOrbit = H.cuspOrbitOfSL2Z s := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hc]
  rw [← he]
  exact etaCuspRatio_order_at_cusp f s D hD _ (by simpa only [slashed, coe_etaCuspForm] using hq)

/-- At infinity the order of the meromorphic ratio differs from the numerator's
Fourier order by exactly three. -/
theorem etaCuspRatio_order_infty (f : CuspForm etaLevel63 2) (n : ℕ)
    (hn : (qExpansion 1 f).order = n) :
    MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z 1)) (etaCuspRatio f) =
      ((n - 3 : ℤ) : WithTop ℤ) := by
  obtain ⟨D, hc, hD⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty 1).exists_cuspDatum
    (σ := (sl2zToPSL2R 1)⁻¹) (inv_smul_smul _ _)
  have he : D.cuspOrbit = H.cuspOrbitOfSL2Z 1 := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hc]
  rw [← he, MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D (etaCuspRatio_finitePart_ofQuotient f),
    Subgroup.CuspDatum.cuspExtension_def, hD, normalizedWidth 1 D hD, cuspWidthGamma0_one]
  simp only [map_one, inv_one, one_smul, Nat.cast_one]
  let F := cuspFunction 1 (f : ℍ → ℂ)
  let G := cuspFunction 1 (etaCuspForm 0 : ℍ → ℂ)
  have hgerm : cuspFunction 1 ((f : ℍ → ℂ) / (etaCuspForm 0 : ℍ → ℂ)) =ᶠ[nhdsWithin 0 {0}ᶜ] F / G :=
    TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· / ·) _ _
  change _root_.meromorphicOrderAt (cuspFunction 1 ((f : ℍ → ℂ) / (etaCuspForm 0 : ℍ → ℂ))) 0 = _
  rw [_root_.meromorphicOrderAt_congr hgerm]
  have hF : AnalyticAt ℂ F 0 := by simpa [F, slashed, cuspWidthGamma0_one] using analytic_slashed f 1
  have hG : AnalyticAt ℂ G 0 := by simpa [G, slashed, cuspWidthGamma0_one] using analytic_slashed (etaCuspForm 0) 1
  have hFn : _root_.meromorphicOrderAt F 0 = n := by
    rw [hF.meromorphicOrderAt_eq, ← qExpansion_order_eq_analyticOrderAt_cuspFunction hF, hn]
    rfl
  have hGn : _root_.meromorphicOrderAt G 0 = (3 : ℕ) := by
    rw [hG.meromorphicOrderAt_eq, ← qExpansion_order_eq_analyticOrderAt_cuspFunction hG,
      etaCuspForm_qExpansion_order]
    rfl
  rw [meromorphicOrderAt_div hF.meromorphicAt hG.meromorphicAt, hFn, hGn]
  rfl

end
end Paper60.Level63
