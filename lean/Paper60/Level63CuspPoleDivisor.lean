import Paper60.Level63CuspPoleOrders
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.Fiber
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count

/-! A common pole divisor of degree sixteen for the level-63 cusp-form ratios. -/

namespace Paper60.Level63

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry CongruenceSubgroup
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups BigOperators

noncomputable section

private abbrev H := gammaDelta 63 delta63
private abbrev X := Analytic.Curve H
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 63)
private theorem coverLe : Γ ≤ Γ₀ := Subgroup.map_mono (gammaDelta_le_gamma0 63 delta63)

private abbrev poleDenominators : Finset ℕ := {3,7,63}

private abbrev poleBaseCusps : Type :=
  {C : Γ₀.CuspOrbit // ((gamma0CuspOrbitEquiv 63 C).1 : ℕ) ∈ poleDenominators}

/-- The upstairs cusps where the eta-form ratios can have poles. -/
abbrev etaPoleCusps : Type :=
  {C : Γ.CuspOrbit // ((gamma0CuspOrbitEquiv 63 (Subgroup.cuspOrbitMap coverLe C)).1 : ℕ) ∈ poleDenominators}

private theorem poleBaseCusps_card : Nat.card poleBaseCusps = 4 := by
  let B := {g : (63 : ℕ).divisors // (g.val : ℕ) ∈ poleDenominators}
  let T (g : (63 : ℕ).divisors) := (ZMod (Nat.gcd g.val (63 / g.val)))ˣ
  let E : poleBaseCusps ≃ Σ g : B, T g.val :=
    (Equiv.subtypeEquiv (gamma0CuspOrbitEquiv 63) (fun _ => Iff.rfl)).trans
      (Equiv.subtypeSigmaEquiv T (fun g => g.val ∈ poleDenominators))
  have chk : (∑ g : B, Nat.totient (Nat.gcd g.val.val (63 / g.val.val))) = 4 := by decide +kernel
  rw [Nat.card_congr E, Nat.card_sigma, ← chk]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : NeZero (Nat.gcd g.val.val (63 / g.val.val)) :=
    ⟨Nat.gcd_ne_zero_left (Nat.ne_of_gt (Nat.pos_of_mem_divisors g.val.property))⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private theorem cuspFiber_card (C : Γ₀.CuspOrbit) :
    Nat.card {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C} = 2 := by
  rw [Nat.card_congr (Subgroup.cuspOrbitFiberEquivCompactifiedFiber coverLe C)]
  exact level63Forgetful_card_fiber (ofCusp C)

private instance : Finite poleBaseCusps := by
  unfold poleBaseCusps
  infer_instance

private instance : Finite etaPoleCusps := by
  unfold etaPoleCusps
  infer_instance

theorem etaPoleCusps_card : Nat.card etaPoleCusps = 8 := by
  let E : (Σ C : poleBaseCusps, {c : Γ.CuspOrbit // Subgroup.cuspOrbitMap coverLe c = C.val}) ≃
      etaPoleCusps := Equiv.sigmaSubtypeFiberEquivSubtype _ (fun _ => Iff.rfl)
  let : Fintype poleBaseCusps := Fintype.ofFinite _
  rw [Nat.card_congr E.symm, Nat.card_sigma]
  simp_rw [cuspFiber_card]
  have hC : Fintype.card poleBaseCusps = 4 := by rw [← Nat.card_eq_fintype_card, poleBaseCusps_card]
  simp [hC]

private instance : Fintype etaPoleCusps := Fintype.ofFinite _

/-- The finite set of points of the actual curve with possible poles. -/
def etaPolePoints : Finset X := by
  classical
  exact Finset.univ.image (fun C : etaPoleCusps => ofCusp C.val)

theorem etaPolePoints_card : etaPolePoints.card = 8 := by
  classical
  unfold etaPolePoints
  rw [Finset.card_image_of_injective _ (fun C D h => Subtype.ext (ofCusp.inj h)),
    Finset.card_univ, ← Nat.card_eq_fintype_card, etaPoleCusps_card]

/-- Every ratio is bounded by the effective divisor with double coefficients
at the eight possible pole cusps. -/
def etaPoleDivisor : WeilDivisor X :=
  (2 : ℤ) • ∑ x ∈ etaPolePoints, WeilDivisor.ofPoint x

theorem etaPoleDivisor_degree : WeilDivisor.degree etaPoleDivisor = 16 := by
  simp [etaPoleDivisor, map_sum, etaPolePoints_card]

private theorem cusp_map_rep (s : SL(2, ℤ)) :
    Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s) = (Gamma0 63).cuspOrbitOfSL2Z s := by
  apply Subtype.ext
  rfl

theorem etaPoleDivisor_effective : 0 ≤ etaPoleDivisor := by
  classical
  apply (WeilDivisor.nonneg_iff _).mpr
  intro x
  by_cases hx : x ∈ etaPolePoints
  · simp [etaPoleDivisor, hx]
  · simp [etaPoleDivisor, hx]

/-- A common degree-sixteen pole bound for all the ratios. -/
theorem etaCuspRatio_order_ge_neg_divisor (f : CuspForm etaLevel63 2) (x : X) :
    ((-etaPoleDivisor x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x (etaCuspRatio f) := by
  classical
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h τ =>
      have ho : 0 ≤ MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ)) (etaCuspRatio f) :=
        MeromorphicFunction.order_nonneg_iff.mpr (by simp)
      exact le_trans (by exact_mod_cast (neg_nonpos.mpr
        (WeilDivisor.coeff_nonneg etaPoleDivisor_effective _))) ho
  | ofCusp C =>
    obtain ⟨s, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    have ho := etaCuspRatio_order_cuspOrbitOfSL2Z f s
    by_cases h : (63 : ℕ).gcd (s 1 0).natAbs ∈ poleDenominators
    · have hbad : ((gamma0CuspOrbitEquiv 63
          (Subgroup.cuspOrbitMap coverLe (H.cuspOrbitOfSL2Z s))).1 : ℕ) ∈ poleDenominators := by
        simpa [cusp_map_rep, Int.gcd, Nat.gcd_comm] using h
      have hm : ofCusp (H.cuspOrbitOfSL2Z s) ∈ etaPolePoints := by
        exact Finset.mem_image.mpr ⟨⟨H.cuspOrbitOfSL2Z s, hbad⟩, Finset.mem_univ _, rfl⟩
      have hcoef : etaPoleDivisor (ofCusp (H.cuspOrbitOfSL2Z s)) = 2 := by
        change WeilDivisor.coeff etaPoleDivisor _ = _
        rw [etaPoleDivisor, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sum_ofPoint, ite_eq_left hm]
        decide
      simpa [hcoef, etaDenominatorOrder, h] using ho
    · have hp : (0 : WithTop ℤ) ≤ MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z s))
          (etaCuspRatio f) := by simpa [etaDenominatorOrder, h] using ho
      exact le_trans (by exact_mod_cast (neg_nonpos.mpr
        (WeilDivisor.coeff_nonneg etaPoleDivisor_effective _))) hp

/-- The descended ratios lie in the global sections of the degree-sixteen pole divisor. -/
def etaCuspDivisorSections : CuspForm etaLevel63 2 →ₗ[ℂ] divisorSections etaPoleDivisor ⊤ :=
  (LinearEquiv.ofInjective (divisorSections.toMeromorphic etaPoleDivisor)
      (divisorSections.toMeromorphic_injective etaPoleDivisor)).symm.toLinearMap.comp
    (etaCuspRatioLinear.codRestrict _ fun f =>
      (divisorSections.mem_range_toMeromorphic_iff (D := etaPoleDivisor) _).mpr (etaCuspRatio_order_ge_neg_divisor f))

@[simp]
theorem toMeromorphic_etaCuspDivisorSections (f : CuspForm etaLevel63 2) :
    divisorSections.toMeromorphic etaPoleDivisor (etaCuspDivisorSections f) = etaCuspRatio f := by
  change (Subtype.val ((LinearEquiv.ofInjective (divisorSections.toMeromorphic etaPoleDivisor)
      (divisorSections.toMeromorphic_injective etaPoleDivisor))
    (((LinearEquiv.ofInjective (divisorSections.toMeromorphic etaPoleDivisor)
      (divisorSections.toMeromorphic_injective etaPoleDivisor)).symm)
        ⟨etaCuspRatio f, _⟩))) = _
  rw [LinearEquiv.apply_symm_apply]

theorem etaCuspDivisorSections_injective : Function.Injective etaCuspDivisorSections := by
  intro f g he
  apply etaCuspRatioLinear_injective
  change etaCuspRatio f = etaCuspRatio g
  rw [← toMeromorphic_etaCuspDivisorSections f, ← toMeromorphic_etaCuspDivisorSections g, he]

end
end Paper60.Level63
