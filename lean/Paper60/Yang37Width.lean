import Paper60.Yang37FibreLabels
import Paper60.X13ModelWork.CuspDivisor.Result

/-! # Growth and orders at the cusps of the signed level-37 curve

Each marking over infinity lies in Γ₀(37), so conjugating the unit translation
by the marking gives a generator of the stabilizer in the projective group.
Thus the corresponding local parameter is `exp (2πiτ)`. At arbitrary cusps
boundedness suffices for nonnegative order, independently of the width.
-/

namespace Paper60.Yang37

open Asymptotics TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open X13ModelWork.CompactDescent X13ModelWork.CuspDivisor
open _root_.UpperHalfPlane hiding I
open scoped MatrixGroups

set_option autoImplicit false

local notation "Γ" => gammaDelta 37 (NormalizerLean.pmOne 37)

/-- Every chosen numerator above infinity gives width one with its given scaling. -/
theorem width_one (i : I) (D : ((Γ).map sl2zToPSL2R).CuspDatum)
    (hs : D.scaling = (sl2zToPSL2R (cuspMatrix .infinity i))⁻¹) : D.width = 1 := by
  have hγ : cuspMatrix .infinity i ∈ CongruenceSubgroup.Gamma0 37 := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    change ((37 : ℤ) : ZMod 37) = 0
    decide
  have hT : ModularGroup.T ∈ Γ :=
    gamma1_le_gammaDelta _ _ (by simp)
  exact width_eq_one_of_scaling_eq (Level37.conj_mem_gammaDelta hγ hT) D hs

variable {f : MeromorphicFunction (Analytic.Curve Γ)} {u : ℍ → ℂ}
    (hf : ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = (u τ : OnePoint ℂ))
    (hi : ∀ γ ∈ Γ, ∀ τ : ℍ, u (γ • τ) = u τ)

include hf hi

private theorem order_of_scaled_growth (γ : SL(2, ℤ)) (r : ℤ)
    (hb : ∀ D : ((Γ).map sl2zToPSL2R).CuspDatum, D.scaling = (sl2zToPSL2R γ)⁻¹ →
      (fun τ : ℍ ↦ u (γ • τ)) =O[atImInfty]
        fun τ ↦ Real.exp (-(2 * Real.pi * (r : ℝ)) * τ.im / D.width)) :
    (r : WithTop ℤ) ≤ MeromorphicFunction.order (ofCusp ((Γ).cuspOrbitOfSL2Z γ)) f := by
  obtain ⟨D, hc, hs⟩ := ((Γ).isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
    (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul _ _)
  have he : D.cuspOrbit = (Γ).cuspOrbitOfSL2Z γ := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hc]
  have hF (τ : ℍ) : f.finitePart (ofQuotient (Quotient.mk _ τ)) = u τ :=
    MeromorphicFunction.finitePart_of_eq_coe (hf τ)
  have hm := (meromorphicAt_ofCusp_iff D hF).mp (f.meromorphicAt_finitePart (ofCusp D.cuspOrbit))
  have hstab (g : MulAction.stabilizer ((Γ).map sl2zToPSL2R) D.cusp) (τ : ℍ) :
      u (g • τ) = u τ := apply_smul_of_mem_map _ hi (g : (Γ).map sl2zToPSL2R).2 τ
  rw [← he, MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D hF]
  have h := (TauCeti.Subgroup.CuspDatum.isBigO_exp_iff_neg_le_meromorphicOrderAt_cuspExtension
    D (-r) u hstab hm).mp (by
      rw [hs, inv_inv]
      simpa only [UpperHalfPlane.sl2zToPSL2R_smul, Int.cast_neg, mul_neg] using hb D hs)
  simpa only [neg_neg] using h

/-- The exponential rate at a marked cusp above infinity bounds its Laurent order. -/
theorem order_of_growth (i : I) (r : ℤ)
    (hb : (fun τ : ℍ ↦ u (cuspMatrix .infinity i • τ)) =O[atImInfty]
      fun τ ↦ Real.exp (-(2 * Real.pi * (r : ℝ)) * τ.im)) :
    (r : WithTop ℤ) ≤ MeromorphicFunction.order (upstairs .infinity i) f := by
  apply order_of_scaled_growth hf hi (cuspMatrix .infinity i) r
  intro D hs
  simpa only [width_one i D hs, div_one] using hb

/-- Boundedness at any cusp rules out a pole there. -/
theorem order_of_bounded (γ : SL(2, ℤ))
    (hb : (fun τ : ℍ ↦ u (γ • τ)) =O[atImInfty] fun _ ↦ (1 : ℝ)) :
    0 ≤ MeromorphicFunction.order (ofCusp ((Γ).cuspOrbitOfSL2Z γ)) f := by
  simpa using order_of_scaled_growth hf hi γ 0 (fun _ _ ↦ by simpa using hb)

end Paper60.Yang37
