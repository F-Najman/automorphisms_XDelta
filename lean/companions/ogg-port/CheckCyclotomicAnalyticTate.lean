import CheckMarkedAnalyticFrobenius

/-! Transport of the cyclotomic diamond Galois action to the analytic Tate module. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve Paper60.GonalityBridge Paper60.OggHecke

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime]

local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "Fa" => xHFunctionFieldBar N Δ

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The normalized Frobenius operator is the analytic transport of the actual
cyclotomic diamond twist of coefficient Galois. -/
theorem markedAnalyticFrobeniusTate_eq_cyclotomicDiamondGalois
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : X)
    (γ : Gamma0 N) (s : ℚbar ≃ₐ[ℚ] ℚbar)
    (hγ : gamma0UnitMap N γ = levelCyclotomicCharacter N κ s) :
    markedAnalyticFrobeniusTate N Δ p ι x₀ γ s =
      (analyticArithmeticTateEquiv N Δ p ι x₀).conjRingEquiv
        (TateModule.rep p (JH N Δ) (SemilinearAut ℚbar Fa) (cyclotomicDiamondGalois N Δ κ s)) := by
  let e := analyticArithmeticTateEquiv N Δ p ι x₀
  let D := arithmeticDiamond N Δ (levelCyclotomicCharacter N κ s)
  let U := analyticDiamond N Δ γ
  let g := arithmeticGalois (xHFunctionField N Δ) s
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hU := analyticDiamond_descends N Δ ι γ _ hγ
  have hD (z : TateModule p (JH N Δ)) :
      analyticAutTate N Δ p U (e z) = e (TateModule.rep p (JH N Δ)
        (SemilinearAut ℚbar Fa) (SemilinearAut.ofAlgAut D) z) := by
    change analyticAutTate N Δ p U (analyticArithmeticTate N Δ p ι x₀ z) = _
    rw [analyticAutTate_on_arithmetic N Δ p ι x₀ U D⁻¹ hU, inv_inv]
    congr 1
  have hG : analyticTateGaloisRep N Δ p ι x₀ s (e x) =
      e (TateModule.rep p (JH N Δ) (SemilinearAut ℚbar Fa) g x) := by
    change e (JH.tateGaloisRep N Δ p s (e.symm (e x))) = _
    rw [e.symm_apply_apply]
    rfl
  change analyticAutTate N Δ p U (analyticTateGaloisRep N Δ p ι x₀ s (e x)) =
    e (TateModule.rep p (JH N Δ) (SemilinearAut ℚbar Fa)
      (SemilinearAut.ofAlgAut D * g) (e.symm (e x)))
  rw [hG, hD, e.symm_apply_apply, map_mul]
  rfl

#print axioms markedAnalyticFrobeniusTate_eq_cyclotomicDiamondGalois

end
end Paper60.OggPort
