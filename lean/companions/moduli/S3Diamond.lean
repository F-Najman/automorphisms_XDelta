import CheckGaloisHecke
import CheckConductorDescent
import CMGeometric

/-! The three relations on any strong realization. Translate the inverse
diamond of the Tate calculation into the positive diamond on points. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SectionThree

open Paper60.OggPort Paper60.OggHecke Paper60.CMComparison
open AlgebraicCurve ModularCurve Paper60.SectionSeven
open scoped TensorProduct Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "J" => JH N Δ
local notation "EndJ" => AddMonoid.End (JH N Δ)
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "Ev" => extendedAction Δ p K
local notation "act" => intermediateJacobianAutTate N Δ p K
local notation "D" => arithmeticDiamond N Δ

variable {ι C : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl p) (V i)]
  [∀ i, FiniteDimensional (PadicAlgCl p) (V i)]
variable (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)
  (B : NonCMJacobianRealization N Δ p (PadicAlgCl p) κ ι V C)
local notation "c" => cyclotomicDiamondConj N Δ κ

/-- D is the covariant diamond on field places. Its inverse is the
pullback of the positive diamond on points. -/
theorem square_on_strong (a : Ga) (d : (ZMod N)ˣ) (s : Gal)
    (hs : levelCyclotomicCharacter N κ s = d ^ 2)
    (x : W) (hx : x ∈ LinearMap.range B.embedding) :
    act (D d * a * (D d)⁻¹) x = act (c s a) x := by
  have stable (e : (ZMod N)ˣ) (y : W) (hy : y ∈ LinearMap.range B.embedding) :
      act (D e) y ∈ LinearMap.range B.embedding := by
    obtain ⟨z,rfl⟩ := hy
    rw [act_diamond,B.map_diamond]
    exact ⟨_,rfl⟩
  have hq (y : W) (hy : y ∈ LinearMap.range B.embedding) :
      act ((D d)⁻¹ * a * D d) y = act (arithmeticAutGaloisConj N Δ s a) y := by
    have hz : act ((D d)⁻¹) y ∈ LinearMap.range B.embedding := by
      rw [← map_inv]
      exact stable _ _ hy
    obtain ⟨z,hz'⟩ := hz
    have he := (tate_invariance_and_diamond_on_nonCM N Δ p K κ B a).2 d s hs z
    rw [hz', act_inverse_diamond_apply] at he
    simpa only [act_mul_rev,mul_apply_eq_comp] using he
  have rep : D d * a * (D d)⁻¹ =
      D (d^2) * ((D d)⁻¹ * a * D d) * (D (d^2))⁻¹ := by
    rw [map_pow]; group
  rw [rep,cyclotomicDiamondConj,hs]
  simp only [act_mul_rev N Δ p K (D (d^2) * _) _, mul_apply_eq_comp,
    act_mul_rev N Δ p K (D (d^2)) _, hq _ (stable _ _ hx)]

end
end Paper60.SectionThree

