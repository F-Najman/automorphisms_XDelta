import WeberOrders
import TauCeti.NumberTheory.Modular.Stabilizer

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weber

open Paper60.Arithmetic Paper60.Weighted NeronModelInfra
open TauCeti.ModularGroup UpperHalfPlane ModularGroup
open private stabilizer_card from WeightedBranches
open scoped Modular

local notation "Qbar" => AlgebraicClosure ℚ
variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ

local notation "Γs" => sourceGroup N ℓ Δ
local notation "Sg" => Analytic.projectiveGroup Γs

/-- The noncentral elements fixing either special representative have
lower left entry ±1. -/
theorem fix_special {γ : SL(2, ℤ)} {z : ℍ} (hz : z = I ∨ z = ρ)
    (hγ : γ ∈ Gamma0 ℓ) (he : γ • z = z) :
    γ ∈ ({1,-1} : Finset SL(2, ℤ)) := by
  have hn : (ℓ : ℤ) ∣ γ 1 0 := mem_Gamma0_iff_dvd.mp hγ
  have hl : ¬ (ℓ : ℤ) ∣ 1 := by exact_mod_cast (Fact.out : ℓ.Prime).not_dvd_one
  rcases hz with rfl | rfl
  · rw [stabilizer_I] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact (hl hn).elim
    · exact (hl (dvd_neg.mp hn)).elim
  · rw [stabilizer_ρ] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact (hl hn).elim
    · exact (hl (dvd_neg.mp hn)).elim
    · exact (hl hn).elim
    · exact (hl (dvd_neg.mp hn)).elim

omit [NeZero N] in
theorem lift_to_delta (hg : ¬ ℓ ∣ N) (Δ : Subgroup (ZMod N)ˣ) (z : ℍ) (a : SL(2, ℤ)) :
    ∃ g : gammaDelta N Δ, a * g.val ∈ Gamma0 ℓ := by
  let C : Lines ℓ (normalizedTorus z) := ⟨ℤ ∙ generator ℓ z a, by
    rw [card_span, generator_order]⟩
  obtain ⟨c,hc⟩ := (kernelEquiv Δ hg z).surjective C
  induction c using QuotientGroup.induction_on with
  | H g =>
    have he := congrArg Subtype.val hc.symm
    change ℤ ∙ generator ℓ z a = ℤ ∙ generator ℓ z g.val⁻¹ at he
    rw [generator_span_eq, inv_inv] at he
    exact ⟨g,he⟩

omit [NeZero N] in
theorem lift_special (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {z y : ℍ} (hy : y = I ∨ y = ρ) (a : SL(2, ℤ)) (ha : a • z = y) :
    ∃ g : ΓΔ, Nat.card (stabilizer Sg (g⁻¹ • z)) = 1 := by
  obtain ⟨g,hg⟩ := lift_to_delta hg Δ z a
  let b := a * g.val
  have hb : b • (g⁻¹ • z) = y := by
    change (a * g.val) • (g.val⁻¹ • z) = y
    rw [mul_smul, smul_inv_smul, ha]
  let f : stabilizer Γs (g⁻¹ • z) → ({1,-1} : Finset SL(2, ℤ)) := fun t =>
    ⟨b * t.val.val * b⁻¹, by
      apply fix_special hy ((Gamma0 ℓ).mul_mem
        ((Gamma0 ℓ).mul_mem hg t.val.property.2) ((Gamma0 ℓ).inv_mem hg))
      rw [← hb, mul_smul, inv_smul_smul, mul_smul]
      exact congrArg (fun z : ℍ => b • z) (show t.val.val • (g⁻¹ • z) = _ from t.property)⟩
  have hi : Function.Injective f := by
    intro x y he
    have hc : b * x.val.val * b⁻¹ = b * y.val.val * b⁻¹ := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel hc)))
  have hu := Nat.card_le_card_of_injective f hi
  rw [stabilizer_card (H := Γs) ⟨(neg_one_mem_gammaDelta_iff N Δ).mpr hs, neg_one_mem_Gamma0⟩,
    Nat.card_eq_fintype_card (α := ↥({1,-1} : Finset SL(2, ℤ))), Fintype.card_coe] at hu
  have hm : ({1,-1} : Finset SL(2, ℤ)).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  have hl : 0 < Nat.card (stabilizer Sg (g⁻¹ • z)) := Nat.card_pos
  exact ⟨g,by omega⟩

end Paper60.Weber
