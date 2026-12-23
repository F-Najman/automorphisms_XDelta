import ArithmeticDescent
import CheckPositiveCriterion
import CheckPlaceFaithful

/-! Transport the identity for one automorphism. The native Hecke divisor has
the positive diamond at the target. For the unmarked iteration the successor
is the conjugate by coefficient Galois alone. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.Weighted
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.OneCorrespondence

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "X" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "Pa" => Place Qbar Fa
local notation "Sa" => SemilinearAut Qbar Fa
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))


variable (ι : Qbar →ₐ[ℚ] ℂ)
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Pushforward on geometric places when the automorphism has pullback a. -/
def push (a : Ga) : Sa := SemilinearAut.ofAlgAut a⁻¹

theorem point_push {u : Analytic.Aut ΓΔ} {a : Ga}
    (hu : AnalyticAutDescends N Δ ι u a) (P : Pa) :
    arithmeticPoint N Δ ι (push a • P) = u (arithmeticPoint N Δ ι P) := by
  apply (arithmeticPoint_iff N Δ ι _ _).mpr
  intro f
  have he : fourierMeromorphic N Δ ι (a f) =
      MeromorphicFunction.comapAlgEquiv u (fourierMeromorphic N Δ ι f) :=
    (analyticFourierEquiv N Δ).symm_apply_eq.mpr (hu f)
  rw [push, SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
    SemilinearAut.ofAlgAut_smul]
  rw [(arithmeticPoint_iff N Δ ι P _).mp rfl (a f), he, MeromorphicFunction.comapAlgEquiv_apply]

/-- Equation (4.1) at a single lift, on divisors of geometric places. -/
def Step (ℓ : ℕ) [Fact ℓ.Prime] (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)
    (σ : Gal) (a : Ga) : Prop :=
  ∀ P : Pa, native N ℓ Δ (Finsupp.single (push a • P) 1) =
    push (cyclotomicDiamondConj N Δ κ σ a) • native N ℓ Δ (Finsupp.single P 1)

local notation "coef" => arithmeticGalois (xHFunctionField N Δ)

omit [NeZero N] in
theorem push_conj (σ : Gal) (a : Ga) :
    push (arithmeticAutGaloisConj N Δ σ a) = coef σ * push a * (coef σ)⁻¹ := by
  simp only [push, map_inv, arithmeticAutGaloisConj_semilinear, mul_inv_rev, inv_inv, mul_assoc]

theorem push_mark (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar) (σ : Gal) (a : Ga) :
    push (cyclotomicDiamondConj N Δ κ σ a) =
      cyclotomicDiamondGalois N Δ κ σ * push a * (cyclotomicDiamondGalois N Δ κ σ)⁻¹ := by
  simp only [push, map_inv, cyclotomicDiamondConj_semilinear, mul_inv_rev, inv_inv, mul_assoc]

theorem native_coef (σ : Gal) (D : AlgebraicCurve.Divisor Qbar Fa) :
    native N ℓ Δ (coef σ • D) = coef σ • native N ℓ Δ D := by
  let k : CyclotomicField N ℚ →ₐ[ℚ] Qbar := IsAlgClosed.lift
  let d := levelCyclotomicCharacter N k σ
  have e := native_galois (ℓ := ℓ) k σ D
  change native N ℓ Δ ((SemilinearAut.ofAlgAut (arithmeticDiamond N Δ d) * coef σ) • D) =
    (SemilinearAut.ofAlgAut (arithmeticDiamond N Δ d) * coef σ) • native N ℓ Δ D at e
  rw [mul_smul, native_diamond, mul_smul] at e
  exact MulAction.injective _ e

/-- Transport by coefficient Galois, which commutes with the marked lift of σ. -/
theorem Step.next {σ : Gal} {a : Ga} (h : Step ℓ κ σ a) :
    Step ℓ κ σ (arithmeticAutGaloisConj N Δ σ a) := by
  let c := coef σ
  let g := cyclotomicDiamondGalois N Δ κ σ
  have hc : Commute c g :=
    (arithmeticGalois_commutes_diamond N Δ σ (levelCyclotomicCharacter N κ σ)).mul_right
      (Commute.refl _)
  have he : push (cyclotomicDiamondConj N Δ κ σ (arithmeticAutGaloisConj N Δ σ a)) * c =
      c * push (cyclotomicDiamondConj N Δ κ σ a) := by
    rw [push_mark, push_conj, push_mark]
    change g * (c * push a * c⁻¹) * g⁻¹ * c = c * (g * push a * g⁻¹)
    rw [← mul_assoc, ← mul_assoc, ← hc.eq, mul_assoc _ g⁻¹ c, ← hc.inv_right.eq]
    group
  intro P
  obtain ⟨Q, rfl⟩ : ∃ Q : Pa, c • Q = P := ⟨c⁻¹ • P, smul_inv_smul _ _⟩
  have e₁ : push (arithmeticAutGaloisConj N Δ σ a) • (c • Q) = c • (push a • Q) := by
    rw [push_conj, mul_smul, show c = coef σ from rfl, inv_smul_smul, mul_smul]
  rw [e₁, ← SemilinearAut.smul_single c, ← SemilinearAut.smul_single c]
  unfold c
  rw [native_coef, native_coef, h Q, ← mul_smul, ← mul_smul, he]

end Paper60.OneCorrespondence

