import CMComparison
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero

/-! Paper 60, §2 and Corollary 3.4. The remaining geometric input is the existence
of an abelian subvariety realizing the specified subgroup of geometric points.
No formula for its Tate rank or its dimension is required as an input. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison

open Paper60.OggPort Paper60.SectionSeven AlgebraicCurve ModularCurve
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    {B : Scheme.{0}} {f : B ⟶ base} (L : RelativeGroupLaw Qbar f)

/-- A point realization of the subgroup already constructed in the Fourier Picard group.
The equivalence is required to respect the actual relative group law of the scheme. -/
structure RealizesCM where
  points : SchemeHomOver (𝟙 base) f ≃ cmPoints Δ
  one : points (L.one (𝟙 base)) = 0
  add : ∀ x y, points (L.mul (𝟙 base) x y) = points x + points y

variable (R : RealizesCM Δ L) (hc : L.IsCommutative)
    (hB : AbelianSchemePropertyBundle Qbar f) (g : ℕ) [SmoothOfRelativeDimension g f]

include R in
theorem RealizesCM.nsmul (n : ℕ) (x : SchemeHomOver (𝟙 base) f) :
    R.points (L.nsmul (𝟙 base) n x) = n • R.points x := by
  induction n with
  | zero => rw [L.nsmul_zero, R.one, zero_smul]
  | succ n ih => rw [L.nsmul_succ, R.add, ih, succ_nsmul]

include R hc hB g in
theorem torsion_card (n : ℕ) (hn : n ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (cmPoints Δ) (n : ℤ)) = n ^ (2 * g) := by
  have h := RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero
    Qbar f L hc hB g n (by exact_mod_cast hn)
  rw [← h]
  apply Eq.symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv R.points ?_
  intro x
  change L.nsmul (𝟙 base) n x = L.one (𝟙 base) ↔ (n : ℤ) • R.points x = 0
  rw [← R.points.injective.eq_iff, RealizesCM.nsmul Δ L R, R.one, natCast_zsmul]

include R hc hB g in
/-- The actual smooth relative dimension of any abelian scheme realizing the CM points
equals the dimension in the paper's cusp-space computation. -/
theorem geometric_dimension :
    g = Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply dimension_of_torsion_counts Δ 2 (AddEquiv.refl (cmPoints Δ)) g
  intro n
  exact torsion_card Δ L R hc hB g _ (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))

include R hc hB g in
theorem geometric_cm_iff :
    2 * g < Analytic.genus (gammaDelta N Δ) - 1 ↔
      2 * Module.finrank ℂ (cmSubspaceDelta N Δ) < Analytic.genus (gammaDelta N Δ) - 1 := by
  rw [geometric_dimension Δ L R hc hB g]

include R hc hB g in
/-- Corollary 3.4 with the geometric CM dimension hypothesis on a realization.
Galois conjugation is the cyclotomic diamond action on the Fourier field. -/
theorem geometric_corollary34
    (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)
    (hcm : 2 * g < Analytic.genus (gammaDelta N Δ) - 1)
    (a : ↥(xHFunctionFieldBar N Δ) ≃ₐ[Qbar] ↥(xHFunctionFieldBar N Δ)) :
    FourierAutDescendsToCyclotomic N κ Δ a ∧
      (∀ s t : Qbar ≃ₐ[ℚ] Qbar, levelCyclotomicCharacter N κ s = levelCyclotomicCharacter N κ t →
        cyclotomicDiamondConj N Δ κ s a = cyclotomicDiamondConj N Δ κ t a) ∧
      ∀ (d : (ZMod N)ˣ) (s : Qbar ≃ₐ[ℚ] Qbar), levelCyclotomicCharacter N κ s = d ^ 2 →
        cyclotomicDiamondConj N Δ κ s a =
          arithmeticDiamond N Δ d * a * (arithmeticDiamond N Δ d)⁻¹ := by
  apply fourierAut_corollary34 Δ κ _ a
  have h := (geometric_cm_iff Δ L R hc hB g).mp hcm
  omega

#print axioms RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero
#print axioms geometric_dimension
#print axioms geometric_cm_iff
#print axioms geometric_corollary34

end
end Paper60.CMComparison
