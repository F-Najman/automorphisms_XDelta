import Paper60.OpusBases.T1R32.Forms
import Paper60.OpusBases.W2.All
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-! # dim S₂(Γ_Δ(69)) ≤ 13, Table 1 row 32

X = X_Δ(69) has genus 13 (`X0Batch.Cover69.genus_H`). Fix the nonzero cusp form
`g = minusPiece 0 = W₁F₁`. By `W2.canonical_coordinates`, `f ↦ f/g` is an injective linear map
from S₂(Γ_Δ(69)) to the Riemann–Roch space of an effective divisor of degree 2·13 − 2 = 24, and
Clifford's theorem (`Divisor.two_mul_dim_le_degree_add_two`) bounds the dimension of that space
by 24/2 + 1 = 13. -/

namespace Paper60.OpusBases.T1R32

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry

noncomputable section

/-- The genus-13 curve. -/
abbrev XX := Analytic.Curve (gammaDelta 69 Da)

local instance : CompactSpace XX :=
  (gammaDelta 69 Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : FiniteCWType XX :=
  (gammaDelta 69 Da).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem k_genus : TauCeti.genus ℂ (MeromorphicFunction XX) = 13 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := XX)).trans X0Batch.Cover69.genus_H)

/-- **dim S₂(Γ_Δ(69)) ≤ 13.** -/
theorem finrank_SX_le : Module.finrank ℂ SX ≤ 13 := by
  obtain ⟨D, -, hdeg, hmem, hinj, -⟩ :=
    W2.canonical_coordinates (H := gammaDelta 69 Da) (minusPiece 0) minusPiece_ne_zero
  rw [X0Batch.Cover69.genus_H] at hdeg
  have hL := MeromorphicFunction.isFunctionField (X := XX)
  have hex : IsIntegrallyClosedIn ℂ (MeromorphicFunction XX) := isIntegrallyClosedIn_of_isAlgClosed
  have := finiteDimensional_riemannRochSpace hL D
  have hcl := Divisor.two_mul_dim_le_degree_add_two hL hex (D := D) (by rw [hdeg]; norm_num)
    (by rw [hdeg, k_genus])
  rw [hdeg, Divisor.dim_def] at hcl
  let r : SX →ₗ[ℂ] riemannRochSpace D := (W2.rhoLinear (minusPiece 0)).codRestrict _ hmem
  have hr : Function.Injective r := fun f g h ↦ hinj (congrArg Subtype.val h)
  have key : ∀ n : ℕ, 2 * (n : ℤ) ≤ 2 * 13 - 2 + 2 → n ≤ 13 := fun n h ↦ by omega
  exact (LinearMap.finrank_le_finrank_of_injective hr).trans (key _ hcl)

/-- S₂(Γ_Δ(69)) is finite-dimensional: it injects into a Riemann–Roch space. -/
theorem finiteDimensional_SX : FiniteDimensional ℂ SX := by
  obtain ⟨D, -, -, hmem, hinj, -⟩ :=
    W2.canonical_coordinates (H := gammaDelta 69 Da) (minusPiece 0) minusPiece_ne_zero
  have := finiteDimensional_riemannRochSpace (MeromorphicFunction.isFunctionField (X := XX)) D
  let r : SX →ₗ[ℂ] riemannRochSpace D := (W2.rhoLinear (minusPiece 0)).codRestrict _ hmem
  exact FiniteDimensional.of_injective r fun f g h ↦ hinj (congrArg Subtype.val h)

end

end Paper60.OpusBases.T1R32

#print axioms Paper60.OpusBases.T1R32.finrank_SX_le
