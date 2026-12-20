import Paper60.OpusBases.T1R19.Forms
import Paper60.OpusBases.W2.All
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-! # dim S₂(Γ_Δ(44)) ≤ 8, Table 1 row 19

X = X_Δ(44) has genus 8 (`Ramified44.genus_H`). Fix the nonzero cusp form `g = minusPiece 0`. By
`W2.canonical_coordinates`, `f ↦ f/g` is an injective linear map from S₂(Γ_Δ(44)) to the
Riemann–Roch space of an effective divisor of degree 2·8 − 2 = 14, and Clifford's theorem
(`Divisor.two_mul_dim_le_degree_add_two`) bounds the dimension of that space by 14/2 + 1 = 8. -/

namespace Paper60.OpusBases.T1R19

open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry

noncomputable section

/-- The genus-8 curve. -/
abbrev XX := Analytic.Curve (gammaDelta 44 Da)

local instance : CompactSpace XX :=
  (gammaDelta 44 Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : FiniteCWType XX :=
  (gammaDelta 44 Da).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem k_genus : TauCeti.genus ℂ (MeromorphicFunction XX) = 8 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := XX)).trans Paper60.OpusFour.Ramified44.genus_H)

/-- **dim S₂(Γ_Δ(44)) ≤ 8.** -/
theorem finrank_SX_le : Module.finrank ℂ SX ≤ 8 := by
  obtain ⟨D, -, hdeg, hmem, hinj, -⟩ :=
    W2.canonical_coordinates (H := gammaDelta 44 Da) (minusPiece 0) (minusPiece_ne_zero' 0)
  rw [Paper60.OpusFour.Ramified44.genus_H] at hdeg
  have hL := MeromorphicFunction.isFunctionField (X := XX)
  have hex : IsIntegrallyClosedIn ℂ (MeromorphicFunction XX) := isIntegrallyClosedIn_of_isAlgClosed
  have := finiteDimensional_riemannRochSpace hL D
  have hcl := Divisor.two_mul_dim_le_degree_add_two hL hex (D := D) (by rw [hdeg]; norm_num)
    (by rw [hdeg, k_genus])
  rw [hdeg, Divisor.dim_def] at hcl
  let r : SX →ₗ[ℂ] riemannRochSpace D := (W2.rhoLinear (minusPiece 0)).codRestrict _ hmem
  have hr : Function.Injective r := fun f g h ↦ hinj (congrArg Subtype.val h)
  have key : ∀ n : ℕ, 2 * (n : ℤ) ≤ 2 * 8 - 2 + 2 → n ≤ 8 := fun n h ↦ by omega
  exact (LinearMap.finrank_le_finrank_of_injective hr).trans (key _ hcl)

/-- S₂(Γ_Δ(44)) is finite-dimensional: it injects into a Riemann–Roch space. -/
theorem finiteDimensional_SX : FiniteDimensional ℂ SX := by
  obtain ⟨D, -, -, hmem, hinj, -⟩ :=
    W2.canonical_coordinates (H := gammaDelta 44 Da) (minusPiece 0) (minusPiece_ne_zero' 0)
  have := finiteDimensional_riemannRochSpace (MeromorphicFunction.isFunctionField (X := XX)) D
  let r : SX →ₗ[ℂ] riemannRochSpace D := (W2.rhoLinear (minusPiece 0)).codRestrict _ hmem
  exact FiniteDimensional.of_injective r fun f g h ↦ hinj (congrArg Subtype.val h)

end

end Paper60.OpusBases.T1R19

#print axioms Paper60.OpusBases.T1R19.finrank_SX_le
