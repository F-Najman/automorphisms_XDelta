import Paper60.Gamma0ThirtySevenExceptional
import Paper60.Level63LiftComparison

/-! # `X₀(37)`: finiteness of the automorphism group and the lower bound `4 ≤ #Aut`

The four automorphisms are the identity, the Fricke involution `Uw`, an automorphism `ι` fixing
six points (the hyperelliptic involution), and the composite `Uw ∘ ι`.  They are pairwise
distinct because `Uw` fixes at most five points (`fricke37_fixed_card_le`). -/

namespace Paper60

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

namespace Base37

noncomputable local instance : CompactSpace X37 :=
  (gammaDelta 37 ⊤).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable local instance : FiniteCWType X37 :=
  (gammaDelta 37 ⊤).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X₀(37)`. -/
abbrev Field37 := MeromorphicFunction X37

theorem field37_isFunctionField : IsFunctionField ℂ Field37 :=
  MeromorphicFunction.isFunctionField

instance finiteField37Aut : Finite (Field37 ≃ₐ[ℂ] Field37) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [field37_genus])

/-- **The automorphism group of `X₀(37)` is finite.** -/
instance finiteAut37 : Finite (Analytic.Aut (gammaDelta 37 ⊤)) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X37) (Y := X37)).injective

/-- Automorphisms of the curve correspond to complex automorphisms of its function field. -/
theorem card_aut37_eq_card_fieldAut :
    Nat.card (Analytic.Aut (gammaDelta 37 ⊤)) = Nat.card (Field37 ≃ₐ[ℂ] Field37) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X37) (Y := X37))

/-- **Lower bound**: `X₀(37)` has at least four automorphisms. -/
theorem four_le_card_aut37 : 4 ≤ Nat.card (Analytic.Aut (gammaDelta 37 ⊤)) := by
  obtain ⟨ι, hι1, S, hS, hfix⟩ := exists_involution_fixing_six_points
  have hU1 : Fricke37.Uw ≠ Diffeomorph.refl _ _ _ := fun h => by
    have := fricke37_fixed_card_le S (fun x _ => by rw [h]; rfl)
    omega
  have hU2 : Fricke37.Uw ≠ ι := fun h => by
    have := fricke37_fixed_card_le S (fun x hx => by rw [h]; exact hfix x hx)
    omega
  let v : Analytic.Aut (gammaDelta 37 ⊤) := ι.trans Fricke37.Uw
  have hv : ∀ x, v x = Fricke37.Uw (ι x) := fun _ => rfl
  have hv1 : v ≠ Diffeomorph.refl _ _ _ := fun h => by
    have := fricke37_fixed_card_le S (fun x hx => by
      have h1 := congrArg (fun u : Analytic.Aut (gammaDelta 37 ⊤) => u x) h
      simp only [hv, hfix x hx] at h1
      exact h1)
    omega
  have hv2 : v ≠ Fricke37.Uw := fun h => by
    apply hι1
    apply Diffeomorph.ext
    intro x
    have h1 := congrArg (fun u : Analytic.Aut (gammaDelta 37 ⊤) => u x) h
    simp only [hv] at h1
    exact Fricke37.Uw.injective h1
  have hv3 : v ≠ ι := fun h => by
    apply hU1
    apply Diffeomorph.ext
    intro y
    obtain ⟨x, rfl⟩ := ι.surjective y
    have h1 := congrArg (fun u : Analytic.Aut (gammaDelta 37 ⊤) => u x) h
    simp only [hv] at h1
    exact h1
  let F : Fin 4 → Analytic.Aut (gammaDelta 37 ⊤) := ![Diffeomorph.refl _ _ _, Fricke37.Uw, ι, v]
  have hF : Function.Injective F := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [F] at hij ⊢ <;>
      first
        | exact hU1 hij.symm | exact hU1 hij | exact hι1 hij.symm | exact hι1 hij
        | exact hv1 hij.symm | exact hv1 hij | exact hU2 hij | exact hU2 hij.symm
        | exact hv2 hij.symm | exact hv2 hij | exact hv3 hij.symm | exact hv3 hij
  simpa using Nat.card_le_card_of_injective F hF

end Base37

#print axioms Base37.finiteAut37
#print axioms Base37.four_le_card_aut37

end Paper60
