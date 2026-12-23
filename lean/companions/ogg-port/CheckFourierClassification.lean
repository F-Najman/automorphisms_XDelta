import CheckLevel63HeckeComparison
import CheckSpecializationInjective
import CheckFourierForget
import Paper60.MainStatement
import Paper60.Level63Proposition91
import Paper60.Exceptional108Work.Count
import Paper60.ExceptionalPositiveWork.Five
import Paper60.NextCountsWork.FiveCounts

/-! Theorem 1.1 at the level of function fields over the algebraic closure of ℚ.
Modularity uses an analytic realization for the chosen embedding of constants.
All statements hold for every such embedding. -/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve AlgebraicCurve

noncomputable section

local notation "Qb" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (ι : Qb →ₐ[ℚ] ℂ)
  (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => Fa ≃ₐ[Qb] Fa

/-- The arithmetic automorphism is modular when its inverse pullback
is realized by an element of the analytic normalizer. -/
def IsFourierModular (a : Ga) : Prop :=
  ∃ u : Analytic.Aut (gammaDelta N Δ), AnalyticAutDescends N Δ ι u a⁻¹ ∧ Analytic.IsModular u

theorem isFourierModular_iff (a : Ga) :
    IsFourierModular N Δ ι a ↔ Analytic.IsModular (fourierAutEquiv N Δ ι hg a) := by
  constructor
  · rintro ⟨u, h, hu⟩
    rwa [analyticAut_eq_of_common_descent N Δ ι (fourierAutEquiv_descends N Δ ι hg a) h]
  · exact fun h => ⟨_, fourierAutEquiv_descends N Δ ι hg a, h⟩

include hg in
theorem card_fourier_modular :
    Nat.card {a : Ga // IsFourierModular N Δ ι a} =
      Nat.card {u : Analytic.Aut (gammaDelta N Δ) // Analytic.IsModular u} :=
  Nat.card_congr ((fourierAutEquiv N Δ ι hg).toEquiv.subtypeEquiv
    (isFourierModular_iff N Δ ι hg))

include hg in
theorem card_fourier_nonmodular :
    Nat.card {a : Ga // ¬ IsFourierModular N Δ ι a} =
      Nat.card {u : Analytic.Aut (gammaDelta N Δ) // ¬ Analytic.IsModular u} :=
  Nat.card_congr ((fourierAutEquiv N Δ ι hg).toEquiv.subtypeEquiv
    fun a => not_congr (isFourierModular_iff N Δ ι hg a))

include hg in
theorem exists_fourier_nonmodular_iff :
    (∃ a : Ga, ¬ IsFourierModular N Δ ι a) ↔
      ∃ u : Analytic.Aut (gammaDelta N Δ), ¬ Analytic.IsModular u := by
  refine (exists_congr fun a => not_congr (isFourierModular_iff N Δ ι hg a)).trans ?_
  exact (show (∃ u : Analytic.Aut (gammaDelta N Δ), ¬ Analytic.IsModular u) ↔ _ from
    (fourierAutEquiv N Δ ι hg).surjective.exists).symm

include hg in
theorem fourier_all_modular_iff :
    (∀ a : Ga, IsFourierModular N Δ ι a) ↔
      ∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u := by
  rw [← not_exists_not, ← not_exists_not (α := Analytic.Aut (gammaDelta N Δ)),
    exists_fourier_nonmodular_iff N Δ ι hg]

open TauCeti TauCeti.RiemannSurface in
theorem genus_delta37 : Analytic.genus (gammaDelta 37 delta37) = 4 := by
  let _ := (gammaDelta 37 delta37).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
  let _ := Level37.forgetful.finiteCWType_codomain
  have h := riemannHurwitz Level37.forgetful
  rw [(ramificationDegree_eq_zero_iff Level37.forgetful).mpr Level37.forgetful_unramified,
    Level37.forgetful_degree] at h
  have hy : (RiemannSurface.genus (Analytic.Curve Level37.G) : ℤ) = 2 := by
    exact_mod_cast gammaDelta37_genus
  rw [hy] at h
  change RiemannSurface.genus (Analytic.Curve Level37.H) = 4
  omega

theorem exceptional_genus (he : IsExceptionalLevel N Δ) : 2 ≤ Analytic.genus (gammaDelta N Δ) := by
  rcases isExceptionalLevel_iff.mp he with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ <;> cases h
  · rw [gammaDelta37_genus]
  · simp only [gammaDelta_top_eq, gamma0_63_genus]; decide
  · rw [gammaDelta108_genus]; decide
  · rw [genus_delta37]; decide
  · rw [gammaDelta63_genus]; decide

theorem fourier_exceptional (he : IsExceptionalLevel N Δ) :
    (∃ a : Ga, ¬ IsFourierModular N Δ ι a) ∧
      Nat.card (Ga) = 2 * Nat.card {a : Ga // IsFourierModular N Δ ι a} := by
  have hg := exceptional_genus N Δ he
  rw [exists_fourier_nonmodular_iff N Δ ι hg, card_fourierAut_eq_analytic N Δ hg,
    card_fourier_modular N Δ ι hg]
  exact ⟨exists_nonmodular_of_isExceptionalLevel N Δ he, exceptional_modular_index_two N Δ he⟩

/-- The classification with its genus and automorphisms on the arithmetic
Fourier field over the algebraic closure of ℚ. -/
def FourierClassification : Prop :=
  ∀ (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ), -1 ∈ H →
    2 ≤ genusFF Qb (xHFunctionFieldBar M H) →
      ((∃ a, ¬ IsFourierModular M H ι a) ↔ IsExceptionalLevel M H)

theorem fourierClassification_iff : FourierClassification ι ↔ AnalyticClassification := by
  unfold FourierClassification AnalyticClassification
  simp only [Specialization.genusFF_eq_analyticGenus]
  exact forall_congr' fun M => forall_congr' fun _ => forall_congr' fun H =>
    forall_congr' fun _ => forall_congr' fun h =>
      iff_congr (exists_fourier_nonmodular_iff M H ι h) Iff.rfl

#print axioms isFourierModular_iff
#print axioms card_fourier_modular
#print axioms card_fourier_nonmodular
#print axioms exists_fourier_nonmodular_iff
#print axioms fourier_all_modular_iff
#print axioms genus_delta37
#print axioms exceptional_genus
#print axioms fourier_exceptional
#print axioms fourierClassification_iff

end
end Paper60.OggPort
