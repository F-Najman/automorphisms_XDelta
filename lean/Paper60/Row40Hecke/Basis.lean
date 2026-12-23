import Paper60.Row40.Classification
import Paper60.Row40.FormsJet
import Paper60.Row40.RankData

/-! # A basis of the weight-two cusp forms on the genus-five curve of row 17

The five eta forms `Row40.etaCuspForm` are independent (`Row40.etaCuspForm_independent`).
Their ratios to `denom` have a common canonical pole bound of degree 8 = 2·5 − 2. As in
`Row30.canonical_action_of_card_eq_genus`, they therefore span the whole Riemann–Roch space.
Every cusp form has its ratio in that space (`Row40.ratio_mem`), and the ratio map is injective.
So the five forms span S₂(Γ_Δ′(40)).

A form is determined by its Fourier coefficients at the pivots 1, 2, 3, 5, 7, because the sample
matrix is invertible (`Row40.secCheck`). -/

namespace Paper60.Row40Hecke

open Paper60.Row40 TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped UpperHalfPlane

noncomputable section

/-- Weight-two cusp forms on the genus-five curve of row 17. -/
abbrev S40 := CuspForm G40 2

/-- The ratios of the five eta forms span the Riemann–Roch space of the canonical pole divisor. -/
theorem span_r : Submodule.span ℂ (Set.range r) = riemannRochSpace poles := by
  have hL := MeromorphicFunction.isFunctionField (X := Y)
  have hex : IsIntegrallyClosedIn ℂ L40 := isIntegrallyClosedIn_of_isAlgClosed
  have := finiteDimensional_riemannRochSpace hL poles
  have hs : Submodule.span ℂ (Set.range r) ≤ riemannRochSpace poles := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact r_mem i
  have hg : genus ℂ L40 = 5 := NearHurwitzWork.L40b.k40b_genus
  have hD : Divisor.degree poles = 2 * (genus ℂ L40 : ℤ) - 2 := by
    rw [poles_degree, hg]
    norm_num
  have hdim : genus ℂ L40 ≤ poles.dim := by
    have h := Submodule.finrank_mono hs
    rw [finrank_span_eq_card r_independent, Fintype.card_fin] at h
    rw [Divisor.dim_def, hg]
    exact h
  have hc := (divisorClass_eq_canonicalClass_iff hL hex poles).mpr ⟨hD, hdim⟩
  apply Submodule.eq_of_le_of_finrank_eq hs
  rw [finrank_span_eq_card r_independent, Fintype.card_fin, ← Divisor.dim_def,
    (isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hL hex hc).dim_eq hL hex, hg]

/-- The five eta forms span all weight-two cusp forms on the curve of row 17. -/
theorem span_etaCuspForm : Submodule.span ℂ (Set.range etaCuspForm) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hf : ratioLinear f ∈ Submodule.span ℂ (Set.range r) := by
    rw [span_r]
    exact ratio_mem f
  have hr : Set.range r = ratioLinear '' Set.range etaCuspForm := by
    rw [← Set.range_comp]
    rfl
  rw [hr, Submodule.span_image] at hf
  obtain ⟨g, hg, he⟩ := Submodule.mem_map.mp hf
  rwa [← ratioLinear_injective he]

/-- The basis of S₂(Γ_Δ′(40)) formed by the five eta forms. -/
def basis40 : Module.Basis (Fin 5) ℂ S40 :=
  Module.Basis.mk etaCuspForm_independent span_etaCuspForm.ge

@[simp] theorem basis40_apply (i : Fin 5) : basis40 i = etaCuspForm i :=
  Module.Basis.mk_apply _ _ _

theorem finrank_S40 : Module.finrank ℂ S40 = 5 := by
  rw [Module.finrank_eq_card_basis basis40, Fintype.card_fin]

/-- The Fourier coefficients of the basis forms through degree 48. -/
theorem coeff_etaCuspForm (i : Fin 5) (n : Fin 49) :
    (qExpansion 1 (etaCuspForm i : ℍ → ℂ)).coeff n.val = (jet i n : ℂ) :=
  qExpansion_etaForm i n

/-- The q-expansion coefficient at width one, as a linear functional. -/
def coeffLM (n : ℕ) : S40 →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    one_mem_eta_periods (2 : ℤ)).comp CuspForm.toModularFormₗ)

theorem coeffLM_apply (n : ℕ) (f : S40) :
    coeffLM n f = (qExpansion 1 (f : ℍ → ℂ)).coeff n := rfl

/-- Basis coordinates from the coefficients at the five pivots. -/
theorem repr_eq_pivots (f : S40) (j : Fin 5) :
    4 * basis40.repr f j = ∑ k, coeffLM (secSample k) f * (secInv k j : ℂ) := by
  conv_rhs => rw [← basis40.sum_repr f]
  have hc : ∀ i k, coeffLM (secSample k) (basis40 i) = (jet i (secSample k) : ℂ) := by
    intro i k
    rw [basis40_apply, coeffLM_apply, coeff_etaCuspForm]
  simp only [map_sum, map_smul, hc, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs : ∀ i, ∑ k, basis40.repr f i * (jet i (secSample k) : ℂ) * (secInv k j : ℂ) =
      basis40.repr f i * (if i = j then 4 else 0) := by
    intro i
    have h := congrArg (Int.cast : ℤ → ℂ) (secCheck i j)
    push_cast at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp only [hs, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Two forms with the same coefficients at the five pivots are equal. -/
theorem eq_of_pivots {f g : S40} (h : ∀ k, coeffLM (secSample k) f = coeffLM (secSample k) g) :
    f = g := by
  apply basis40.repr.injective
  ext j
  have hf := repr_eq_pivots f j
  have hg := repr_eq_pivots g j
  simp only [h] at hf
  rw [← hg] at hf
  exact mul_left_cancel₀ (by norm_num) hf

end
end Paper60.Row40Hecke
