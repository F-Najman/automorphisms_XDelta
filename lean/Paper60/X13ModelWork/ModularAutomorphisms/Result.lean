import Paper60.X13ModelWork.AutomorphismBound.Result
import Paper60.NormalizerOrder
import NormalizerDelta.Gamma1Count
import NormalizerDelta.SanityD

/-! # Stage `ModularAutomorphisms` (parent P12)

For the actual compact modular curve `X₁(13) = Paper60.Analytic.Curve (Gamma1 13)`:

* **Lower bound.** There are exactly `12` modular biholomorphisms, i.e. biholomorphisms induced
  by the real projective normalizer of the image of `Γ₁(13)` in `PSL₂(ℝ)`.
  * `Γ₁(13)` and `Γ_{±1}(13) = ±Γ₁(13)` have the same image in `PSL₂(ℝ)`
    (`projectiveGroup_Gamma1_13`). So they give the same curve and the same modular count
    (`card_modularAut_congr`).
  * The project's faithfulness theorem `Analytic.modularAutEquiv` identifies the modular
    biholomorphisms with `Nor_{PSL₂(ℝ)}(Γ)/Γ`. `slNormalizerQuotientEquiv` identifies this with
    `Nor_{SL₂(ℝ)}(±Γ₁(13))/±Γ₁(13)`.
  * The normalizer library (`NormalizerLean.card_BG_pmGamma1R'`) computes this quotient as
    `2^ω(13) · φ(13)/2 = 2 · 6 = 12`.
* **Upper bound.** `AutomorphismBound.result` gives `|Aut X₁(13)| ≤ 12`.
* **Assembly.** Every biholomorphism of `X₁(13)` is modular and `|Aut X₁(13)| = 12`. Every
  `ℂ`-automorphism of `ℂ(X₁(13))` is the pullback along a modular biholomorphism.
-/

namespace Paper60.X13ModelWork.ModularAutomorphisms

open CongruenceSubgroup Paper60.Analytic
open scoped MatrixGroups

/-- `{±1} ≤ (ℤ/13ℤ)ˣ`, the normalizer library's `pmOne 13`. -/
abbrev pm13 : Subgroup (ZMod 13)ˣ := NormalizerLean.pmOne 13

theorem neg_one_mem_pm13 : (-1 : (ZMod 13)ˣ) ∈ pm13 := Subgroup.mem_zpowers _

/-- `Γ_{±1}(13) = Γ₁(13) ⊔ ⟨-1⟩` in `SL₂(ℤ)`. -/
theorem gammaDelta_pm13 : gammaDelta 13 pm13 = Gamma1 13 ⊔ Subgroup.zpowers (-1) := by
  rw [gammaDelta_eq_normalizerLean]
  exact NormalizerLean.GammaDelta_pmOne' 13

/-- `Γ₁(13)` and `Γ_{±1}(13)` have the same image in `PSL₂(ℝ)`. -/
theorem projectiveGroup_Gamma1_13 :
    projectiveGroup (Gamma1 13) = projectiveGroup (gammaDelta 13 pm13) := by
  rw [gammaDelta_pm13, projectiveGroup, projectiveGroup, Subgroup.map_sup,
    MonoidHom.map_zpowers]
  have : sl2zToPSL2R (-1 : SL(2, ℤ)) = 1 := by
    rw [sl2zToPSL2R_neg, map_one]
  rw [this, Subgroup.zpowers_one_eq_bot, sup_bot_eq]

/-- The number of modular biholomorphisms depends only on the image in `PSL₂(ℝ)`. -/
theorem card_modularAut_congr {H H' : Subgroup SL(2, ℤ)}
    (h : projectiveGroup H = projectiveGroup H') :
    Nat.card {u : Aut H // IsModular u} = Nat.card {u : Aut H' // IsModular u} := by
  rw [card_modularAut, card_modularAut]
  unfold ModularQuotient
  rw [h]

/-- The normalizer library: `|Nor_{SL₂(ℝ)}(±Γ₁(13)) / ±Γ₁(13)| = 12`. -/
theorem card_BG_pmGamma1R_13 :
    Nat.card (NormalizerLean.BG (NormalizerLean.pmGamma1R 13)) = 12 := by
  rw [NormalizerLean.card_BG_pmGamma1R' (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.totient_prime (by norm_num)]
  rfl

/-- The diamond subgroup of `Nor_{SL₂(ℝ)}(±Γ₁(13)) / ±Γ₁(13)` has order six, i.e. index two. -/
theorem card_diamonds_13 : Nat.card (NormalizerLean.diamonds 13) = 6 := by
  rw [NormalizerLean.card_diamonds' (by norm_num), Nat.totient_prime (by norm_num)]

/-- `X_{±1}(13)` has exactly twelve modular biholomorphisms. -/
theorem card_modularAut_gammaDelta_pm13 :
    Nat.card {u : Aut (gammaDelta 13 pm13) // IsModular u} = 12 := by
  rw [card_modularAut, card_modularQuotient_eq_card_slNormalizerQuotient 13 pm13 neg_one_mem_pm13]
  change Nat.card (NormalizerLean.BG (gammaDeltaReal 13 pm13)) = 12
  rw [gammaDeltaReal_eq_normalizerLean]
  exact card_BG_pmGamma1R_13

/-- **Lower bound.** The actual `X₁(13)` has exactly twelve modular biholomorphisms. -/
theorem card_modularAut_Gamma1_13 :
    Nat.card {u : Aut (Gamma1 13) // IsModular u} = 12 := by
  rw [card_modularAut_congr projectiveGroup_Gamma1_13]
  exact card_modularAut_gammaDelta_pm13

/-- The real projective normalizer quotient of `Γ₁(13)` has order twelve. -/
theorem card_modularQuotient_Gamma1_13 : Nat.card (ModularQuotient (Gamma1 13)) = 12 := by
  rw [← card_modularAut]
  exact card_modularAut_Gamma1_13

/-- Finiteness of `Aut X₁(13)` (from `AutomorphismBound`). -/
theorem finite_aut_Gamma1_13 : Finite (Aut (Gamma1 13)) :=
  AutomorphismBound.result.2.2.2.2.2.1

/-- Lower bound on all biholomorphisms of `X₁(13)`. -/
theorem twelve_le_card_aut_Gamma1_13 : 12 ≤ Nat.card (Aut (Gamma1 13)) := by
  have := finite_aut_Gamma1_13
  exact card_modularAut_Gamma1_13 ▸ Finite.card_subtype_le _

/-! ## Assembly with the upper bound -/

section Assembly

open DegreeAndGeneration SexticExtension

theorem card_aut_Gamma1_13_le : Nat.card (Aut (Gamma1 13)) ≤ 12 :=
  AutomorphismBound.result.2.2.2.2.2.2

/-- **Every biholomorphism of the compact curve `X₁(13)` is modular.** -/
theorem isModular_of_Gamma1_13 (u : Aut (Gamma1 13)) : IsModular u := by
  have := finite_aut_Gamma1_13
  by_contra hu
  have h := Finite.card_subtype_lt (p := IsModular) hu
  rw [card_modularAut_Gamma1_13] at h
  exact absurd card_aut_Gamma1_13_le (not_le.mpr h)

theorem card_aut_Gamma1_13 : Nat.card (Aut (Gamma1 13)) = 12 := by
  have := finite_aut_Gamma1_13
  exact le_antisymm card_aut_Gamma1_13_le twelve_le_card_aut_Gamma1_13

/-- All biholomorphisms of `X₁(13)` are parametrized, without repetition, by the real projective
normalizer quotient of `Γ₁(13)`. -/
noncomputable def modularQuotientEquivAut : ModularQuotient (Gamma1 13) ≃ Aut (Gamma1 13) :=
  (modularAutEquiv (Gamma1 13)).trans (Equiv.subtypeUnivEquiv isModular_of_Gamma1_13)

theorem modularQuotientEquivAut_mk (g : Subgroup.normalizer (projectiveGroup (Gamma1 13) :
    Set PSL(2, ℝ))) : modularQuotientEquivAut (QuotientGroup.mk g) = normalizerAut g := by
  change normalizerAut (QuotientGroup.mk g : ModularQuotient (Gamma1 13)).out = normalizerAut g
  exact (normalizerAut_eq_iff (Gamma1 13)).mpr (Quotient.out_eq _)

/-- `ℂ(X₁(13))` has exactly twelve `ℂ`-automorphisms. -/
theorem card_fieldAut_X13 : Nat.card (FX13 ≃ₐ[ℂ] FX13) = 12 := by
  rw [← AutomorphismBound.card_aut_X13]
  exact card_aut_Gamma1_13

/-- Every `ℂ`-automorphism of `ℂ(X₁(13))` is the pullback along a modular biholomorphism. -/
theorem exists_modular_of_fieldAut (σ : FX13 ≃ₐ[ℂ] FX13) :
    ∃ u : Aut (Gamma1 13), IsModular u ∧
      Paper60.MeromorphicComparison.comapEquiv (X := X13) (Y := X13) u = σ :=
  ⟨_, isModular_of_Gamma1_13 _, Equiv.apply_symm_apply _ σ⟩

/-- **Endpoint.** For the actual compact modular curve `X₁(13) = Analytic.Curve (Gamma1 13)`:
the real projective normalizer quotient has order `12`; there are exactly `12` modular
biholomorphisms; the biholomorphism group is finite of order `12`; every biholomorphism is
modular, i.e. induced on `ℍ` by an element of the normalizer of the image of `Γ₁(13)` in
`PSL₂(ℝ)`; and `ℂ(X₁(13))` has exactly `12` `ℂ`-automorphisms, each the pullback along a modular
biholomorphism. -/
theorem result :
    Nat.card (ModularQuotient (Gamma1 13)) = 12 ∧
    Nat.card {u : Aut (Gamma1 13) // IsModular u} = 12 ∧
    Finite (Aut (Gamma1 13)) ∧ Nat.card (Aut (Gamma1 13)) = 12 ∧
    (∀ u : Aut (Gamma1 13), IsModular u) ∧
    (∀ u : Aut (Gamma1 13), ∃ g : Subgroup.normalizer (projectiveGroup (Gamma1 13) :
        Set PSL(2, ℝ)), normalizerAut g = u ∧
      ∀ z : UpperHalfPlane, u (.ofQuotient (Quotient.mk'' z)) =
        .ofQuotient (Quotient.mk'' ((g : PSL(2, ℝ)) • z))) ∧
    Nat.card (FX13 ≃ₐ[ℂ] FX13) = 12 ∧
    (∀ σ : FX13 ≃ₐ[ℂ] FX13, ∃ u : Aut (Gamma1 13), IsModular u ∧
      Paper60.MeromorphicComparison.comapEquiv (X := X13) (Y := X13) u = σ) := by
  refine ⟨card_modularQuotient_Gamma1_13, card_modularAut_Gamma1_13, finite_aut_Gamma1_13,
    card_aut_Gamma1_13, isModular_of_Gamma1_13, fun u => ?_, card_fieldAut_X13,
    exists_modular_of_fieldAut⟩
  obtain ⟨g, rfl⟩ := isModular_of_Gamma1_13 u
  exact ⟨g, rfl, fun _ => rfl⟩

end Assembly

end Paper60.X13ModelWork.ModularAutomorphisms
