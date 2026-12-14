import Paper60.ClaudeWork.DescentModular
import Paper60.IndependentWork.SmallGenus.Result
import NormalizerDelta.SanityD
import NormalizerDelta.Gamma1Count
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values

/-! The unramified diamond covers of the compact analytic curves at levels 22 and 30.
The congruence subgroup genus formulas and the relative projective indices determine
the ramification degrees by Riemann–Hurwitz. -/

namespace Paper60.SectionEight.DiamondCovers

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.RiemannSurface
open Paper60.Analytic Paper60.ClaudeWork.DescentModular
open NormalizerLean (pmOne)
open scoped MatrixGroups

private theorem projective_x1 (N : ℕ) :
    projectiveGroup (Gamma1 N) = projectiveGroup (gammaDelta N (pmOne N)) := by
  have h : gammaDelta N (pmOne N) = NormalizerLean.GammaDelta N (pmOne N) := by
    ext g
    exact mem_gammaDelta_iff
  rw [h, NormalizerLean.GammaDelta_pmOne', projectiveGroup, projectiveGroup,
    Subgroup.map_sup, MonoidHom.map_zpowers, sl2zToPSL2R_neg, map_one,
    Subgroup.zpowers_one_eq_bot, sup_bot_eq]

private theorem genus_x1_eq (N : ℕ) [NeZero N] :
    Analytic.genus (gammaDelta N (pmOne N)) = Analytic.genus (Gamma1 N) := by
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      let := d
      ∀ cw : FiniteCWType G.CompactifiedQuotient,
        let := cw
        RiemannSurface.genus G.CompactifiedQuotient = Analytic.genus (Gamma1 N)
  have h : P (projectiveGroup (Gamma1 N)) := fun _ _ ↦ rfl
  rw [projective_x1] at h
  exact h inferInstance (gammaDelta N (pmOne N)).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

private theorem index_gamma0_22 : (Gamma0 22).index = 36 := by
  rw [show (22 : ℕ) = 2 * 11 by decide, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_index 2 (by decide), Gamma0_prime_index 11 (by decide)]

private theorem index_gamma0_30 : (Gamma0 30).index = 72 := by
  rw [show (30 : ℕ) = 2 * (3 * 5) by decide, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_index_mul_of_coprime (by decide : Nat.Coprime 3 5),
    Gamma0_prime_index 2 (by decide), Gamma0_prime_index 3 (by decide),
    Gamma0_prime_index 5 (by decide)]

private theorem genus_x1_of_counts (N : ℕ) [NeZero N] (g i c t : ℕ) (hN : 5 ≤ N)
    (hi : (Gamma0 N).index = i)
    (hc : (∑ d ∈ N.divisors, Nat.totient d * Nat.totient (N / d)) = c)
    (ht : N.totient = t) (h : 24 * g + 6 * c = 24 + t * i) :
    Analytic.genus (gammaDelta N (pmOne N)) = g := by
  rw [genus_x1_eq]
  have hgenus := IndependentWork.SmallGenus.genus_Gamma1_eq N hN
  rw [hi, hc, ht] at hgenus
  omega

/-- The compact analytic curve X₁(22) has genus six. -/
theorem genus_x1_22 : Analytic.genus (gammaDelta 22 (pmOne 22)) = 6 :=
  genus_x1_of_counts 22 6 36 40 10 (by decide) index_gamma0_22
    (by decide +kernel) (by decide +kernel) (by decide)

/-- The compact analytic curve X₁(30) has genus nine. -/
theorem genus_x1_30 : Analytic.genus (gammaDelta 30 (pmOne 30)) = 9 :=
  genus_x1_of_counts 30 9 72 64 8 (by decide) index_gamma0_30
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem gammaDelta_top_eq (N : ℕ) : gammaDelta N ⊤ = Gamma0 N := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

private theorem genus_x0_of_counts (N : ℕ) [NeZero N] (g i c : ℕ)
    (hi : (Gamma0 N).index = i)
    (h₂ : Nat.card {x : ZMod N // x ^ 2 + 1 = 0} = 0)
    (h₃ : Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} = 0)
    (hc : (∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d))) = c)
    (h : 12 * g + 6 * c = 12 + i) :
    Analytic.genus (gammaDelta N ⊤) = g := by
  suffices hh : ∀ (H : Subgroup SL(2, ℤ)) [H.FiniteIndex], H = Gamma0 N → Analytic.genus H = g
  · exact hh _ (gammaDelta_top_eq N)
  intro H _ hH
  subst hH
  have heq := twelve_mul_genus_compactifiedQuotient_Gamma0_add N
  change 12 * Analytic.genus (Gamma0 N) + _ + _ + _ = _ at heq
  rw [h₂, h₃, hc, hi] at heq
  omega

/-- The compact analytic curve X₀(22) has genus two. -/
theorem genus_x0_22 : Analytic.genus (gammaDelta 22 ⊤) = 2 :=
  genus_x0_of_counts 22 2 36 4 index_gamma0_22
    (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by decide +kernel) (by decide)

/-- The compact analytic curve X₀(30) has genus three. -/
theorem genus_x0_30 : Analytic.genus (gammaDelta 30 ⊤) = 3 :=
  genus_x0_of_counts 30 3 72 8 index_gamma0_30
    (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by decide +kernel) (by decide)

private theorem projective_index (N : ℕ) [NeZero N] (D : Subgroup (ZMod N)ˣ)
    (hD : (-1 : (ZMod N)ˣ) ∈ D) :
    (projectiveGroup (gammaDelta N D)).relIndex psl2zToPSL2R.range = D.index * (Gamma0 N).index := by
  have hcenter : (gammaDelta N D).withCenter = gammaDelta N D :=
    Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
      ((neg_one_mem_gammaDelta_iff N D).mpr hD))
  rw [Subgroup.relIndex_map_sl2zToPSL2R, hcenter, gammaDelta, Subgroup.index_map_subtype,
    D.index_comap_of_surjective (show Function.Surjective (gamma0UnitMap N) from
      Gamma0Map_toHomUnits_surjective (N := N))]

private theorem projective_relIndex_x0 (N : ℕ) [NeZero N] :
    (projectiveGroup (gammaDelta N (pmOne N))).relIndex
      (projectiveGroup (gammaDelta N ⊤)) = (pmOne N).index := by
  have h := Subgroup.relIndex_mul_relIndex (projectiveGroup (gammaDelta N (pmOne N)))
    (projectiveGroup (gammaDelta N ⊤)) psl2zToPSL2R.range (projectiveGroup_mono le_top)
    (gammaDelta N ⊤).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hneg : (-1 : (ZMod N)ˣ) ∈ pmOne N := Subgroup.mem_zpowers _
  rw [projective_index N ⊤ (by simp), Subgroup.index_top, one_mul, projective_index N _ hneg] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) h

private theorem cover_x0 (N : ℕ) [NeZero N] (g₁ g₀ d : ℕ)
    (h₁ : Analytic.genus (gammaDelta N (pmOne N)) = g₁)
    (h₀ : Analytic.genus (gammaDelta N ⊤) = g₀)
    (hd : (pmOne N).index = d)
    (h : 2 * (g₁ : ℤ) - 2 = (d : ℤ) * (2 * (g₀ : ℤ) - 2)) :
    degree (forget (le_top : pmOne N ≤ ⊤)) = d ∧
      IsCoveringMap (forget (le_top : pmOne N ≤ ⊤)) := by
  have hle : pmOne N ≤ ⊤ := le_top
  let := isFiniteRelIndex hle
  let := (gammaDelta N (pmOne N)).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  constructor
  · rw [show (⇑(forget hle)) = Subgroup.compactifiedQuotientMap (projectiveGroup_mono hle) from rfl,
      Subgroup.degree_compactifiedQuotientMap]
    exact (projective_relIndex_x0 N).trans hd
  have hRH := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    (projectiveGroup_mono hle) (gammaDelta N ⊤).isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus (gammaDelta N (pmOne N)) : ℤ) - 2 =
    ((projectiveGroup (gammaDelta N (pmOne N))).relIndex (projectiveGroup (gammaDelta N ⊤)) : ℤ) *
      (2 * (Analytic.genus (gammaDelta N ⊤) : ℤ) - 2) + ramificationDegree (forget hle) at hRH
  rw [projective_relIndex_x0, h₁, h₀, hd, h] at hRH
  exact (forget hle).isCoveringMap_iff_ramificationDegree_eq_zero.mpr (by omega)

/-- The genus-six X₁(22) is an unramified degree-five cover of X₀(22). -/
theorem cover_22 :
    degree (forget (le_top : pmOne 22 ≤ ⊤)) = 5 ∧
      IsCoveringMap (forget (le_top : pmOne 22 ≤ ⊤)) :=
  cover_x0 22 6 2 5 genus_x1_22 genus_x0_22
    (by rw [NormalizerLean.index_pmOne (by decide : 3 ≤ 22)]; decide +kernel) (by decide)

/-- The genus-nine X₁(30) is an unramified degree-four cover of X₀(30). -/
theorem cover_30 :
    degree (forget (le_top : pmOne 30 ≤ ⊤)) = 4 ∧
      IsCoveringMap (forget (le_top : pmOne 30 ≤ ⊤)) :=
  cover_x0 30 9 3 4 genus_x1_30 genus_x0_30
    (by rw [NormalizerLean.index_pmOne (by decide : 3 ≤ 30)]; decide +kernel) (by decide)

end Paper60.SectionEight.DiamondCovers
