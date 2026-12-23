import Paper60.ClaudeWork.DescentModular
import Paper60.IndependentWork.SmallGenus.Result
import NormalizerDelta.SanityD
import NormalizerDelta.Gamma1Count
import NormalizerDelta.Table1
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values

/-! # The two degree-two maps from X₁(24)

The cusp count for Γ₁ gives genus five. For either subgroup of Table 1 at
level 24 the projective index gives degree two. Riemann–Hurwitz then gives
an unramified cover as soon as the target has genus three.
-/

namespace Paper60.SectionEight.Central48Covers

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.RiemannSurface
open Paper60.Analytic Paper60.ClaudeWork.DescentModular
open NormalizerLean (pmOne)
open scoped MatrixGroups

local notation "H" => gammaDelta 24 (pmOne 24)

private theorem index_gamma0 : (Gamma0 24).index = 48 := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by decide, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_power_index 2 (by decide) 3 (by decide), Gamma0_prime_index 3 (by decide)]
  norm_num

private theorem projective_x1 : projectiveGroup (Gamma1 24) = projectiveGroup H := by
  have h : H = NormalizerLean.GammaDelta 24 (pmOne 24) := by
    ext g
    exact mem_gammaDelta_iff
  rw [h, NormalizerLean.GammaDelta_pmOne', projectiveGroup, projectiveGroup,
    Subgroup.map_sup, MonoidHom.map_zpowers, sl2zToPSL2R_neg, map_one,
    Subgroup.zpowers_one_eq_bot, sup_bot_eq]

/-- The compact analytic curve X₁(24) has genus five. -/
theorem genus_x1_24 : Analytic.genus H = 5 := by
  have h := IndependentWork.SmallGenus.genus_Gamma1_eq 24 (by decide)
  have hc : (∑ d ∈ (24 : ℕ).divisors, Nat.totient d * Nat.totient (24 / d)) = 48 :=
    by decide +kernel
  rw [index_gamma0, hc, show Nat.totient 24 = 8 by decide +kernel] at h
  have hg : Analytic.genus (Gamma1 24) = 5 :=
    (show ∀ g : ℕ, 24 * g + 6 * 48 = 24 + 8 * 48 → g = 5 by omega) _ h
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      let := d
      ∀ cw : FiniteCWType G.CompactifiedQuotient,
        let := cw
        RiemannSurface.genus G.CompactifiedQuotient = 5
  have hp : P (projectiveGroup (Gamma1 24)) := fun _ _ ↦ hg
  rw [projective_x1] at hp
  exact hp inferInstance (H).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

private theorem projective_index (D : Subgroup (ZMod 24)ˣ) (hD : (-1 : (ZMod 24)ˣ) ∈ D) :
    (projectiveGroup (gammaDelta 24 D)).relIndex psl2zToPSL2R.range = 48 * D.index := by
  have hcenter : (gammaDelta 24 D).withCenter = gammaDelta 24 D :=
    Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
      ((neg_one_mem_gammaDelta_iff 24 D).mpr hD))
  rw [Subgroup.relIndex_map_sl2zToPSL2R, hcenter, gammaDelta, Subgroup.index_map_subtype,
    D.index_comap_of_surjective (show Function.Surjective (gamma0UnitMap 24) from
      Gamma0Map_toHomUnits_surjective (N := 24)), index_gamma0, mul_comm]

/-- Every signed index-two diamond subgroup at this level gives a map of degree two. -/
theorem projective_relIndex {D : Subgroup (ZMod 24)ˣ} (hD : pmOne 24 ≤ D)
    (hi : D.index = 2) :
    (projectiveGroup H).relIndex (projectiveGroup (gammaDelta 24 D)) = 2 := by
  have h := Subgroup.relIndex_mul_relIndex (projectiveGroup H)
    (projectiveGroup (gammaDelta 24 D)) psl2zToPSL2R.range (projectiveGroup_mono hD)
    (gammaDelta 24 D).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hneg : (-1 : (ZMod 24)ˣ) ∈ pmOne 24 := Subgroup.mem_zpowers _
  rw [projective_index D (hD hneg), projective_index _ hneg, hi,
    NormalizerLean.index_pmOne (by decide : 3 ≤ 24), show Nat.totient 24 = 8 by decide +kernel] at h
  omega

theorem cover_of_genus {D : Subgroup (ZMod 24)ˣ} (hD : pmOne 24 ≤ D)
    (hi : D.index = 2) (hg : Analytic.genus (gammaDelta 24 D) = 3) :
    degree (forget hD) = 2 ∧ IsCoveringMap (forget hD) := by
  let := isFiniteRelIndex hD
  let := (H).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  constructor
  · rw [show (⇑(forget hD)) = Subgroup.compactifiedQuotientMap (projectiveGroup_mono hD) from rfl,
      Subgroup.degree_compactifiedQuotientMap]
    exact projective_relIndex hD hi
  have hRH := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    (projectiveGroup_mono hD) (gammaDelta 24 D).isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus H : ℤ) - 2 =
    ((projectiveGroup H).relIndex (projectiveGroup (gammaDelta 24 D)) : ℤ) *
      (2 * (Analytic.genus (gammaDelta 24 D) : ℤ) - 2) + ramificationDegree (forget hD) at hRH
  rw [projective_relIndex hD hi, genus_x1_24, hg] at hRH
  exact (forget hD).isCoveringMap_iff_ramificationDegree_eq_zero.mpr (by omega)

/-- The two signed subgroups from Table 1 at level 24, indexed by a generator up to sign. -/
abbrev D₅ : Subgroup (ZMod 24)ˣ := (NormalizerLean.Table1.entries 2).subgroup
abbrev D₇ : Subgroup (ZMod 24)ˣ := (NormalizerLean.Table1.entries 1).subgroup

theorem pmOne_le_delta24 : pmOne 24 ≤ D₅ :=
  le_trans le_sup_left (le_trans le_sup_left le_sup_left)

theorem pmOne_le_seven : pmOne 24 ≤ D₇ :=
  le_trans le_sup_left (le_trans le_sup_left le_sup_left)

theorem cover_24_of_genus (hg : Analytic.genus (gammaDelta 24 D₅) = 3) :
    degree (forget pmOne_le_delta24) = 2 ∧ IsCoveringMap (forget pmOne_le_delta24) :=
  cover_of_genus pmOne_le_delta24 (NormalizerLean.Table1.indices 2).1 hg

theorem cover_seven_of_genus (hg : Analytic.genus (gammaDelta 24 D₇) = 3) :
    degree (forget pmOne_le_seven) = 2 ∧ IsCoveringMap (forget pmOne_le_seven) :=
  cover_of_genus pmOne_le_seven (NormalizerLean.Table1.indices 1).1 hg

end Paper60.SectionEight.Central48Covers
