import Paper60.ClaudeWork.DescentCorollaries
import Paper60.IndependentWork.SmallGenus.Result
import Paper60.IndependentWork.GenusEnumeration.Result
import Paper60.X21HyperellipticWork.ModularCount
import Paper60.NextCountsWork.Level24B
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values

/-! Natural unramified covers of the compact analytic curves at the four remaining levels of
§8.1. The degree-two targets at levels 21 and 24 are the already classified intermediate
curves. The targets at levels 22 and 30 are the full diamond quotients. -/

namespace Paper60.SectionEight.X1Covers

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.RiemannSurface
open Paper60.Analytic Paper60.ClaudeWork.DescentCorollaries Paper60.ClaudeWork.DescentModular
open Paper60.IndependentWork.GenusEnumeration (withCenter_gammaDelta index_gammaDelta
  gamma0UnitMap_surjective maskSub mem_maskSub index_maskSub twelve_mul_genus_maskSub)
open scoped MatrixGroups

noncomputable section

abbrev X1Group (N : ℕ) := gammaDelta N (NormalizerLean.pmOne N)

theorem projectiveGroup_x1 (N : ℕ) :
    projectiveGroup (Gamma1 N) = projectiveGroup (X1Group N) := by
  have h : X1Group N = Gamma1 N ⊔ Subgroup.zpowers (-1) := by
    change gammaDelta N (NormalizerLean.pmOne N) = _
    rw [gammaDelta_eq_normalizerLean]
    exact NormalizerLean.GammaDelta_pmOne' N
  rw [h, projectiveGroup, projectiveGroup, Subgroup.map_sup, MonoidHom.map_zpowers]
  have hneg : sl2zToPSL2R (-1 : SL(2, ℤ)) = 1 := by rw [sl2zToPSL2R_neg, map_one]
  rw [hneg, Subgroup.zpowers_one_eq_bot, sup_bot_eq]

theorem genus_x1_eq (N : ℕ) [NeZero N] : Analytic.genus (X1Group N) = Analytic.genus (Gamma1 N) := by
  let P (G : Subgroup PSL(2, ℝ)) :=
    ∀ d : DiscreteTopology G,
      let := d
      ∀ cw : FiniteCWType G.CompactifiedQuotient,
        let := cw
        RiemannSurface.genus G.CompactifiedQuotient = Analytic.genus (Gamma1 N)
  have h : P (projectiveGroup (Gamma1 N)) := fun _ _ ↦ rfl
  rw [projectiveGroup_x1] at h
  exact h inferInstance (X1Group N).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

private theorem genus_gamma1_of_index (N : ℕ) [NeZero N] (g i c t : ℕ) (hN : 5 ≤ N)
    (hi : (Gamma0 N).index = i)
    (hc : (∑ d ∈ N.divisors, Nat.totient d * Nat.totient (N / d)) = c)
    (ht : N.totient = t) (h : 24 * g + 6 * c = 24 + t * i) :
    Analytic.genus (X1Group N) = g := by
  rw [genus_x1_eq]
  have hgenus := IndependentWork.SmallGenus.genus_Gamma1_eq N hN
  rw [hi, hc, ht] at hgenus
  omega

private theorem gamma0_index_21 : (Gamma0 21).index = 32 := by
  rw [show (21 : ℕ) = 3 * 7 by decide, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_index 3 (by decide), Gamma0_prime_index 7 (by decide)]

private theorem gamma0_index_22 : (Gamma0 22).index = 36 := by
  rw [show (22 : ℕ) = 2 * 11 by decide, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_index 2 (by decide), Gamma0_prime_index 11 (by decide)]

private theorem gamma0_index_30 : (Gamma0 30).index = 72 := by
  rw [show (30 : ℕ) = 2 * (3 * 5) by decide, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_index_mul_of_coprime (by decide : Nat.Coprime 3 5),
    Gamma0_prime_index 2 (by decide), Gamma0_prime_index 3 (by decide),
    Gamma0_prime_index 5 (by decide)]

theorem genus_x1_21 : Analytic.genus (X1Group 21) = 5 :=
  genus_gamma1_of_index 21 5 32 48 12 (by decide) gamma0_index_21
    (by decide +kernel) (by decide +kernel) (by decide)

theorem genus_x1_22 : Analytic.genus (X1Group 22) = 6 :=
  genus_gamma1_of_index 22 6 36 40 10 (by decide) gamma0_index_22
    (by decide +kernel) (by decide +kernel) (by decide)

theorem genus_x1_24 : Analytic.genus (X1Group 24) = 5 :=
  genus_gamma1_of_index 24 5 48 48 8 (by decide) L24Genus.gamma0_index
    (by decide +kernel) (by decide +kernel) (by decide)

theorem genus_x1_30 : Analytic.genus (X1Group 30) = 9 :=
  genus_gamma1_of_index 30 9 72 64 8 (by decide) gamma0_index_30
    (by decide +kernel) (by decide +kernel) (by decide)

private abbrev mask22 : Subgroup (ZMod 22)ˣ := maskSub 2794154 (by decide)
private abbrev mask24 : Subgroup (ZMod 24)ˣ := maskSub 8912930 (by decide)
private abbrev mask30 : Subgroup (ZMod 30)ˣ := maskSub 545925250 (by decide)

private theorem eq_top_of_index_one {G : Type*} [Group G] {D : Subgroup G}
    (h : D.index = 1) : D = ⊤ := Subgroup.index_eq_one.mp h

private theorem mask22_eq_top : mask22 = ⊤ := by
  apply eq_top_of_index_one
  rw [show mask22 = maskSub 2794154 (by decide) from rfl, index_maskSub]
  decide +kernel

private theorem mask30_eq_top : mask30 = ⊤ := by
  apply eq_top_of_index_one
  rw [show mask30 = maskSub 545925250 (by decide) from rfl, index_maskSub]
  decide +kernel

theorem genus_x0_22 : Analytic.genus (gammaDelta 22 ⊤) = 2 := by
  have h := twelve_mul_genus_maskSub (N := 22) 2794154 (by decide)
  change 12 * Analytic.genus (gammaDelta 22 mask22) + 0 + 0 + 24 = 48 at h
  rw [mask22_eq_top] at h
  omega

theorem genus_x0_30 : Analytic.genus (gammaDelta 30 ⊤) = 3 := by
  have h := twelve_mul_genus_maskSub (N := 30) 545925250 (by decide)
  change 12 * Analytic.genus (gammaDelta 30 mask30) + 0 + 0 + 48 = 84 at h
  rw [mask30_eq_top] at h
  omega

private theorem row_two_eq_mask24 : L24B.D24 = mask24 := by
  apply Subgroup.eq_of_index_dvd_index
  · change Subgroup.zpowers (-1) ⊔ Subgroup.zpowers (NormalizerLean.Table1.entries 2).unit₁ ⊔
      Subgroup.zpowers (NormalizerLean.Table1.entries 2).unit₂ ⊔
      Subgroup.zpowers (NormalizerLean.Table1.entries 2).unit₃ ≤ mask24
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
      apply Subgroup.zpowers_le.mpr <;>
      change (8912930 : ℕ).testBit ((_: (ZMod 24)ˣ) : ZMod 24).val = true <;> decide +kernel
  · rw [L24B.D24_index, show mask24 = maskSub 8912930 (by decide) from rfl, index_maskSub]
    decide +kernel

theorem genus_delta24 : Analytic.genus (gammaDelta 24 L24B.D24) = 3 := by
  have h := twelve_mul_genus_maskSub (N := 24) 8912930 (by decide)
  change 12 * Analytic.genus (gammaDelta 24 mask24) + 0 + 0 + 72 = 108 at h
  rw [row_two_eq_mask24]
  omega

/-- Relative index of signed congruence groups on the projective line equals their relative
index on diamond labels. The common index of `Γ₀(N)` cancels. -/
theorem projectiveRelIndex_x1 (N : ℕ) [NeZero N] (D : Subgroup (ZMod N)ˣ)
    (hD : NormalizerLean.pmOne N ≤ D) :
    (projectiveGroup (X1Group N)).relIndex (projectiveGroup (gammaDelta N D)) =
      (NormalizerLean.pmOne N).relIndex D := by
  have hpm : (-1 : (ZMod N)ˣ) ∈ NormalizerLean.pmOne N := Subgroup.mem_zpowers _
  have hx := (X1Group N).relIndex_map_sl2zToPSL2R
  have hq := (gammaDelta N D).relIndex_map_sl2zToPSL2R
  rw [withCenter_gammaDelta hpm, index_gammaDelta] at hx
  rw [withCenter_gammaDelta (hD hpm), index_gammaDelta] at hq
  have hm := Subgroup.relIndex_mul_relIndex (projectiveGroup (X1Group N))
    (projectiveGroup (gammaDelta N D)) psl2zToPSL2R.range (projectiveGroup_mono hD)
    (gammaDelta N D).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [hx, hq] at hm
  have hd := Subgroup.relIndex_mul_index hD
  rw [← hd, ← mul_assoc, mul_comm _ (Gamma0 N).index, mul_assoc] at hm
  have hΓ : 0 < (Gamma0 N).index :=
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hDpos : 0 < D.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  exact Nat.eq_of_mul_eq_mul_right hDpos (Nat.eq_of_mul_eq_mul_left hΓ hm)

theorem degree_x1_forget (N : ℕ) [NeZero N] (D : Subgroup (ZMod N)ˣ)
    (hD : NormalizerLean.pmOne N ≤ D) :
    degree (forget hD) = (NormalizerLean.pmOne N).relIndex D := by
  let := isFiniteRelIndex hD
  rw [show (⇑(forget hD)) = Subgroup.compactifiedQuotientMap (projectiveGroup_mono hD) from rfl,
    Subgroup.degree_compactifiedQuotientMap]
  exact projectiveRelIndex_x1 N D hD

/-- The genus and index of a natural map determine whether it is an unramified cover. -/
theorem x1_forget_isCoveringMap (N : ℕ) [NeZero N] (D : Subgroup (ZMod N)ˣ)
    (hD : NormalizerLean.pmOne N ≤ D)
    (h : 2 * (Analytic.genus (X1Group N) : ℤ) - 2 =
      ((NormalizerLean.pmOne N).relIndex D : ℤ) *
        (2 * (Analytic.genus (gammaDelta N D) : ℤ) - 2)) :
    IsCoveringMap (forget hD) := by
  let := isFiniteRelIndex hD
  let := (X1Group N).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have hRH := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    (projectiveGroup_mono hD) (gammaDelta N D).isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus (X1Group N) : ℤ) - 2 =
    ((projectiveGroup (X1Group N)).relIndex (projectiveGroup (gammaDelta N D)) : ℤ) *
      (2 * (Analytic.genus (gammaDelta N D) : ℤ) - 2) + ramificationDegree (forget hD) at hRH
  rw [projectiveRelIndex_x1 N D hD, h] at hRH
  exact (forget hD).isCoveringMap_iff_ramificationDegree_eq_zero.mpr (by omega)

theorem pmOne_le_delta21 : NormalizerLean.pmOne 21 ≤ X21HyperellipticWork.delta21 :=
  Subgroup.zpowers_le.mpr X21HyperellipticWork.neg_one_mem_delta21

theorem pmOne_le_delta24 : NormalizerLean.pmOne 24 ≤ L24B.D24 :=
  Subgroup.zpowers_le.mpr L24Genus.row2_neg_one

private theorem relIndex_21 : (NormalizerLean.pmOne 21).relIndex X21HyperellipticWork.delta21 = 2 := by
  have h := Subgroup.relIndex_mul_index pmOne_le_delta21
  rw [X21HyperellipticWork.index_delta21, NormalizerLean.index_pmOne (by decide : 3 ≤ 21)] at h
  have ht : Nat.totient 21 = 12 := by decide +kernel
  omega

private theorem relIndex_24 : (NormalizerLean.pmOne 24).relIndex L24B.D24 = 2 := by
  have h := Subgroup.relIndex_mul_index pmOne_le_delta24
  rw [L24B.D24_index, NormalizerLean.index_pmOne (by decide : 3 ≤ 24)] at h
  have ht : Nat.totient 24 = 8 := by decide +kernel
  omega

private theorem relIndex_22 : (NormalizerLean.pmOne 22).relIndex ⊤ = 5 := by
  rw [Subgroup.relIndex_top_right, NormalizerLean.index_pmOne (by decide : 3 ≤ 22)]
  decide +kernel

private theorem relIndex_30 : (NormalizerLean.pmOne 30).relIndex ⊤ = 4 := by
  rw [Subgroup.relIndex_top_right, NormalizerLean.index_pmOne (by decide : 3 ≤ 30)]
  decide +kernel

/-- The genus-five `X₁(21)` is an unramified double cover of the genus-three intermediate curve
whose hyperelliptic octic model is already identified. -/
theorem cover_21 : degree (forget pmOne_le_delta21) = 2 ∧ IsCoveringMap (forget pmOne_le_delta21) := by
  refine ⟨(degree_x1_forget _ _ _).trans relIndex_21, x1_forget_isCoveringMap _ _ _ ?_⟩
  rw [genus_x1_21, X21HyperellipticWork.genus_delta21, relIndex_21]
  norm_num

/-- The genus-six `X₁(22)` is an unramified degree-five cover of `X₀(22)`. -/
theorem cover_22 :
    degree (forget (le_top : NormalizerLean.pmOne 22 ≤ ⊤)) = 5 ∧
      IsCoveringMap (forget (le_top : NormalizerLean.pmOne 22 ≤ ⊤)) := by
  refine ⟨(degree_x1_forget _ _ _).trans relIndex_22, x1_forget_isCoveringMap _ _ _ ?_⟩
  rw [genus_x1_22, genus_x0_22, relIndex_22]
  norm_num

/-- The genus-five `X₁(24)` is an unramified double cover of `X_{\{±1,±5\}}(24)`. -/
theorem cover_24 : degree (forget pmOne_le_delta24) = 2 ∧ IsCoveringMap (forget pmOne_le_delta24) := by
  refine ⟨(degree_x1_forget _ _ _).trans relIndex_24, x1_forget_isCoveringMap _ _ _ ?_⟩
  rw [genus_x1_24, genus_delta24, relIndex_24]
  norm_num

/-- The genus-nine `X₁(30)` is an unramified degree-four cover of `X₀(30)`. -/
theorem cover_30 :
    degree (forget (le_top : NormalizerLean.pmOne 30 ≤ ⊤)) = 4 ∧
      IsCoveringMap (forget (le_top : NormalizerLean.pmOne 30 ≤ ⊤)) := by
  refine ⟨(degree_x1_forget _ _ _).trans relIndex_30, x1_forget_isCoveringMap _ _ _ ?_⟩
  rw [genus_x1_30, genus_x0_30, relIndex_30]
  norm_num

end

end Paper60.SectionEight.X1Covers

#print axioms Paper60.SectionEight.X1Covers.cover_21
#print axioms Paper60.SectionEight.X1Covers.cover_22
#print axioms Paper60.SectionEight.X1Covers.cover_24
#print axioms Paper60.SectionEight.X1Covers.cover_30
