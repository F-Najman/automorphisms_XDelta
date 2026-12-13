import Paper60.ClaudeWork.DescentCorollaries
import Paper60.X20ModelWork.Classification
import TauCeti.Geometry.Diffeomorphism.Group

/-!
# Corollary 1.2 on compact analytic curves at levels 13, 16, 18, and 20

The level-specific classifications give the full corollary at these four levels.
The same conclusion holds at every eligible level given the analytic classification.
-/

noncomputable section

open scoped MatrixGroups
open Paper60.Analytic Paper60.ClaudeWork.DescentCorollaries

namespace Paper60.ClaudeWork.CorollaryX1

abbrev X1Aut (N : ℕ) := Aut (gammaDelta N (NormalizerLean.pmOne N))

private theorem all_modular_at_20 : ∀ u : X1Aut 20, IsModular u :=
  (X20ModelWork.invariants_for_level (NormalizerLean.pmOne 20) (Subgroup.mem_zpowers _)
    (X20ModelWork.ModularCount.genus_pm20.symm ▸ (by decide : 2 ≤ 3))).2.2

private def x1ProjectiveNormalizer (N : ℕ) :
    NormalizerLean.NormG (NormalizerLean.pmGamma1R N) →*
      Subgroup.normalizer
        (projectiveGroup (gammaDelta N (NormalizerLean.pmOne N)) : Set PSL(2, ℝ)) :=
  (projSL.comp (NormalizerLean.NormG (NormalizerLean.pmGamma1R N)).subtype).codRestrict _
    (fun g => proj_mem_normalizer N _ g (by
      rw [gammaDeltaReal_eq_normalizerLean]
      exact g.property))

/-- The action of the real normalizer of `±Γ₁(N)` on the compact analytic `X₁(N)`. -/
def x1RealAction (N : ℕ) : NormalizerLean.NormG (NormalizerLean.pmGamma1R N) →* X1Aut N where
  toFun g := normalizerAut (x1ProjectiveNormalizer N g)
  map_one' := by
    change normalizerAut (x1ProjectiveNormalizer N 1) = 1
    rw [map_one]
    exact Subgroup.CompactifiedQuotient.conjBiholomorph_one _
  map_mul' a b := by
    let a' := x1ProjectiveNormalizer N a
    let b' := x1ProjectiveNormalizer N b
    change normalizerAut (x1ProjectiveNormalizer N (a * b)) =
      normalizerAut a' * normalizerAut b'
    rw [map_mul]
    apply Diffeomorph.ext
    intro x
    change _ = normalizerAut a' (normalizerAut b' x)
    have h := Subgroup.CompactifiedQuotient.conjBiholomorph_trans
      (Subgroup.conjAct_pointwise_smul_eq_self b'.property)
      (Subgroup.conjAct_pointwise_smul_eq_self a'.property)
    exact (congrArg (fun f : X1Aut N => f x) h).symm

/-- The diamond operators are the image of `Γ₀(N)` in the action on `X₁(N)`. -/
def x1Diamonds (N : ℕ) : Subgroup (X1Aut N) :=
  ((NormalizerLean.Gamma0R N).subgroupOf (NormalizerLean.NormG (NormalizerLean.pmGamma1R N))).map
    (x1RealAction N)

private theorem x1RealAction_surjective (N : ℕ)
    (hall : ∀ u : X1Aut N, IsModular u) : Function.Surjective (x1RealAction N) := by
  intro u
  obtain ⟨g, rfl⟩ := hall u
  obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℝ)) g.val
  have hs' := mem_normalizer_of_proj_mem N (NormalizerLean.pmOne N) (Subgroup.mem_zpowers _) s
    (hs ▸ g.property : projSL s ∈ _)
  rw [gammaDeltaReal_eq_normalizerLean] at hs'
  refine ⟨⟨s, hs'⟩, ?_⟩
  exact congrArg normalizerAut (Subtype.ext hs)

/-- The exact divisors indexing Atkin–Lehner operators at level `N`. -/
abbrev X1ExactDivisor (N : ℕ) := {Q : ℕ // Q ∣ N ∧ Nat.Coprime Q (N / Q)}

/-- A choice of real normalizing matrix representing the Atkin–Lehner operator
for each exact divisor of `N`. -/
abbrev X1AtkinLehnerSystem (N : ℕ) :=
  {w : X1ExactDivisor N → NormalizerLean.NormG (NormalizerLean.pmGamma1R N) //
    ∀ Q : X1ExactDivisor N, NormalizerLean.IsAtkinLehner N Q (w Q)}

/-- There is a system of Atkin–Lehner representatives at every positive level. -/
theorem exists_x1_atkinLehner_system (N : ℕ) [NeZero N] : Nonempty (X1AtkinLehnerSystem N) := by
  choose g hg using fun Q : X1ExactDivisor N =>
    NormalizerLean.exists_isAtkinLehner' Q.property.1 Q.property.2
  exact ⟨⟨fun Q => ⟨g Q, NormalizerLean.isAtkinLehner_mem_normG_pmGamma1R' Q.property.1 (hg Q)⟩,
    hg⟩⟩

/-- If every automorphism of `X₁(N)` is modular, the diamonds and any choice of
Atkin–Lehner operators generate its automorphism group for `N ≠ 4`. -/
theorem x1_generated_of_all_modular (N : ℕ) [NeZero N] (h4 : N ≠ 4)
    (hall : ∀ u : X1Aut N, IsModular u) (w : X1AtkinLehnerSystem N) :
    Subgroup.closure ((x1Diamonds N : Set (X1Aut N)) ∪
      Set.range ((x1RealAction N) ∘ w.val)) = ⊤ := by
  apply eq_top_iff.mpr
  intro u _
  obtain ⟨g, rfl⟩ := x1RealAction_surjective N hall u
  obtain ⟨Q, hQ, hc, hg⟩ := (NormalizerLean.normG_pmGamma1R' h4 g).mp g.property
  let q : X1ExactDivisor N := ⟨Q, hQ, hc⟩
  have hdiamond : x1RealAction N (g * (w.val q)⁻¹) ∈ x1Diamonds N :=
    ⟨_, NormalizerLean.isAtkinLehner_mul_inv_mem' hQ hg (w.property q), rfl⟩
  have hm := Subgroup.mul_mem _
    (Subgroup.subset_closure (Set.mem_union_left _ hdiamond))
    (Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_range_self q :
      x1RealAction N (w.val q) ∈ Set.range ((x1RealAction N) ∘ w.val))))
  simpa only [Function.comp_apply, ← map_mul, inv_mul_cancel_right] using hm

/-- The diamond subgroup is normal whenever every automorphism of `X₁(N)` is modular. -/
theorem x1_diamonds_normal_of_all_modular (N : ℕ) [NeZero N]
    (hall : ∀ u : X1Aut N, IsModular u) : (x1Diamonds N).Normal := by
  have h : ((NormalizerLean.Gamma0R N).subgroupOf
      (NormalizerLean.NormG (NormalizerLean.pmGamma1R N))).Normal := ⟨fun n hn g =>
    (Subgroup.mem_normalizer_iff.mp
      (NormalizerLean.normG_pmGamma1R_le_Norm0 N g.property) n).mp hn⟩
  exact h.map _ (x1RealAction_surjective N hall)

/-- The conclusions of Corollary 1.2 for the compact complex-analytic `X₁(N)`. -/
structure X1AutomorphismConclusion (N : ℕ) [NeZero N] : Prop where
  card_aut : Nat.card (X1Aut N) = 2 ^ N.primeFactors.card * (Nat.totient N / 2)
  modular_descends : ∀ u : X1Aut N, IsModular u ∧
    ∃ v : Aut (gammaDelta N ⊤), IsModular v ∧
      ∀ x, DescentModular.forget le_top (u x) = v (DescentModular.forget le_top x)
  diamonds_normal : (x1Diamonds N).Normal
  atkinLehner_exists : Nonempty (X1AtkinLehnerSystem N)
  generated : ∀ w : X1AtkinLehnerSystem N,
    Subgroup.closure ((x1Diamonds N : Set (X1Aut N)) ∪
      Set.range ((x1RealAction N) ∘ w.val)) = ⊤

private theorem x1AutomorphismConclusion_of_count_and_modularity (N : ℕ) [NeZero N]
    (h4 : N ≠ 4) (hall : ∀ u : X1Aut N, IsModular u)
    (hcard : Nat.card (X1Aut N) = 2 ^ N.primeFactors.card * (Nat.totient N / 2)) :
    X1AutomorphismConclusion N where
  card_aut := hcard
  modular_descends u :=
    ⟨hall u, exists_modular_descent le_top (projective_normalizer_pmOne_le_top N) u (hall u)⟩
  diamonds_normal := x1_diamonds_normal_of_all_modular N hall
  atkinLehner_exists := exists_x1_atkinLehner_system N
  generated := x1_generated_of_all_modular N h4 hall

/-- Corollary 1.2 on compact analytic curves at any eligible level, given the
analytic classification of Theorem 1.1. -/
theorem corollary_1_2_full (classification : AnalyticClassification) (N : ℕ) [NeZero N]
    (h3 : 3 ≤ N) (h4 : N ≠ 4) (hg : 2 ≤ genus (gammaDelta N (NormalizerLean.pmOne N))) :
    X1AutomorphismConclusion N := by
  obtain ⟨hall, hcard⟩ := corollary_1_2 classification N h3 h4 hg
  exact x1AutomorphismConclusion_of_count_and_modularity N h4 hall hcard

/-- Corollary 1.2 for the four levels whose analytic classifications are proved here. -/
theorem corollary_1_2_small (N : ℕ) [NeZero N] (hN : N ∈ ({13, 16, 18, 20} : Finset ℕ)) :
    X1AutomorphismConclusion N := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  have hall : ∀ u : X1Aut N, IsModular u := by
    rcases hN with rfl | rfl | rfl | rfl
    · exact corollary_1_2_at_13'.1
    · exact corollary_1_2_at_16'.1
    · exact corollary_1_2_at_18'.1
    · exact all_modular_at_20
  apply x1AutomorphismConclusion_of_count_and_modularity N (by omega) hall
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  exact card_modularAut_X1 N (by omega) (by omega)

/-- At level 20 the diamonds and any choice of Atkin–Lehner operators generate
the full automorphism group of the compact analytic curve. -/
theorem x1_generated_at_20
    (w : X1ExactDivisor 20 → NormalizerLean.NormG (NormalizerLean.pmGamma1R 20))
    (hw : ∀ Q : X1ExactDivisor 20, NormalizerLean.IsAtkinLehner 20 Q (w Q)) :
    Subgroup.closure ((x1Diamonds 20 : Set (X1Aut 20)) ∪
      Set.range ((x1RealAction 20) ∘ w)) = ⊤ :=
  x1_generated_of_all_modular 20 (by decide) all_modular_at_20 ⟨w, hw⟩

/-- At level 20 the diamonds form a normal subgroup of the full automorphism group. -/
theorem x1_diamonds_normal_at_20 : (x1Diamonds 20).Normal :=
  x1_diamonds_normal_of_all_modular 20 all_modular_at_20

/-- Corollary 1.2 at level 20, with the exact count of 16 automorphisms. -/
theorem corollary_1_2_at_20 :
    Nat.card (X1Aut 20) = 16 ∧ X1AutomorphismConclusion 20 := by
  have h := corollary_1_2_small 20 (by decide)
  exact ⟨h.card_aut.trans (by decide +kernel), h⟩

end Paper60.ClaudeWork.CorollaryX1
