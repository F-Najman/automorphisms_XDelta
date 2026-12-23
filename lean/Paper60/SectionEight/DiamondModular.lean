import Paper60.SectionEight.DiamondNormalizer
import Paper60.ClaudeWork.CorollaryX1
import NormalizerDelta.SIota

/-! # Modular automorphisms along X₁(N) → X₀(N)

When neither 4 nor 9 divides N, the projective normalizers coincide. The same
projective matrix therefore induces compatible automorphisms on the two
compact analytic curves, in either direction.
-/

noncomputable section

namespace Paper60.SectionEight.DiamondModular

open TauCeti TauCeti.RiemannSurface
open Analytic ClaudeWork.DescentModular
open NormalizerLean (pmOne)
open scoped MatrixGroups

variable {N : ℕ} [NeZero N]

private abbrev projSL := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

omit [NeZero N] in
private theorem comap_normalizer {D : Subgroup (ZMod N)ˣ} (hD : (-1 : (ZMod N)ˣ) ∈ D) :
    (Subgroup.normalizer (projectiveGroup (gammaDelta N D) : Set PSL(2, ℝ))).comap projSL =
      Subgroup.normalizer (gammaDeltaReal N D : Set SL(2, ℝ)) := by
  have hker : projSL.ker ≤ gammaDeltaReal N D := by
    rw [QuotientGroup.ker_mk']
    intro g hg
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
    · exact Subgroup.one_mem _
    · exact neg_one_mem_gammaDeltaReal N D hD
  have himage : (gammaDeltaReal N D).map projSL = projectiveGroup (gammaDelta N D) := by
    rw [gammaDeltaReal, Subgroup.map_map]
    rfl
  rw [← himage, Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    Subgroup.comap_map_eq_self hker]

/-- Every element of the normalizer of Γ₀(N) is Atkin–Lehner at these levels,
so it also normalizes the signed Γ₁(N). The other inclusion holds at all levels. -/
theorem projective_normalizer_eq (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N) :
    Subgroup.normalizer (projectiveGroup (gammaDelta N (pmOne N)) : Set PSL(2, ℝ)) =
      Subgroup.normalizer (projectiveGroup (gammaDelta N ⊤) : Set PSL(2, ℝ)) := by
  apply Subgroup.comap_injective (QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℝ)))
  have htop : gammaDeltaReal N ⊤ = NormalizerLean.Gamma0R N := by
    rw [gammaDeltaReal, gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
    rfl
  rw [comap_normalizer (D := pmOne N) (Subgroup.mem_zpowers _),
    comap_normalizer (D := ⊤) (by simp), htop, gammaDeltaReal_eq_normalizerLean]
  refine le_antisymm (NormalizerLean.normG_pmGamma1R_le_Norm0 N) ?_
  intro g hg
  obtain ⟨Q, hQ, hAL⟩ := NormalizerLean.isAtkinLehner_of_mem_Norm0 h4 h9 hg
  exact NormalizerLean.isAtkinLehner_mem_normG_pmGamma1R' hQ hAL

private theorem compatible {g : PSL(2, ℝ)}
    (h₁ : g ∈ Subgroup.normalizer (projectiveGroup (gammaDelta N (pmOne N)) : Set PSL(2, ℝ)))
    (h₀ : g ∈ Subgroup.normalizer (projectiveGroup (gammaDelta N ⊤) : Set PSL(2, ℝ)))
    (x : Curve (gammaDelta N (pmOne N))) :
    forget le_top (normalizerAut ⟨g, h₁⟩ x) = normalizerAut ⟨g, h₀⟩ (forget le_top x) :=
  Subgroup.compactifiedQuotientMap_compactifiedQuotientConj _ _
    (projectiveGroup_mono le_top) (projectiveGroup_mono le_top) x

theorem descends (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N)
    (u : Aut (gammaDelta N (pmOne N))) (hu : IsModular u) :
    ∃ v : Aut (gammaDelta N ⊤), IsModular v ∧
      ∀ x, forget le_top (u x) = v (forget le_top x) := by
  obtain ⟨g, rfl⟩ := hu
  have h₀ := (projective_normalizer_eq h4 h9).le g.property
  exact ⟨_, normalizerAut_isModular _, compatible g.property h₀⟩

theorem modular_mem_norm (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N)
    (u : Aut (gammaDelta N (pmOne N))) (hu : IsModular u) :
    u ∈ DiamondDeck.norm (le_top : pmOne N ≤ ⊤) := by
  obtain ⟨v, _, h⟩ := descends h4 h9 u hu
  exact DiamondDeck.mem_norm_of_descends le_top u v h

/-- Each modular automorphism of X₀(N) has a modular lift to X₁(N). -/
theorem lift (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N)
    (v : Aut (gammaDelta N ⊤)) (hv : IsModular v) :
    ∃ u : Aut (gammaDelta N (pmOne N)), IsModular u ∧
      ∀ x, forget le_top (u x) = v (forget le_top x) := by
  obtain ⟨g, rfl⟩ := hv
  have h₁ := (projective_normalizer_eq h4 h9).ge g.property
  exact ⟨_, normalizerAut_isModular _, compatible h₁ g.property⟩

open DiamondDeck Yang37.Descent

/-- A deck transformation is modular since it descends to the identity.
Its matrix acts trivially on X₀(N), so it represents a diamond. This argument
also works when the forgetful map is ramified. -/
theorem ofClass_surjective (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N) :
    Function.Surjective (ofClass (le_top : pmOne N ≤ ⊤)) := by
  rintro ⟨u, hu⟩
  have h1 : normalizerAut (H := gammaDelta N ⊤) 1 = 1 :=
    Subgroup.CompactifiedQuotient.conjBiholomorph_one _
  have hmod : IsModular u :=
    (isModular_iff_of_descends (Subgroup.mem_zpowers _) le_top u 1 hu).mpr ⟨1, h1⟩
  obtain ⟨g, rfl⟩ := hmod
  have h₀ := (projective_normalizer_eq h4 h9).le g.property
  have heq : normalizerAut (H := gammaDelta N ⊤) ⟨g, h₀⟩ = 1 := by
    apply Diffeomorph.ext
    intro x
    obtain ⟨y, rfl⟩ := forget_surjective (le_top : pmOne N ≤ ⊤) x
    exact (compatible g.property h₀ y).symm.trans (hu y)
  rw [← h1, normalizerAut_eq_iff, QuotientGroup.mk_one] at heq
  have hg := (QuotientGroup.eq_one_iff _).mp heq
  let γ : Γ (⊤ : Subgroup (ZMod N)ˣ) := ⟨g, hg⟩
  let q : Classes (pmOne N) ⊤ := QuotientGroup.mk γ
  refine ⟨q, Subtype.ext ?_⟩
  apply (normalizerAut_eq_iff (gammaDelta N (pmOne N))).mpr
  rw [QuotientGroup.eq]
  have hq : (QuotientGroup.mk q.out : Classes (pmOne N) ⊤) = QuotientGroup.mk γ :=
    Quotient.out_eq q
  rw [QuotientGroup.eq] at hq
  exact hq

/-- Composing any chosen lift with the deck transformations parametrizes
all lifts, without any condition on the ramification. -/
def liftsEquiv {D E : Subgroup (ZMod N)ˣ} (h : D ≤ E)
    (u : Aut (gammaDelta N D)) (v : Aut (gammaDelta N E))
    (hu : ∀ x, forget h (u x) = v (forget h x)) :
    group h ≃ {w : Aut (gammaDelta N D) // ∀ x, forget h (w x) = v (forget h x)} := by
  apply Equiv.subtypeEquiv (Equiv.mulLeft u)
  intro d
  change (∀ x, forget h (d x) = forget h x) ↔ ∀ x, forget h (u (d x)) = v (forget h x)
  apply forall_congr'
  intro x
  rw [hu]
  exact v.injective.eq_iff.symm

/-- Every modular base automorphism has precisely as many distinct analytic
lifts as the degree of the map X₁(N) → X₀(N). -/
theorem card_lifts (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N)
    (v : Aut (gammaDelta N ⊤)) (hv : IsModular v) :
    Nat.card {u : Aut (gammaDelta N (pmOne N)) //
      ∀ x, forget le_top (u x) = v (forget le_top x)} =
        degree (forget (le_top : pmOne N ≤ ⊤)) := by
  obtain ⟨u, _, hu⟩ := lift h4 h9 v hv
  let e := Equiv.ofBijective _ ⟨ofClass_injective le_top, ofClass_surjective h4 h9⟩
  exact (Nat.card_congr (e.trans (liftsEquiv le_top u v hu)).symm).trans (card_classes le_top)

end Paper60.SectionEight.DiamondModular
