import Paper60.Congruence
import Paper60.ModularAutomorphisms

/-!
# Real special linear and projective normalizer quotients

For the intermediate congruence subgroup containing minus the identity, projectivizing
the real normalizer preserves the quotient that acts by modular automorphisms.
-/

namespace Paper60

private noncomputable def normalizerQuotientMapEquiv {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (hf : Function.Surjective f) (K : Subgroup G) (hker : f.ker ≤ K) :
    (Subgroup.normalizer (K : Set G) ⧸ K.subgroupOf (Subgroup.normalizer (K : Set G))) ≃*
      (Subgroup.normalizer (K.map f : Set G') ⧸
        (K.map f).subgroupOf (Subgroup.normalizer (K.map f : Set G'))) := by
  let L := Subgroup.normalizer (K : Set G)
  let L' := Subgroup.normalizer (K.map f : Set G')
  have hK : (K.map f).comap f = K := Subgroup.comap_map_eq_self hker
  have hL : L'.comap f = L := by
    change (Subgroup.normalizer (K.map f : Set G')).comap f =
      Subgroup.normalizer (K : Set G)
    rw [Subgroup.comap_normalizer_eq_of_surjective _ hf, hK]
  let r : L →* L' :=
    (f.comp L.subtype).codRestrict L' (fun x => by
      change (x : G) ∈ L'.comap f
      rw [hL]
      exact x.property)
  have hr : Function.Surjective r := by
    intro y
    obtain ⟨x, hx⟩ := hf (y : G')
    have hxL : x ∈ L'.comap f := by
      change f x ∈ L'
      exact hx ▸ y.property
    exact ⟨⟨x, hL ▸ hxL⟩, Subtype.ext hx⟩
  let q := QuotientGroup.mk' ((K.map f).subgroupOf L')
  let φ := q.comp r
  have hφ : φ.ker = K.subgroupOf L := by
    ext x
    change (QuotientGroup.mk (r x) : L' ⧸ (K.map f).subgroupOf L') = 1 ↔ (x : G) ∈ K
    rw [QuotientGroup.eq_one_iff]
    change (x : G) ∈ (K.map f).comap f ↔ (x : G) ∈ K
    rw [hK]
  exact (QuotientGroup.quotientMulEquivOfEq hφ.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ ((QuotientGroup.mk'_surjective _).comp hr))

namespace Analytic

open scoped MatrixGroups

/-- The quotient of the real special linear normalizer by the real congruence subgroup. -/
abbrev SLNormalizerQuotient (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :=
  Subgroup.normalizer (gammaDeltaReal N Δ : Set SL(2, ℝ)) ⧸
    (gammaDeltaReal N Δ).subgroupOf
      (Subgroup.normalizer (gammaDeltaReal N Δ : Set SL(2, ℝ)))

/-- Projectivizing identifies the real special linear normalizer quotient with the real
projective normalizer quotient. -/
noncomputable def slNormalizerQuotientEquiv (N : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (h : (-1 : (ZMod N)ˣ) ∈ Δ) :
    SLNormalizerQuotient N Δ ≃* ModularQuotient (gammaDelta N Δ) := by
  let Z := Subgroup.center SL(2, ℝ)
  let π := QuotientGroup.mk' Z
  have hker : π.ker ≤ gammaDeltaReal N Δ := by
    rw [QuotientGroup.ker_mk']
    intro g hg
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
    · exact (gammaDeltaReal N Δ).one_mem
    · exact neg_one_mem_gammaDeltaReal N Δ h
  have himage : (gammaDeltaReal N Δ).map π = projectiveGroup (gammaDelta N Δ) := by
    rw [gammaDeltaReal, Subgroup.map_map]
    rfl
  unfold ModularQuotient
  rw [← himage]
  exact normalizerQuotientMapEquiv π (QuotientGroup.mk'_surjective Z) _ hker

theorem card_modularQuotient_eq_card_slNormalizerQuotient (N : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (h : (-1 : (ZMod N)ˣ) ∈ Δ) :
    Nat.card (ModularQuotient (gammaDelta N Δ)) = Nat.card (SLNormalizerQuotient N Δ) :=
  Nat.card_congr (slNormalizerQuotientEquiv N Δ h).symm.toEquiv

/-- The number of modular automorphisms equals the relative index of the real congruence
subgroup in its special linear normalizer. -/
theorem card_modularAut_eq_real_normalizer_relIndex (N : ℕ) (Δ : Subgroup (ZMod N)ˣ)
    (h : (-1 : (ZMod N)ˣ) ∈ Δ) :
    Nat.card {u : Aut (gammaDelta N Δ) // IsModular u} =
      (gammaDeltaReal N Δ).relIndex (Subgroup.normalizer (gammaDeltaReal N Δ : Set SL(2, ℝ))) := by
  rw [card_modularAut, card_modularQuotient_eq_card_slNormalizerQuotient N Δ h]
  rfl

end Analytic

end Paper60
