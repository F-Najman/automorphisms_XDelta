import Paper60.SectionEight.X1Covers
import Paper60.ClaudeWork.CorollaryX1Small
import Paper60.X21HyperellipticWork.Classification
import TauCeti.Analysis.Complex.RiemannSurface.Descent

/-! The automorphisms preserving the two intermediate double covers of §8.1. -/

namespace Paper60.SectionEight.X1Descent

open Matrix.SpecialLinearGroup TauCeti TauCeti.RiemannSurface
open Paper60.Analytic Paper60.ClaudeWork.DescentCorollaries Paper60.ClaudeWork.DescentModular
open Paper60.ClaudeWork.CorollaryX1 Paper60.SectionEight.X1Covers
open NormalizerLean (pmOne)
open scoped Manifold MatrixGroups

noncomputable section

/-- An automorphism descends when it is compatible with a biholomorphism of the target of the
natural holomorphic map. -/
def Descends {N : ℕ} [NeZero N] {D : Subgroup (ZMod N)ˣ} (hD : pmOne N ≤ D)
    (u : X1Aut N) : Prop :=
  ∃ v : Aut (gammaDelta N D), ∀ x, forget hD (u x) = v (forget hD x)

/-- If every unit in `D` squares to one, each partial inversion fixes `D` pointwise. Thus the
normalizer of the signed `Γ₁` also normalizes the intermediate group. -/
theorem normalizer_x1_le (N : ℕ) [NeZero N] (h4 : N ≠ 4) (D : Subgroup (ZMod N)ˣ)
    (hD : ∀ u ∈ D, u ^ 2 = 1) :
    Subgroup.normalizer (projectiveGroup (X1Group N) : Set PSL(2, ℝ)) ≤
      Subgroup.normalizer (projectiveGroup (gammaDelta N D) : Set PSL(2, ℝ)) := by
  intro g hg
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℝ)) g
  have hs := mem_normalizer_of_proj_mem N (pmOne N) (Subgroup.mem_zpowers _) s hg
  rw [gammaDeltaReal_eq_normalizerLean] at hs
  obtain ⟨Q, hQ, hcop, hAL⟩ := (NormalizerLean.normG_pmGamma1R' h4 s).mp hs
  apply proj_mem_normalizer
  rw [gammaDeltaReal_eq_normalizerLean]
  apply (NormalizerLean.al_mem_normG_iff hQ hcop hAL D).mpr
  have hiota (u : (ZMod N)ˣ) (hu : u ∈ D) : NormalizerLean.IsIota N Q u u := by
    refine ⟨?_, rfl⟩
    have hu' := congrArg (fun w : (ZMod N)ˣ => (w : ZMod N)) (hD u hu)
    have hmul : (u : ZMod N) * (u : ZMod N) = 1 := by
      simpa only [pow_two, Units.val_mul, Units.val_one] using hu'
    change ZMod.castHom hQ (ZMod Q) (u : ZMod N) * ZMod.castHom hQ (ZMod Q) (u : ZMod N) = 1
    rw [← map_mul, hmul, map_one]
  intro u
  constructor
  · intro hu
    exact ⟨u, hu, hiota u hu⟩
  · rintro ⟨d, hd, hdu⟩
    rw [← NormalizerLean.isIota_unique hQ hcop (hiota d hd) hdu]
    exact hd

private theorem delta21_sq (u : (ZMod 21)ˣ) (hu : u ∈ X21HyperellipticWork.delta21) :
    u ^ 2 = 1 := by
  let S : Subgroup (ZMod 21)ˣ := (powMonoidHom 2).ker
  have h : X21HyperellipticWork.delta21 ≤ S := by
    apply sup_le <;> apply Subgroup.zpowers_le.mpr <;> change _ ^ 2 = (1 : (ZMod 21)ˣ) <;>
      decide +kernel
  exact h hu

private theorem delta24_sq (u : (ZMod 24)ˣ) (_ : u ∈ L24B.D24) : u ^ 2 = 1 := by
  have h : ∀ v : (ZMod 24)ˣ, v ^ 2 = 1 := by decide +kernel
  exact h u

theorem isModular_iff_descends_21 (u : X1Aut 21) :
    IsModular u ↔ Descends pmOne_le_delta21 u := by
  constructor
  · intro hu
    obtain ⟨v, _, h⟩ := exists_modular_descent pmOne_le_delta21
      (normalizer_x1_le 21 (by decide) _ delta21_sq) u hu
    exact ⟨v, h⟩
  · rintro ⟨v, hv⟩
    exact (isModular_iff_of_descends (Subgroup.mem_zpowers _) pmOne_le_delta21 u v hv).mpr
      (X21HyperellipticWork.Classification.isModular v)

theorem isModular_iff_descends_24 (u : X1Aut 24) :
    IsModular u ↔ Descends pmOne_le_delta24 u := by
  constructor
  · intro hu
    obtain ⟨v, _, h⟩ := exists_modular_descent pmOne_le_delta24
      (normalizer_x1_le 24 (by decide) _ delta24_sq) u hu
    exact ⟨v, h⟩
  · rintro ⟨v, hv⟩
    exact (isModular_iff_of_descends (Subgroup.mem_zpowers _) pmOne_le_delta24 u v hv).mpr
      (table1_row2_full_aut.2 v)

/-- Exactly 24 automorphisms of `X₁(21)` descend to its genus-three intermediate curve. -/
theorem card_descends_21 : Nat.card {u : X1Aut 21 // Descends pmOne_le_delta21 u} = 24 := by
  rw [← Nat.card_congr (Equiv.subtypeEquivRight isModular_iff_descends_21),
    card_modularAut_X1 21 (by decide) (by decide)]
  decide +kernel

/-- Exactly 16 automorphisms of `X₁(24)` descend to its genus-three intermediate curve. -/
theorem card_descends_24 : Nat.card {u : X1Aut 24 // Descends pmOne_le_delta24 u} = 16 := by
  rw [← Nat.card_congr (Equiv.subtypeEquivRight isModular_iff_descends_24),
    card_modularAut_X1 24 (by decide) (by decide)]
  decide +kernel

private theorem exists_deck_ne_one {N : ℕ} [NeZero N] {D : Subgroup (ZMod N)ˣ}
    (hD : pmOne N ≤ D) (hdegree : degree (forget hD) = 2) :
    ∃ d : X1Aut N, d ≠ 1 ∧ ∀ x, forget hD (d x) = forget hD x := by
  let G := projectiveGroup (gammaDelta N D)
  let H := projectiveGroup (X1Group N)
  have hGH : ¬ G ≤ H := by
    intro h
    have := (Subgroup.relIndex_eq_one (H := H) (K := G)).mpr h
    rw [projectiveRelIndex_x1 N D hD, ← degree_x1_forget N D hD, hdegree] at this
    norm_num at this
  have hex : ∃ g, g ∈ G ∧ g ∉ H := by
    by_contra! h
    exact hGH (fun g hg => h g hg)
  obtain ⟨g, hg, hgH⟩ := hex
  have hn : g ∈ Subgroup.normalizer (H : Set PSL(2, ℝ)) :=
    Level37.map_le_normalizer N (pmOne N)
      (Subgroup.map_mono (gammaDelta_le_gamma0 N D) hg)
  let w : Subgroup.normalizer (H : Set PSL(2, ℝ)) := ⟨g, hn⟩
  refine ⟨normalizerAut w, ?_, ?_⟩
  · intro he
    have h1 : normalizerAut (H := X1Group N) 1 = 1 :=
      Subgroup.CompactifiedQuotient.conjBiholomorph_one _
    rw [← h1] at he
    have h := (normalizerAut_eq_iff (X1Group N)).mp he
    rw [QuotientGroup.mk_one] at h
    exact hgH ((QuotientGroup.eq_one_iff w).mp h)
  · intro x
    have hw := normalizerAut_descends hD w (Subgroup.le_normalizer hg) x
    exact hw.trans (congrFun (Subgroup.compactifiedQuotientConj_of_mem hg
      (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hg))) _)

/-- The nontrivial deck transformation of an unramified double cover by `X₁(N)`
interchanges the two points in each fibre. An automorphism descends exactly when
it commutes with this involution. -/
theorem exists_deck_involution {N : ℕ} [NeZero N] {D : Subgroup (ZMod N)ˣ}
    (hD : pmOne N ≤ D) (hdegree : degree (forget hD) = 2)
    (hcover : IsCoveringMap (forget hD)) :
    ∃ d : X1Aut N, orderOf d = 2 ∧ (∀ x, d x ≠ x) ∧
      (∀ x, forget hD (d x) = forget hD x) ∧
      ∀ u, Descends hD u ↔ Commute u d := by
  let := (X1Group N).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let := (gammaDelta N D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let f := forget hD
  obtain ⟨d, hd, hover⟩ := exists_deck_ne_one hD hdegree
  have hfree (x : Curve (X1Group N)) : d x ≠ x := by
    intro hx
    apply hd
    apply Diffeomorph.ext
    have he := hcover.eq_of_comp_eq d.continuous continuous_id (funext hover) x hx
    exact fun y => congrFun he y
  have hram := f.isCoveringMap_iff_ramificationDegree_eq_zero.mp hcover
  have hbranches := f.branchValues_eq_empty_iff.mpr hram
  have hcard (y : Curve (gammaDelta N D)) : (f ⁻¹' {y}).ncard = 2 := by
    have hy : y ∉ f.branchValues := by rw [hbranches]; exact Set.notMem_empty y
    rw [Set.ncard_eq_toFinset_card _ (f.finite_fiber y), (f.card_fiber_eq_degree_iff y).mpr hy]
    exact hdegree
  have hfib (x : Curve (X1Group N)) : ({x, d x} : Set (Curve (X1Group N))) = f ⁻¹' {f x} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (f.finite_fiber (f x))
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · rfl
      · obtain rfl := Set.mem_singleton_iff.mp hy
        exact hover x
    · rw [Set.ncard_pair (hfree x).symm, hcard]
  have hpair (x y : Curve (X1Group N)) : f y = f x ↔ y = x ∨ y = d x := by
    change y ∈ f ⁻¹' {f x} ↔ _
    rw [← hfib, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsquare : d ^ 2 = 1 := by
    apply Diffeomorph.ext
    intro x
    change d (d x) = x
    exact ((hpair x (d (d x))).mp ((hover (d x)).trans (hover x))).resolve_right (hfree (d x))
  have hord : orderOf d = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsquare) with h | h
    · exact (hd (orderOf_eq_one_iff.mp h)).elim
    · exact h
  refine ⟨d, hord, hfree, hover, fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv⟩
    apply Diffeomorph.ext
    intro x
    change u (d x) = d (u x)
    have hsame : f (u (d x)) = f (u x) := by
      change forget hD (u (d x)) = forget hD (u x)
      rw [hv, hv, hover]
    exact ((hpair (u x) (u (d x))).mp hsame).resolve_left (fun h => hfree x (u.injective h))
  · intro hu
    have hcomm (x : Curve (X1Group N)) : u (d x) = d (u x) :=
      congrArg (fun w : X1Aut N => w x) hu.eq
    have hnonconstant : ∃ x y, (f ∘ u) x ≠ (f ∘ u) y := by
      obtain ⟨x, y, hxy⟩ := f.nonconstant
      exact ⟨u.symm x, u.symm y, by simpa using hxy⟩
    let fu := FiniteHolomorphicMap.ofMDifferentiable
      (f.holomorphic.comp (u.mdifferentiable (by simp))) hnonconstant
    have hcompat (x y : Curve (X1Group N)) : f x = f y ↔ fu x = fu y := by
      change f x = f y ↔ f (u x) = f (u y)
      have hinj (a b : Curve (X1Group N)) : u a = u b ↔ a = b :=
        ⟨fun h => u.injective h, fun h => congrArg (fun z => u z) h⟩
      rw [hpair y x, hpair (u y) (u x), ← hcomm y, hinj, hinj]
    obtain ⟨v, hv, -⟩ := f.existsUnique_biholomorph_comp_eq fu hcompat
    exact ⟨v, fun x => (congrFun hv x).symm⟩

/-- At level 21 precisely the automorphisms commuting with the intermediate deck involution
are modular. -/
theorem deck_involution_21 :
    ∃ d : X1Aut 21, orderOf d = 2 ∧ (∀ x, d x ≠ x) ∧
      (∀ x, forget pmOne_le_delta21 (d x) = forget pmOne_le_delta21 x) ∧
      ∀ u, IsModular u ↔ Commute u d := by
  obtain ⟨d, hord, hfree, hover, hcomm⟩ := exists_deck_involution pmOne_le_delta21 cover_21.1 cover_21.2
  exact ⟨d, hord, hfree, hover, fun u => (isModular_iff_descends_21 u).trans (hcomm u)⟩

/-- At level 24 precisely the automorphisms commuting with the intermediate deck involution
are modular. -/
theorem deck_involution_24 :
    ∃ d : X1Aut 24, orderOf d = 2 ∧ (∀ x, d x ≠ x) ∧
      (∀ x, forget pmOne_le_delta24 (d x) = forget pmOne_le_delta24 x) ∧
      ∀ u, IsModular u ↔ Commute u d := by
  obtain ⟨d, hord, hfree, hover, hcomm⟩ := exists_deck_involution pmOne_le_delta24 cover_24.1 cover_24.2
  exact ⟨d, hord, hfree, hover, fun u => (isModular_iff_descends_24 u).trans (hcomm u)⟩

private theorem conclusion_iff_central {N : ℕ} [NeZero N] (h3 : 3 ≤ N) (h4 : N ≠ 4)
    {d : X1Aut N} (hmod : ∀ u, IsModular u ↔ Commute u d) :
    X1AutomorphismConclusion N ↔ d ∈ Subgroup.center (X1Aut N) := by
  constructor
  · intro h
    exact Subgroup.mem_center_iff.mpr fun u => ((hmod u).mp (h.modular_descends u).1).eq
  · intro hc
    have hall (u : X1Aut N) : IsModular u :=
      (hmod u).mpr (Subgroup.mem_center_iff.mp hc u)
    exact {
      card_aut := (Nat.card_congr (Equiv.subtypeUnivEquiv hall)).symm.trans
        (card_modularAut_X1 N h3 h4)
      modular_descends := fun u => ⟨hall u, exists_modular_descent le_top
        (projective_normalizer_pmOne_le_top N) u (hall u)⟩
      diamonds_normal := x1_diamonds_normal_of_all_modular N hall
      atkinLehner_exists := exists_x1_atkinLehner_system N
      generated := x1_generated_of_all_modular N h4 hall }

/-- Corollary 1.2 at level 21 is equivalent to centrality of the deck involution. -/
theorem corollary_1_2_at_21_iff_centrality :
    ∃ d : X1Aut 21, orderOf d = 2 ∧
      (∀ x, forget pmOne_le_delta21 (d x) = forget pmOne_le_delta21 x) ∧
      (X1AutomorphismConclusion 21 ↔ d ∈ Subgroup.center (X1Aut 21)) := by
  obtain ⟨d, hord, -, hover, hmod⟩ := deck_involution_21
  exact ⟨d, hord, hover, conclusion_iff_central (by decide) (by decide) hmod⟩

/-- Corollary 1.2 at level 24 is equivalent to centrality of the deck involution. -/
theorem corollary_1_2_at_24_iff_centrality :
    ∃ d : X1Aut 24, orderOf d = 2 ∧
      (∀ x, forget pmOne_le_delta24 (d x) = forget pmOne_le_delta24 x) ∧
      (X1AutomorphismConclusion 24 ↔ d ∈ Subgroup.center (X1Aut 24)) := by
  obtain ⟨d, hord, -, hover, hmod⟩ := deck_involution_24
  exact ⟨d, hord, hover, conclusion_iff_central (by decide) (by decide) hmod⟩

end

end Paper60.SectionEight.X1Descent

#print axioms Paper60.SectionEight.X1Descent.isModular_iff_descends_21
#print axioms Paper60.SectionEight.X1Descent.isModular_iff_descends_24
#print axioms Paper60.SectionEight.X1Descent.card_descends_21
#print axioms Paper60.SectionEight.X1Descent.card_descends_24

#print axioms Paper60.SectionEight.X1Descent.deck_involution_21
#print axioms Paper60.SectionEight.X1Descent.deck_involution_24

#print axioms Paper60.SectionEight.X1Descent.corollary_1_2_at_21_iff_centrality
#print axioms Paper60.SectionEight.X1Descent.corollary_1_2_at_24_iff_centrality
