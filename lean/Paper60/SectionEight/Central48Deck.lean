import Paper60.ClaudeWork.DescentModular
import Paper60.Exceptional37Work.Cover
import Paper60.NormalizerOrder
import NormalizerDelta.Gamma1KK
import TauCeti.Analysis.Complex.RiemannSurface.Descent
import TauCeti.Geometry.Diffeomorphism.Group

/-! # The centralizer of a deck involution of X₁(24)

Specialize the double-cover argument of `X1Descent` to an arbitrary intermediate
group at level 24. Every unit modulo 24 squares to one. Hence all the partial
inversions preserve the intermediate group and every modular automorphism
descends. The converse follows from modularity on the base.
-/

namespace Paper60.SectionEight.Central48Deck

open Matrix.SpecialLinearGroup TauCeti TauCeti.RiemannSurface
open Paper60.Analytic Paper60.ClaudeWork.DescentModular
open NormalizerLean (pmOne)
open scoped Manifold MatrixGroups

noncomputable section

private abbrev H := gammaDelta 24 (pmOne 24)
private abbrev projSL := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

private theorem projective (D : Subgroup (ZMod 24)ˣ) :
    (gammaDeltaReal 24 D).map projSL = projectiveGroup (gammaDelta 24 D) := by
  rw [gammaDeltaReal, Subgroup.map_map]
  rfl

private theorem normalizer_le (D : Subgroup (ZMod 24)ˣ) :
    Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ)) ≤
      Subgroup.normalizer (projectiveGroup (gammaDelta 24 D) : Set PSL(2, ℝ)) := by
  intro g hg
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℝ)) g
  have hker : projSL.ker ≤ gammaDeltaReal 24 (pmOne 24) := by
    rw [QuotientGroup.ker_mk']
    intro x hx
    rcases mem_center_iff_eq_one_or_eq_neg_one.mp hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact neg_one_mem_gammaDeltaReal 24 (pmOne 24) (Subgroup.mem_zpowers _)
  have hs : s ∈ (Subgroup.normalizer
      ((gammaDeltaReal 24 (pmOne 24)).map projSL : Set PSL(2, ℝ))).comap projSL := by
    rw [projective]
    exact hg
  rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    Subgroup.comap_map_eq_self hker, gammaDeltaReal_eq_normalizerLean] at hs
  obtain ⟨Q, hQ, hcop, hAL⟩ := (NormalizerLean.normG_pmGamma1R' (by decide : 24 ≠ 4) s).mp hs
  rw [← projective]
  apply Subgroup.le_normalizer_map _ (Subgroup.mem_map_of_mem _ _)
  rw [gammaDeltaReal_eq_normalizerLean]
  apply (NormalizerLean.al_mem_normG_iff hQ hcop hAL D).mpr
  have hsq : ∀ u : (ZMod 24)ˣ, u ^ 2 = 1 := by decide +kernel
  have hiota (u : (ZMod 24)ˣ) : NormalizerLean.IsIota 24 Q u u := by
    refine ⟨?_, rfl⟩
    have hu := congrArg (fun w : (ZMod 24)ˣ => (w : ZMod 24)) (hsq u)
    have hmul : (u : ZMod 24) * (u : ZMod 24) = 1 := by
      simpa only [pow_two, Units.val_mul, Units.val_one] using hu
    change ZMod.castHom hQ (ZMod Q) (u : ZMod 24) * ZMod.castHom hQ (ZMod Q) (u : ZMod 24) = 1
    rw [← map_mul, hmul, map_one]
  intro u
  constructor
  · intro hu
    exact ⟨u, hu, hiota u⟩
  · rintro ⟨d, hd, hdu⟩
    rw [← NormalizerLean.isIota_unique hQ hcop (hiota d) hdu]
    exact hd

variable {D : Subgroup (ZMod 24)ˣ}

private theorem descends (hD : pmOne 24 ≤ D)
    (g : Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ)))
    (hg : (g : PSL(2, ℝ)) ∈
      Subgroup.normalizer (projectiveGroup (gammaDelta 24 D) : Set PSL(2, ℝ)))
    (x : Curve H) :
    forget hD (normalizerAut g x) = normalizerAut ⟨g, hg⟩ (forget hD x) :=
  Subgroup.compactifiedQuotientMap_compactifiedQuotientConj _ _
    (projectiveGroup_mono hD) (projectiveGroup_mono hD) x

private theorem exists_deck_ne_one (hD : pmOne 24 ≤ D) (hdegree : degree (forget hD) = 2) :
    ∃ d : Aut H, d ≠ 1 ∧ ∀ x, forget hD (d x) = forget hD x := by
  let G := projectiveGroup (gammaDelta 24 D)
  let K := projectiveGroup H
  have hGH : ¬ G ≤ K := by
    intro h
    let := isFiniteRelIndex hD
    have hi : K.relIndex G = 1 := Subgroup.relIndex_eq_one.mpr h
    have he : degree (forget hD) = K.relIndex G :=
      Subgroup.degree_compactifiedQuotientMap (projectiveGroup_mono hD)
    rw [hi, hdegree] at he
    contradiction
  have hex : ∃ g, g ∈ G ∧ g ∉ K := by
    by_contra! h
    exact hGH (fun g hg => h g hg)
  obtain ⟨g, hg, hgH⟩ := hex
  have hn : g ∈ Subgroup.normalizer (K : Set PSL(2, ℝ)) :=
    Level37.map_le_normalizer 24 (pmOne 24)
      (Subgroup.map_mono (gammaDelta_le_gamma0 24 D) hg)
  let w : Subgroup.normalizer (K : Set PSL(2, ℝ)) := ⟨g, hn⟩
  refine ⟨normalizerAut w, ?_, ?_⟩
  · intro he
    have h1 : normalizerAut (H := H) 1 = 1 :=
      Subgroup.CompactifiedQuotient.conjBiholomorph_one _
    rw [← h1] at he
    have h := (normalizerAut_eq_iff H).mp he
    rw [QuotientGroup.mk_one] at h
    exact hgH ((QuotientGroup.eq_one_iff w).mp h)
  · intro x
    have hw := descends hD w (Subgroup.le_normalizer hg) x
    exact hw.trans (congrFun (Subgroup.compactifiedQuotientConj_of_mem hg
      (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hg))) _)

/-- The free involution of a natural unramified double cover has centralizer
equal to the modular group if every automorphism of the base is modular. -/
theorem exists_involution (D : Subgroup (ZMod 24)ˣ) (hD : pmOne 24 ≤ D)
    (hdegree : degree (forget hD) = 2) (hcover : IsCoveringMap (forget hD))
    (hmod : ∀ v : Aut (gammaDelta 24 D), IsModular v) :
    ∃ d : Aut (gammaDelta 24 (pmOne 24)), orderOf d = 2 ∧ (∀ x, d x ≠ x) ∧
      (∀ x, forget hD (d x) = forget hD x) ∧
      (∀ x y, forget hD y = forget hD x ↔ y = x ∨ y = d x) ∧
      ∀ u, Commute u d ↔ IsModular u := by
  let := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let := (gammaDelta 24 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let f := forget hD
  obtain ⟨d, hd, hover⟩ := exists_deck_ne_one hD hdegree
  have hfree (x : Curve H) : d x ≠ x := by
    intro hx
    apply hd
    apply Diffeomorph.ext
    have he := hcover.eq_of_comp_eq d.continuous continuous_id (funext hover) x hx
    exact fun y => congrFun he y
  have hram := f.isCoveringMap_iff_ramificationDegree_eq_zero.mp hcover
  have hbranches := f.branchValues_eq_empty_iff.mpr hram
  have hcard (y : Curve (gammaDelta 24 D)) : (f ⁻¹' {y}).ncard = 2 := by
    have hy : y ∉ f.branchValues := by rw [hbranches]; exact Set.notMem_empty y
    rw [Set.ncard_eq_toFinset_card _ (f.finite_fiber y), (f.card_fiber_eq_degree_iff y).mpr hy]
    exact hdegree
  have hfib (x : Curve H) : ({x, d x} : Set (Curve H)) = f ⁻¹' {f x} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (f.finite_fiber (f x))
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · rfl
      · obtain rfl := Set.mem_singleton_iff.mp hy
        exact hover x
    · rw [Set.ncard_pair (hfree x).symm, hcard]
  have hpair (x y : Curve H) : f y = f x ↔ y = x ∨ y = d x := by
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
  refine ⟨d, hord, hfree, hover, hpair, fun u => (Iff.symm ⟨?_, ?_⟩)⟩
  · rintro ⟨g, rfl⟩
    have hv := descends hD g (normalizer_le D g.property)
    let u := normalizerAut g
    apply Diffeomorph.ext
    intro x
    change u (d x) = d (u x)
    have hsame : f (u (d x)) = f (u x) := by
      change forget hD (normalizerAut g (d x)) = forget hD (normalizerAut g x)
      rw [hv, hv, hover]
    exact ((hpair (u x) (u (d x))).mp hsame).resolve_left (fun h => hfree x (u.injective h))
  · intro hu
    have hcomm (x : Curve H) : u (d x) = d (u x) :=
      congrArg (fun w : Aut H => w x) hu.eq
    have hnonconstant : ∃ x y, (f ∘ u) x ≠ (f ∘ u) y := by
      obtain ⟨x, y, hxy⟩ := f.nonconstant
      exact ⟨u.symm x, u.symm y, by simpa using hxy⟩
    let fu := FiniteHolomorphicMap.ofMDifferentiable
      (f.holomorphic.comp (u.mdifferentiable (by simp))) hnonconstant
    have hcompat (x y : Curve H) : f x = f y ↔ fu x = fu y := by
      change f x = f y ↔ f (u x) = f (u y)
      have hinj (a b : Curve H) : u a = u b ↔ a = b :=
        ⟨fun h => u.injective h, fun h => congrArg (fun z => u z) h⟩
      rw [hpair y x, hpair (u y) (u x), ← hcomm y, hinj, hinj]
    obtain ⟨v, hv, -⟩ := f.existsUnique_biholomorph_comp_eq fu hcompat
    exact (isModular_iff_of_descends (Subgroup.mem_zpowers _) hD u v
      (fun x => (congrFun hv x).symm)).mpr (hmod v)

end

end Paper60.SectionEight.Central48Deck
