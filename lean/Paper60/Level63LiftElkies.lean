import Paper60.Level63Upper
import Paper60.Level63LiftDescent
import TauCeti.NumberTheory.Modular.Relations
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! The intermediate exceptional cover in Elkies's level-three coordinates. -/

namespace Paper60.Level63

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup NormalizerLean
open scoped MatrixGroups Pointwise Manifold ContDiff

private abbrev modThree : SL(2, ℤ) →* SL(2, ZMod 3) := SpecialLinearGroup.map (Int.castRingHom _)

private theorem modThree_neg (g : SL(2, ℤ)) : modThree (-g) = -modThree g := by
  apply Subtype.ext
  ext i j
  exact Int.cast_neg _

private def positiveSign (g : Gamma0 7) : Prop := (gamma0UnitMap 7 g : ZMod 7) ^ 3 = 1

instance (g : Gamma0 7) : Decidable (positiveSign g) := inferInstanceAs (Decidable (_ ^ 3 = (1 : ZMod 7)))

private theorem positiveSign_mul (g h : Gamma0 7) :
    positiveSign (g * h) ↔ (positiveSign g ↔ positiveSign h) := by
  have check : ∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 →
      ((a * b) ^ 3 = 1 ↔ (a ^ 3 = 1 ↔ b ^ 3 = 1)) := by decide
  unfold positiveSign
  rw [map_mul, Units.val_mul]
  exact check _ _ (Units.ne_zero _) (Units.ne_zero _)

/-- Reduction modulo three twisted by the quadratic character of the lower-right entry modulo seven. -/
def twistedReduction : Gamma0 7 →* SL(2, ZMod 3) where
  toFun g := if positiveSign g then modThree g else -modThree g
  map_one' := by simp [positiveSign]
  map_mul' g h := by
    change (if positiveSign (g * h) then modThree ((g : SL(2, ℤ)) * h)
      else -modThree ((g : SL(2, ℤ)) * h)) = _
    rw [map_mul]
    by_cases hg : positiveSign g <;> by_cases hh : positiveSign h <;>
      simp [positiveSign_mul, hg, hh]

theorem twistedReduction_surjective : Function.Surjective twistedReduction := by
  intro t
  obtain ⟨g, rfl⟩ := (show Function.Surjective modThree from map_intCast_zmod_surjective) t
  have hall : g ∈ Gamma 3 ⊔ Gamma 7 := by
    rw [← Gamma_gcd_eq_sup, show Nat.gcd 3 7 = 1 by decide, Gamma_one_top]
    exact Subgroup.mem_top _
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hall
  let v : Gamma0 7 := ⟨b, Gamma_le_Gamma0 7 hb⟩
  have hv : positiveSign v := by
    change (b 1 1 : ZMod 7) ^ 3 = 1
    rw [(Gamma_mem.mp hb).2.2.2, one_pow]
  refine ⟨v, ?_⟩
  change (if positiveSign v then modThree b else -modThree b) = modThree g
  rw [ite_eq_left hv, ← hab, map_mul, Gamma_mem'.mp ha, one_mul]

/-- The kernel upstairs, regarded as an integral congruence subgroup. -/
def binaryGroup := twistedReduction.ker.map (Gamma0 7).subtype

theorem binaryGroup_subgroupOf : binaryGroup.subgroupOf (Gamma0 7) = twistedReduction.ker := by
  rw [binaryGroup, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective
    (Gamma0 7).subtype_injective]

instance : (binaryGroup.subgroupOf (Gamma0 7)).Normal := by
  rw [binaryGroup_subgroupOf]
  infer_instance

/-- The integral deck quotient is `SL₂(𝔽₃)`. -/
noncomputable def binaryQuotientEquivSL :
    (Gamma0 7 ⧸ binaryGroup.subgroupOf (Gamma0 7)) ≃* SL(2, ZMod 3) :=
  (QuotientGroup.quotientMulEquivOfEq binaryGroup_subgroupOf).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ twistedReduction_surjective)

theorem binaryGroup_relIndex : binaryGroup.relIndex (Gamma0 7) = 24 := by
  change Nat.card (Gamma0 7 ⧸ binaryGroup.subgroupOf (Gamma0 7)) = 24
  rw [Nat.card_congr binaryQuotientEquivSL.toEquiv, Matrix.card_SL_field,
    Fin.prod_univ_two, ZMod.card]
  norm_num

private theorem binaryGroup_mem (g : SL(2, ℤ)) (hg : g ∈ Gamma0 7) :
    g ∈ binaryGroup ↔ twistedReduction ⟨g, hg⟩ = 1 := by
  change (⟨g, hg⟩ : Gamma0 7) ∈ binaryGroup.subgroupOf (Gamma0 7) ↔ _
  rw [binaryGroup_subgroupOf]
  rfl

/-- On the projective level-three subgroup, the missing central sign is the Legendre sign mod 7. -/
theorem binaryGroup_mem_of_elkies {g : SL(2, ℤ)} (hg : g ∈ elkiesGroup) :
    g ∈ binaryGroup ↔ ((g 1 1 : ZMod 3) = 1 ↔ (g 1 1 : ZMod 7) ^ 3 = 1) := by
  rw [binaryGroup_mem g hg.1]
  change (if (g 1 1 : ZMod 7) ^ 3 = 1 then modThree g else -modThree g) = 1 ↔ _
  rcases mem_sup_pm_iff.mp hg.2 with h | h
  · have hm : modThree g = 1 := Gamma_mem'.mp h
    have hd := (Gamma_mem.mp h).2.2.2
    rw [hm, hd]
    by_cases hh : (g 1 1 : ZMod 7) ^ 3 = 1 <;> simp [hh]
    decide
  · have hm : modThree g = -1 := by
      have h' : modThree (-g) = 1 := Gamma_mem'.mp h
      rwa [modThree_neg, neg_eq_iff_eq_neg] at h'
    have h' := (Gamma_mem.mp h).2.2.2
    have hd : (g 1 1 : ZMod 3) = -1 := by
      simpa only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, neg_eq_iff_eq_neg] using h'
    rw [hm, hd]
    by_cases hh : (g 1 1 : ZMod 7) ^ 3 = 1 <;> simp [hh] <;> decide

theorem binaryGroup_le_elkies : binaryGroup ≤ elkiesGroup := by
  rintro g ⟨v, hv, rfl⟩
  refine ⟨v.property, mem_sup_pm_iff.mpr ?_⟩
  change (if positiveSign v then modThree v else -modThree v) = 1 at hv
  split_ifs at hv with hs
  · exact Or.inl (Gamma_mem'.mpr hv)
  · apply Or.inr
    apply Gamma_mem'.mpr
    change modThree (-(v : SL(2, ℤ))) = 1
    rwa [modThree_neg]

private theorem exceptional_mem {g : SL(2, ℤ)} (hg : g ∈ Gamma0 63) :
    g ∈ gammaDelta 63 delta63 ↔ ((g 1 1 : ZMod 3) = 1 ↔ (g 1 1 : ZMod 7) ^ 3 = 1) := by
  have h : g ∈ gammaDelta 63 delta63 ↔ gamma0UnitMap 63 ⟨g, hg⟩ ∈ delta63 := by
    rw [mem_gammaDelta_iff, and_iff_right hg]
    exact ⟨fun ⟨u, hu, he⟩ => (show gamma0UnitMap 63 ⟨g, hg⟩ = u from Units.ext he.symm) ▸ hu,
      fun hu => ⟨_, hu, rfl⟩⟩
  rw [h, mem_delta63_iff]
  rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide) (Units.ne_zero _),
    FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide) (Units.ne_zero _),
    ZMod.card, ZMod.card]
  change ((ZMod.castHom (by decide : 3 ∣ 63) _ (g 1 1 : ZMod 63)) ^ (3 / 2) = 1 ↔
    (ZMod.castHom (by decide : 7 ∣ 63) _ (g 1 1 : ZMod 63)) ^ (7 / 2) = 1) ↔ _
  simp [map_intCast]

private theorem scaled_matrix {g h : SL(2, ℤ)} (ha : h 0 0 = g 0 0)
    (hb : h 0 1 = 3 * g 0 1) (hc : 3 * h 1 0 = g 1 0) (hd : h 1 1 = g 1 1) :
    (MulAut.conj (Dm 3)).toMonoidHom (ofZ g) = ofZ h := by
  apply Subtype.ext
  change ((MulAut.conj (Dm 3) (ofZ g) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [coe_conj_Dm (by decide) (coe_ofZ g), coe_ofZ h, ha, hb, ← hc, hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem binaryGroup_real_conjugation :
    (toR (gammaDelta 63 delta63)).map (MulAut.conj (Dm 3)).toMonoidHom = toR binaryGroup := by
  apply le_antisymm
  · rintro _ ⟨_, hY, rfl⟩
    obtain ⟨g, hg, rfl⟩ := mem_toR.mp hY
    have hg0 := gammaDelta_le_gamma0 63 delta63 hg
    obtain ⟨k, hk⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hg0
    have ht : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using g.property
    let b := mkSL (g 0 0) (3 * g 0 1) (21 * k) (g 1 1) (by rw [hk] at ht; linear_combination ht)
    have hbe : b ∈ elkiesGroup := mem_elkiesGroup_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    have hconj := scaled_matrix (g := g) (h := b) rfl rfl
      (by change 3 * (21 * k) = g 1 0; rw [hk]; ring) rfl
    rw [hconj]
    exact ofZ_mem_toR ((binaryGroup_mem_of_elkies hbe).mpr ((exceptional_mem hg0).mp hg))
  · rintro _ ⟨b, hb, rfl⟩
    have hbe := binaryGroup_le_elkies hb
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := mem_elkiesGroup_iff.mp hbe
    have ht : b 0 0 * b 1 1 - b 0 1 * b 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using b.property
    let g := mkSL (b 0 0) j (63 * k) (b 1 1) (by rw [hj, hk] at ht; linear_combination ht)
    have hg0 : g ∈ Gamma0 63 := CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr ⟨k, rfl⟩
    have hg := (exceptional_mem hg0).mpr ((binaryGroup_mem_of_elkies hbe).mp hb)
    exact ⟨ofZ g, ofZ_mem_toR hg, scaled_matrix rfl hj
      (by change 3 * b 1 0 = 63 * k; rw [hk]; ring) rfl⟩

/-- In the projective coordinates of Elkies's map, the exceptional group is exactly
the kernel of the twisted reduction to the binary tetrahedral group. -/
theorem binaryGroup_projective_conjugation :
    ConjAct.toConjAct ((Dm 3 : SL(2, ℝ)) : PSL(2, ℝ)) •
      Analytic.projectiveGroup (gammaDelta 63 delta63) = Analytic.projectiveGroup binaryGroup := by
  let π := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  have hc : π.comp (MulAut.conj (Dm 3)).toMonoidHom =
      (MulAut.conj (π (Dm 3))).toMonoidHom.comp π := by
    ext x
    simp [MulAut.conj_apply]
  have h := congrArg (Subgroup.map π) binaryGroup_real_conjugation
  simp only [Subgroup.map_map] at h
  rw [hc, ← Subgroup.map_map] at h
  have project (S : Subgroup SL(2, ℤ)) : (toR S).map π = Analytic.projectiveGroup S := by
    rw [toR, Subgroup.map_map]
    rfl
  rw [project, project] at h
  exact h

/-- Conjugation identifies the actual exceptional curve with the binary tetrahedral cover. -/
noncomputable def exceptionalElkiesCurveEquiv :
    CoverCurve ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Analytic.Curve binaryGroup :=
  Subgroup.CompactifiedQuotient.conjBiholomorph binaryGroup_projective_conjugation

theorem binaryGroup_neg_one : (-1 : SL(2, ℤ)) ∈ binaryGroup := by
  have he : (-1 : SL(2, ℤ)) ∈ elkiesGroup := by
    rw [mem_elkiesGroup_iff]
    simp [SpecialLinearGroup.coe_neg]
  apply (binaryGroup_mem_of_elkies he).mpr
  decide

private theorem binary_le_seven : binaryGroup ≤ Gamma0 7 :=
  binaryGroup_le_elkies.trans inf_le_left

theorem binaryGroup_projective_relIndex :
    (Analytic.projectiveGroup binaryGroup).relIndex (Analytic.projectiveGroup (Gamma0 7)) = 24 := by
  change (binaryGroup.map sl2zToPSL2R).relIndex ((Gamma0 7).map sl2zToPSL2R) = 24
  rw [Subgroup.relIndex_map_map, sl2zToPSL2R_ker,
    sup_eq_left.mpr (center_le_iff_neg_one_mem.mpr binaryGroup_neg_one),
    sup_eq_left.mpr (center_le_iff_neg_one_mem.mpr (neg_one_mem_Gamma0 (N := 7)))]
  exact binaryGroup_relIndex

private theorem projective_binary_le :
    Analytic.projectiveGroup binaryGroup ≤ Analytic.projectiveGroup (Gamma0 7) :=
  Subgroup.map_mono binary_le_seven
private theorem projective_binary_le_elkies :
    Analytic.projectiveGroup binaryGroup ≤ Analytic.projectiveGroup elkiesGroup :=
  Subgroup.map_mono binaryGroup_le_elkies
private theorem projective_elkies_le : Analytic.projectiveGroup elkiesGroup ≤
    Analytic.projectiveGroup (Gamma0 7) := Subgroup.map_mono (show elkiesGroup ≤ Gamma0 7 from inf_le_left)

instance binaryGroup_projective_normal :
    ((Analytic.projectiveGroup binaryGroup).subgroupOf (Analytic.projectiveGroup (Gamma0 7))).Normal := by
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer projective_binary_le).mpr
  exact (Subgroup.map_mono (Subgroup.le_normalizer_of_normal_subgroupOf binary_le_seven)).trans
    (Subgroup.le_normalizer_map sl2zToPSL2R)

private instance : (Analytic.projectiveGroup binaryGroup).IsFiniteRelIndex
    (Analytic.projectiveGroup (Gamma0 7)) := ⟨by rw [binaryGroup_projective_relIndex]; decide⟩

open TauCeti.RiemannSurface

/-- The degree-24 map in the binary tetrahedral tower. -/
noncomputable def binaryCover :
    FiniteHolomorphicMap (Analytic.Curve binaryGroup) (Analytic.Curve (Gamma0 7)) :=
  TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap projective_binary_le

theorem binaryCover_degree : degree binaryCover = 24 := by
  change degree (Subgroup.compactifiedQuotientMap projective_binary_le) = 24
  rw [Subgroup.degree_compactifiedQuotientMap]
  exact binaryGroup_projective_relIndex

theorem exceptionalElkiesCurveEquiv_forgetful (x : CoverCurve) :
    Subgroup.compactifiedQuotientMap projective_binary_le_elkies (exceptionalElkiesCurveEquiv x) =
      elkiesCurveEquiv (level63Forgetful x) :=
  Subgroup.compactifiedQuotientMap_compactifiedQuotientConj binaryGroup_projective_conjugation
    elkiesGroup_projective_conjugation
    (Subgroup.map_mono (gammaDelta_le_gamma0 63 delta63)) projective_binary_le_elkies x

theorem binaryCover_factors (x : CoverCurve) :
    binaryCover (exceptionalElkiesCurveEquiv x) = elkiesCover (elkiesCurveEquiv (level63Forgetful x)) := by
  rw [← exceptionalElkiesCurveEquiv_forgetful]
  exact (Subgroup.compactifiedQuotientMap_compactifiedQuotientMap projective_binary_le_elkies
    projective_elkies_le _).symm

abbrev GammaSeven := Analytic.projectiveGroup (Gamma0 7)

private noncomputable def conjugateAction {W S : Subgroup SL(2, ℤ)}
    (e : Analytic.Curve W ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Analytic.Curve S)
    (hn : GammaSeven ≤ Subgroup.normalizer (Analytic.projectiveGroup S : Set PSL(2, ℝ))) :
    GammaSeven →* Analytic.Aut W where
  toFun g := (e.trans (Analytic.normalizerAut ⟨g.val, hn g.property⟩)).trans e.symm
  map_one' := by
    apply Diffeomorph.ext
    intro x
    change e.symm (Analytic.normalizerAut (1 : Subgroup.normalizer
      (Analytic.projectiveGroup S : Set PSL(2, ℝ))) (e x)) = x
    have h : Analytic.normalizerAut (H := S) 1 = 1 := Subgroup.CompactifiedQuotient.conjBiholomorph_one _
    rw [h, Diffeomorph.one_apply, e.symm_apply_apply]
  map_mul' g h := by
    apply Diffeomorph.ext
    intro x
    change e.symm (Subgroup.compactifiedQuotientConj _ (e x)) =
      e.symm (Subgroup.compactifiedQuotientConj _
        (e (e.symm (Subgroup.compactifiedQuotientConj _ (e x)))))
    rw [e.apply_symm_apply]
    exact congrArg e.symm (congrFun (Subgroup.compactifiedQuotientConj_comp _ _) (e x)).symm

private theorem conjugateAction_ker {W S : Subgroup SL(2, ℤ)}
    (e : Analytic.Curve W ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Analytic.Curve S)
    (hn : GammaSeven ≤ Subgroup.normalizer (Analytic.projectiveGroup S : Set PSL(2, ℝ))) :
    (conjugateAction e hn).ker = (Analytic.projectiveGroup S).subgroupOf GammaSeven := by
  ext g
  let t : Subgroup.normalizer (Analytic.projectiveGroup S : Set PSL(2, ℝ)) := ⟨g.val, hn g.property⟩
  have h1 : Analytic.normalizerAut (H := S) 1 = 1 := Subgroup.CompactifiedQuotient.conjBiholomorph_one _
  have hk : Analytic.normalizerAut t = 1 ↔ g.val ∈ Analytic.projectiveGroup S := by
    rw [← h1, Analytic.normalizerAut_eq_iff S]
    exact QuotientGroup.eq_one_iff t
  change conjugateAction e hn g = 1 ↔ g.val ∈ Analytic.projectiveGroup S
  rw [← hk]
  constructor
  · intro h
    apply Diffeomorph.ext
    intro z
    have he := DFunLike.congr_fun h (e.symm z)
    change e.symm (Analytic.normalizerAut t (e (e.symm z))) = e.symm z at he
    rw [e.apply_symm_apply] at he
    exact e.symm.injective he
  · intro h
    apply Diffeomorph.ext
    intro x
    change e.symm (Analytic.normalizerAut t (e x)) = x
    rw [h, Diffeomorph.one_apply, e.symm_apply_apply]

/-- The projective `Γ₀(7)` action downstairs in the original coordinates of `X₀(63)`. -/
noncomputable def elkiesBaseAction : GammaSeven →* BaseAut := conjugateAction elkiesCurveEquiv
  (Subgroup.le_normalizer_of_normal_subgroupOf projective_elkies_le)

/-- The projective `Γ₀(7)` action upstairs in the original coordinates of `X_Δ(63)`. -/
noncomputable def binaryCoverAction : GammaSeven →* CoverAut := conjugateAction exceptionalElkiesCurveEquiv
  (Subgroup.le_normalizer_of_normal_subgroupOf projective_binary_le)

theorem elkiesBaseAction_card : Nat.card elkiesBaseAction.range = 12 := by
  rw [← Subgroup.index_ker, elkiesBaseAction, conjugateAction_ker]
  exact elkiesGroup_projective_relIndex

theorem binaryCoverAction_card : Nat.card binaryCoverAction.range = 24 := by
  rw [← Subgroup.index_ker, binaryCoverAction, conjugateAction_ker]
  exact binaryGroup_projective_relIndex

private noncomputable def actionRangeEquivQuotient {W S : Subgroup SL(2, ℤ)}
    (e : Analytic.Curve W ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Analytic.Curve S)
    (hn : GammaSeven ≤ Subgroup.normalizer (Analytic.projectiveGroup S : Set PSL(2, ℝ)))
    (hs : (-1 : SL(2, ℤ)) ∈ S) [(S.subgroupOf (Gamma0 7)).Normal] :
    (conjugateAction e hn).range ≃* (Gamma0 7 ⧸ S.subgroupOf (Gamma0 7)) := by
  let action := conjugateAction e hn
  let π := sl2zToPSL2R.subgroupMap (Gamma0 7)
  let f := action.rangeRestrict.comp π
  have hf : Function.Surjective f :=
    action.rangeRestrict_surjective.comp (sl2zToPSL2R.subgroupMap_surjective _)
  have hk : f.ker = S.subgroupOf (Gamma0 7) := by
    ext g
    change (action.rangeRestrict (π g) = 1) ↔ (g : SL(2, ℤ)) ∈ S
    rw [← Subtype.val_inj]
    change π g ∈ action.ker ↔ (g : SL(2, ℤ)) ∈ S
    rw [conjugateAction_ker]
    change (g : SL(2, ℤ)) ∈ (S.map sl2zToPSL2R).comap sl2zToPSL2R ↔ _
    rw [Subgroup.comap_map_eq_self (by rw [sl2zToPSL2R_ker]; exact center_le_iff_neg_one_mem.mpr hs)]
  exact (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hk)

/-- The order-24 subgroup of the actual upstairs automorphism group is binary tetrahedral. -/
noncomputable def binaryCoverActionEquivSL : binaryCoverAction.range ≃* SL(2, ZMod 3) :=
  (actionRangeEquivQuotient _ _ binaryGroup_neg_one).trans binaryQuotientEquivSL

/-- The order-12 subgroup of the actual downstairs automorphism group is projective
special linear at three. -/
noncomputable def elkiesBaseActionEquivPSL : elkiesBaseAction.range ≃* ModThreeProjective := by
  let : (elkiesGroup.subgroupOf (Gamma0 7)).Normal := reductionOnGamma0Seven_ker ▸
    (inferInstance : reductionOnGamma0Seven.ker.Normal)
  have hs : (-1 : SL(2, ℤ)) ∈ elkiesGroup := by
    rw [mem_elkiesGroup_iff]
    simp [SpecialLinearGroup.coe_neg]
  exact (actionRangeEquivQuotient _ _ hs).trans
    ((QuotientGroup.quotientMulEquivOfEq reductionOnGamma0Seven_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ reductionOnGamma0Seven_surjective))

/-- Every one of the twelve downstairs automorphisms has a compatible lift in the
order-24 action upstairs. -/
theorem binaryCoverAction_lifts (g : GammaSeven) (x : CoverCurve) :
    level63Forgetful (binaryCoverAction g x) = elkiesBaseAction g (level63Forgetful x) := by
  apply elkiesCurveEquiv.injective
  change elkiesCurveEquiv (level63Forgetful (binaryCoverAction g x)) =
    elkiesCurveEquiv (elkiesBaseAction g (level63Forgetful x))
  rw [← exceptionalElkiesCurveEquiv_forgetful]
  change Subgroup.compactifiedQuotientMap projective_binary_le_elkies
    (exceptionalElkiesCurveEquiv (exceptionalElkiesCurveEquiv.symm
      (Subgroup.compactifiedQuotientConj _ (exceptionalElkiesCurveEquiv x)))) =
    elkiesCurveEquiv (elkiesCurveEquiv.symm (Subgroup.compactifiedQuotientConj _
      (elkiesCurveEquiv (level63Forgetful x))))
  rw [exceptionalElkiesCurveEquiv.apply_symm_apply, elkiesCurveEquiv.apply_symm_apply,
    ← exceptionalElkiesCurveEquiv_forgetful]
  exact Subgroup.compactifiedQuotientMap_compactifiedQuotientConj _ _
    projective_binary_le_elkies projective_binary_le_elkies _

theorem elkiesBaseAction_le_liftable : elkiesBaseAction.range ≤ descentHom.range := by
  rintro _ ⟨g, rfl⟩
  exact (mem_descentHom_range _).mpr ⟨⟨binaryCoverAction g, binaryCoverAction_lifts g⟩⟩

/-- Every sign-valued character of the order-twelve deck group is trivial: the elementary
unipotent generators over `𝔽₃` have order three. -/
theorem elkiesBaseAction_sign_trivial (χ : elkiesBaseAction.range →* ℤˣ) : χ = 1 := by
  let q := QuotientGroup.mk' (Subgroup.zpowers (-1 : SL(2, ZMod 3)))
  let ρ := elkiesBaseActionEquivPSL.symm.toMonoidHom.comp (q.comp modThree)
  have hs : Function.Surjective ρ := elkiesBaseActionEquivPSL.symm.surjective.comp
    ((QuotientGroup.mk'_surjective _).comp map_intCast_zmod_surjective)
  have generator (m : SL(2, ℤ)) (hm : modThree m ^ 3 = 1) : (χ.comp ρ) m = 1 := by
    have h : ((χ.comp ρ) m) ^ 3 = 1 := by
      change (χ (elkiesBaseActionEquivPSL.symm (q (modThree m)))) ^ 3 = 1
      rw [← map_pow, ← map_pow, ← map_pow, hm, map_one, map_one, map_one]
    rcases Int.units_eq_one_or ((χ.comp ρ) m) with h1 | h1
    · exact h1
    · rw [h1] at h
      exact (by decide : (-1 : ℤˣ) ^ 3 ≠ 1) h |>.elim
  have hχ : χ.comp ρ = 1 := TauCeti.ModularGroup.hom_ext_T_tPrime
    (generator _ (by decide)) (generator _ (by decide))
  apply MonoidHom.ext
  intro x
  obtain ⟨m, rfl⟩ := hs x
  exact DFunLike.congr_fun hχ m

/-- In any faithful realization of the base automorphism group inside `S₄ × C₂`, the
twelve Elkies automorphisms form a normal subgroup. Here `ℤˣ` represents `C₂`. -/
theorem elkiesBaseAction_normal_of_embedding
    (i : BaseAut →* Equiv.Perm (Fin 4) × ℤˣ) (hi : Function.Injective i) :
    elkiesBaseAction.range.Normal := by
  let H := elkiesBaseAction.range
  let A := (alternatingGroup (Fin 4)).prod (⊥ : Subgroup ℤˣ)
  have hfst := elkiesBaseAction_sign_trivial
    ((Equiv.Perm.sign.comp (MonoidHom.fst _ _)).comp (i.comp H.subtype))
  have hsnd := elkiesBaseAction_sign_trivial ((MonoidHom.snd _ _).comp (i.comp H.subtype))
  have hle : H.map i ≤ A := by
    rintro _ ⟨g, hg, rfl⟩
    change (i g).1 ∈ alternatingGroup (Fin 4) ∧ (i g).2 ∈ (⊥ : Subgroup ℤˣ)
    rw [Equiv.Perm.mem_alternatingGroup, Subgroup.mem_bot]
    exact ⟨DFunLike.congr_fun hfst (⟨g, hg⟩ : H), DFunLike.congr_fun hsnd (⟨g, hg⟩ : H)⟩
  have hc : Nat.card (H.map i) = 12 :=
    (Nat.card_congr (Subgroup.equivMapOfInjective H i hi).toEquiv.symm).trans elkiesBaseAction_card
  have ha : Nat.card A = 12 := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_bot,
      mul_one, nat_card_alternatingGroup, Nat.card_fin]
    decide
  have he : H.map i = A := Subgroup.eq_of_le_of_card_ge hle (by omega)
  have hc' : H = A.comap i := by
    rw [← he, Subgroup.comap_map_eq_self_of_injective hi]
  change H.Normal
  rw [hc']
  infer_instance

end Paper60.Level63
