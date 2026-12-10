import Paper60.Level63Genus
import NormalizerDelta.GammaConj

/-!
The degree-twelve cover of `X₀(7)` used in Elkies's analysis of `X₀(63)`.
-/

namespace Paper60.Level63

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup NormalizerLean
open scoped MatrixGroups Pointwise Manifold ContDiff

/-- The conjugate of `Γ₀(63)` in Elkies's construction. -/
def elkiesGroup : Subgroup SL(2, ℤ) :=
  Gamma0 7 ⊓ (Gamma 3 ⊔ Subgroup.zpowers (-1))

theorem mem_elkiesGroup_iff {g : SL(2, ℤ)} :
    g ∈ elkiesGroup ↔ (3 : ℤ) ∣ g 0 1 ∧ (21 : ℤ) ∣ g 1 0 := by
  change g ∈ Gamma0 7 ⊓ (Gamma 3 ⊔ Subgroup.zpowers (-1)) ↔ _
  rw [Subgroup.mem_inf, CongruenceSubgroup.mem_Gamma0_iff_dvd, mem_sup_pm_iff]
  constructor
  · rintro ⟨h7, h | h⟩
    · obtain ⟨_, hb, hc, _⟩ := mem_Gamma_iff_dvd.mp h
      have h := Int.lcm_dvd (Int.dvd_natAbs.mpr hc) (Int.dvd_natAbs.mpr h7)
      exact ⟨hb, Int.dvd_natAbs.mp ((Int.dvd_natCast (m := 21)).mpr h)⟩
    · obtain ⟨_, hb, hc, _⟩ := mem_Gamma_iff_dvd.mp h
      simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, dvd_neg] at hb hc
      have h := Int.lcm_dvd (Int.dvd_natAbs.mpr hc) (Int.dvd_natAbs.mpr h7)
      exact ⟨hb, Int.dvd_natAbs.mp ((Int.dvd_natCast (m := 21)).mpr h)⟩
  · rintro ⟨hb, hc⟩
    refine ⟨dvd_trans (by decide : (7 : ℤ) ∣ 21) hc, ?_⟩
    have hc3 := dvd_trans (by decide : (3 : ℤ) ∣ 21) hc
    have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hb
    have hc' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hc3
    have hd := congrArg (fun x : ℤ => (x : ZMod 3)) g.property
    rw [Matrix.det_fin_two] at hd
    push_cast at hd
    change ((g 0 0 : ZMod 3) * (g 1 1 : ZMod 3) -
      (g 0 1 : ZMod 3) * (g 1 0 : ZMod 3)) = 1 at hd
    rw [hb', hc', mul_zero, sub_zero] at hd
    have check : ∀ a d : ZMod 3, a * d = 1 →
        a = 1 ∧ d = 1 ∨ a = -1 ∧ d = -1 := by decide
    rcases check _ _ hd with h | h
    · exact Or.inl (Gamma_mem.mpr ⟨h.1, hb', hc', h.2⟩)
    · apply Or.inr
      apply Gamma_mem.mpr
      simpa only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg,
        h.1, h.2, hb', hc', neg_neg, neg_zero] using
        (show (1 : ZMod 3) = 1 ∧ (0 : ZMod 3) = 0 ∧
          (0 : ZMod 3) = 0 ∧ (1 : ZMod 3) = 1 from ⟨rfl, rfl, rfl, rfl⟩)

private theorem conj_toR :
    (toR (Gamma0 63)).map (MulAut.conj (Dm 3)).toMonoidHom = toR elkiesGroup := by
  apply le_antisymm
  · rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨g, hg, rfl⟩ := mem_toR.mp hY
    obtain ⟨k, hk⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hg
    have ht : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using g.property
    have ht' : g 0 0 * g 1 1 - (3 * g 0 1) * (21 * k) = 1 := by
      rw [hk] at ht
      linear_combination ht
    let h := mkSL (g 0 0) (3 * g 0 1) (21 * k) (g 1 1) ht'
    have hconj : (MulAut.conj (Dm 3)).toMonoidHom (ofZ g) = ofZ h := by
      apply Subtype.ext
      change ((MulAut.conj (Dm 3) (ofZ g) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
      rw [coe_conj_Dm (by decide) (coe_ofZ g), coe_ofZ_mkSL, hk]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      ring
    rw [hconj]
    apply ofZ_mem_toR
    exact mem_elkiesGroup_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := mem_elkiesGroup_iff.mp hg
    have ht : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using g.property
    have ht' : g 0 0 * g 1 1 - j * (63 * k) = 1 := by
      rw [hj, hk] at ht
      linear_combination ht
    let h := mkSL (g 0 0) j (63 * k) (g 1 1) ht'
    refine ⟨ofZ h, ofZ_mem_toR (CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr ⟨k, rfl⟩), ?_⟩
    apply Subtype.ext
    have he := coe_conj_Dm (M := 3) (by decide) (coe_ofZ_mkSL (a := g 0 0) (b := j)
      (c := 63 * k) (d := g 1 1) ht')
    change ((MulAut.conj (Dm 3) (ofZ h) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
    rw [he, coe_ofZ g, hj, hk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

/-- Reduction modulo three, with scalar signs removed. -/
abbrev ModThreeProjective := SL(2, ZMod 3) ⧸
  Subgroup.zpowers (-1 : SL(2, ZMod 3))

private def reduceThree : SL(2, ℤ) →* ModThreeProjective :=
  (QuotientGroup.mk' _).comp (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)))

/-- The reduction of `Γ₀(7)` onto the projective level-three group. -/
def reductionOnGamma0Seven : Gamma0 7 →* ModThreeProjective :=
  reduceThree.comp (Gamma0 7).subtype

theorem reductionOnGamma0Seven_surjective :
    Function.Surjective reductionOnGamma0Seven := by
  intro t
  obtain ⟨g, rfl⟩ := (show Function.Surjective reduceThree from
    mk'_comp_map_intCast_zmod_surjective) t
  have hall : g ∈ Gamma 3 ⊔ Gamma 7 := by
    rw [← Gamma_gcd_eq_sup, show Nat.gcd 3 7 = 1 by decide, Gamma_one_top]
    exact Subgroup.mem_top _
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hall
  have ha' : reduceThree a = 1 := by
    have hk : a ∈ reduceThree.ker := by
      rw [show reduceThree.ker = _ from ker_mk'_comp_map_intCast_zmod]
      exact Subgroup.mem_sup_left ha
    exact hk
  refine ⟨⟨b, Gamma_le_Gamma0 7 hb⟩, ?_⟩
  change reduceThree b = reduceThree g
  rw [← hab, map_mul, ha', one_mul]

theorem reductionOnGamma0Seven_ker :
    reductionOnGamma0Seven.ker = elkiesGroup.subgroupOf (Gamma0 7) := by
  ext g
  change (g : SL(2, ℤ)) ∈ reduceThree.ker ↔ (g : SL(2, ℤ)) ∈ elkiesGroup
  rw [show reduceThree.ker = _ from ker_mk'_comp_map_intCast_zmod, elkiesGroup, Subgroup.mem_inf]
  exact ⟨fun h => ⟨g.property, h⟩, And.right⟩

theorem modThreeProjective_card : Nat.card ModThreeProjective = 12 := by
  let H := Subgroup.zpowers (-1 : SL(2, ZMod 3))
  have hneg : (-1 : SL(2, ZMod 3)) ≠ 1 := by
    intro he
    have h := congrArg (fun g : SL(2, ZMod 3) => g 0 0) he
    have hbad : (-1 : ZMod 3) = 1 := by simpa [SpecialLinearGroup.coe_neg] using h
    exact (by decide : (-1 : ZMod 3) ≠ 1) hbad
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have horder : orderOf (-1 : SL(2, ZMod 3)) = 2 := by
    apply orderOf_eq_prime _ hneg
    simp [pow_two]
  have hc : Nat.card H = 2 := (Nat.card_zpowers _).trans horder
  have hm := H.card_mul_index
  rw [hc, Matrix.card_SL_field, Fin.prod_univ_two, ZMod.card] at hm
  norm_num at hm
  change H.index = 12
  omega

/-- The integral subgroup in Elkies's construction has index twelve in `Γ₀(7)`. -/
theorem elkiesGroup_relIndex : elkiesGroup.relIndex (Gamma0 7) = 12 := by
  rw [Subgroup.relIndex, ← reductionOnGamma0Seven_ker]
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
    reductionOnGamma0Seven_surjective).toEquiv).trans modThreeProjective_card

private theorem elkiesGroup_le : elkiesGroup ≤ Gamma0 7 := inf_le_left

private noncomputable def scaleThree : PSL(2, ℝ) :=
  (Dm 3 : SL(2, ℝ))

theorem elkiesGroup_projective_conjugation :
    ConjAct.toConjAct scaleThree • Analytic.projectiveGroup (Gamma0 63) =
      Analytic.projectiveGroup elkiesGroup := by
  let π := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  have hs : π (Dm 3) = scaleThree := rfl
  have hc : π.comp (MulAut.conj (Dm 3)).toMonoidHom =
      (MulAut.conj scaleThree).toMonoidHom.comp π := by
    ext x
    simp [MulAut.conj_apply, hs]
  have h := congrArg (Subgroup.map π) conj_toR
  simp only [Subgroup.map_map] at h
  rw [hc, ← Subgroup.map_map] at h
  have project (H : Subgroup SL(2, ℤ)) : (toR H).map π = Analytic.projectiveGroup H := by
    rw [toR, Subgroup.map_map]
    rfl
  rw [project, project] at h
  have he : MulDistribMulAction.toMonoidEnd (ConjAct PSL(2, ℝ)) PSL(2, ℝ)
      (ConjAct.toConjAct scaleThree) = (MulAut.conj scaleThree).toMonoidHom := by
    ext x
    exact ConjAct.toConjAct_smul_eq_mulAut_conj scaleThree x
  rw [Subgroup.pointwise_smul_def, he]
  exact h

/-- The diagonal conjugation identifies the two compactified complex quotients. -/
noncomputable def elkiesCurveEquiv :
    Analytic.Curve (Gamma0 63) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Analytic.Curve elkiesGroup :=
  Subgroup.CompactifiedQuotient.conjBiholomorph elkiesGroup_projective_conjugation

theorem elkiesGroup_projective_relIndex :
    (Analytic.projectiveGroup elkiesGroup).relIndex
      (Analytic.projectiveGroup (Gamma0 7)) = 12 := by
  have hsign : (-1 : SL(2, ℤ)) ∈ elkiesGroup := by
    rw [mem_elkiesGroup_iff]
    simp [SpecialLinearGroup.coe_neg]
  change (elkiesGroup.map sl2zToPSL2R).relIndex ((Gamma0 7).map sl2zToPSL2R) = 12
  rw [Subgroup.relIndex_map_map, sl2zToPSL2R_ker,
    sup_eq_left.mpr (center_le_iff_neg_one_mem.mpr hsign),
    sup_eq_left.mpr (center_le_iff_neg_one_mem.mpr (neg_one_mem_Gamma0 (N := 7)))]
  exact elkiesGroup_relIndex

private theorem projective_elkiesGroup_le :
    Analytic.projectiveGroup elkiesGroup ≤ Analytic.projectiveGroup (Gamma0 7) :=
  Subgroup.map_mono elkiesGroup_le

private instance : (Analytic.projectiveGroup elkiesGroup).IsFiniteRelIndex
    (Analytic.projectiveGroup (Gamma0 7)) :=
  ⟨by rw [elkiesGroup_projective_relIndex]; decide⟩

instance elkiesGroup_projective_normal :
    ((Analytic.projectiveGroup elkiesGroup).subgroupOf
      (Analytic.projectiveGroup (Gamma0 7))).Normal := by
  have hn : (elkiesGroup.subgroupOf (Gamma0 7)).Normal := by
    rw [← reductionOnGamma0Seven_ker]
    infer_instance
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer projective_elkiesGroup_le).mpr
  change (Gamma0 7).map sl2zToPSL2R ≤ Subgroup.normalizer (elkiesGroup.map sl2zToPSL2R)
  exact (Subgroup.map_mono (Subgroup.le_normalizer_of_normal_subgroupOf elkiesGroup_le)).trans
    (Subgroup.le_normalizer_map sl2zToPSL2R)

open TauCeti.RiemannSurface

/-- The analytic quotient map to `X₀(7)` in Elkies's construction. -/
noncomputable def elkiesCover :
    FiniteHolomorphicMap (Analytic.Curve elkiesGroup) (Analytic.Curve (Gamma0 7)) :=
  TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap projective_elkiesGroup_le

theorem elkiesCover_degree : degree elkiesCover = 12 := by
  change degree (Subgroup.compactifiedQuotientMap projective_elkiesGroup_le) = 12
  rw [Subgroup.degree_compactifiedQuotientMap]
  exact elkiesGroup_projective_relIndex

end Paper60.Level63
