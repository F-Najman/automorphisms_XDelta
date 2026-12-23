import FibreRed
import Theorems.Thm_AlgebraicCurve_RationalFunctionField_eq_placeOfPoint_or_eq_placeInfty
import Theorems.Thm_AlgebraicCurve_RationalFunctionField_ord_placeInfty_algebraMap
import Theorems.Thm_AlgebraicCurve_RationalFunctionField_ord_ofHeightOneSpectrum_of_span

/-!
# The finite fibres at level one

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item R1 of
`queue/HANDOFF.md`.

At level `M = 1`:

* `exists_levelOne_equiv`: `F_H ≅ ℚbar(X)` with `j ↦ X` (FLT's degree bound `[F_H : ℚbar(j)] ≤ 1`,
  as in `LevelOne.lean`, whose proof is copied here);
* `levelOne_fibre`: over every `a ∈ ℚbar` there is exactly one place of `F_H`, with
  `ord_v(j - a) = 1`; there is exactly one marking (the class of the origin, the only point of
  exact order `1`), so the places over `a` and the markings are in bijection; the diamonds are
  trivial.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve Polynomial

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD
  (exists_algHom_apply_eq)
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH)

local notation "ℚbar" => AlgebraicClosure ℚ

variable (H : Subgroup (ZMod 1)ˣ)

/-- **`F_H = ℚbar(j)` at level one.** -/
theorem exists_levelOne_equiv :
    ∃ e : xHFunctionFieldBar 1 H ≃ₐ[ℚbar] RatFunc ℚbar, e (jBar 1 H) = RatFunc.X := by
  classical
  let Fq := qExpFunctionFieldC ℚbar (CohCarrier.GammaH 1 H)
  have hFa := xHFunctionFieldBar_eq 1 H
  have htop : CohCarrier.GammaH 1 H = ⊤ := by
    refine eq_top_iff.2 (le_trans ?_ (ModularCurve.Gamma1_le_GammaH 1 H))
    intro A _
    rw [CongruenceSubgroup.Gamma1_mem]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  haveI : (CohCarrier.GammaH 1 H).FiniteIndex := by rw [htop]; infer_instance
  have hxmem : jqModC ℚbar ∈ Fq :=
    IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
  let x : Fq := ⟨_, hxmem⟩
  obtain ⟨hfin, hdeg⟩ :=
    ModularCurve.finiteDimensional_and_finrank_adjoin_jqModC_qExpFunctionFieldC_le_index ℚbar
      (CohCarrier.GammaH 1 H) (ModularCurve.translation_mem_GammaH 1 H) (CohCarrier.GammaH 1 H)
      le_rfl (fun γ hγ => Or.inl hγ) x rfl
  have hidx : (CohCarrier.GammaH 1 H).index = 1 := by rw [htop, Subgroup.index_top]
  rw [hidx] at hdeg
  have hgenx : IntermediateField.adjoin ℚbar ({x} : Set Fq) = ⊤ := by
    haveI := hfin
    have hpos : 0 < Module.finrank (IntermediateField.adjoin ℚbar ({x} : Set Fq)) Fq :=
      Module.finrank_pos
    exact IntermediateField.finrank_eq_one_iff_eq_top.1 (le_antisymm hdeg hpos)
  have hxtr : Transcendental ℚbar x :=
    (transcendental_algebraMap_iff (algebraMap Fq (LaurentSeries ℚbar)).injective).1
      (ModularCurve.transcendental_jqModC ℚbar)
  obtain ⟨ι, hι⟩ := exists_algHom_apply_eq x hxtr hgenx (RatFunc.X : RatFunc ℚbar)
    RatFunc.transcendental_X
  have hsurj : Function.Surjective ι := by
    have hle : (⊤ : IntermediateField ℚbar (RatFunc ℚbar)) ≤ ι.fieldRange := by
      rw [← RatFunc.adjoin_X, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨x, hι⟩
    intro f
    obtain ⟨y, hy⟩ := hle (IntermediateField.mem_top (x := f))
    exact ⟨y, hy⟩
  let eι : Fq ≃ₐ[ℚbar] RatFunc ℚbar := AlgEquiv.ofBijective ι ⟨ι.toRingHom.injective, hsurj⟩
  refine ⟨(IntermediateField.equivOfEq hFa).trans eι, ?_⟩
  have hj : IntermediateField.equivOfEq hFa (jBar 1 H) = x := Subtype.ext rfl
  rw [AlgEquiv.trans_apply, hj]
  exact hι

open scoped Classical in
/-- The places of `ℚbar(X)` where `X - a` vanishes. -/
theorem ratFunc_place_of_ord_pos (a : ℚbar) (w : Place ℚbar (RatFunc ℚbar))
    (hw : 0 < w.ord (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a)) :
    w = RationalFunctionField.placeOfPoint ℚbar a := by
  have hXa : ∀ c : ℚbar, RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) c =
      algebraMap ℚbar[X] (RatFunc ℚbar) (X - C c) := by
    intro c
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hord1 : ∀ c : ℚbar, (RationalFunctionField.placeOfPoint ℚbar c).ord
      (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) c) = 1 := by
    intro c
    rw [hXa, RationalFunctionField.placeOfPoint_eq_ofHeightOneSpectrum]
    exact RationalFunctionField.ord_ofHeightOneSpectrum_of_span _ (X_sub_C_ne_zero c)
      (RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal _ _)
  rcases AlgebraicCurve.RationalFunctionField.eq_placeOfPoint_or_eq_placeInfty ℚbar w with
    ⟨b, rfl⟩ | rfl
  · by_contra hne
    have hab : a ≠ b := fun h => hne (by rw [h])
    have hb : 0 < (RationalFunctionField.placeOfPoint ℚbar b).ord
        (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) b) := by
      rw [hord1]
      norm_num
    obtain ⟨m1, hm1⟩ := Place.mem_and_maximal_of_ord_pos _ hw
    obtain ⟨m2, hm2⟩ := Place.mem_and_maximal_of_ord_pos _ hb
    have hsub := Ideal.sub_mem _ hm2 hm1
    apply (IsLocalRing.mem_maximalIdeal _).1 hsub
    refine IsUnit.of_mul_eq_one
      ⟨algebraMap ℚbar (RatFunc ℚbar) (a - b)⁻¹, Place.algebraMap_mem' _ _⟩ ?_
    apply Subtype.ext
    show ((RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) b) -
        (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a)) *
        algebraMap ℚbar (RatFunc ℚbar) (a - b)⁻¹ = 1
    rw [show (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) b) -
        (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a) = algebraMap ℚbar (RatFunc ℚbar) (a - b) by
      rw [map_sub]; ring, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.2 hab), map_one]
  · exfalso
    rw [hXa, AlgebraicCurve.RationalFunctionField.ord_placeInfty_algebraMap (X_sub_C_ne_zero a),
      natDegree_X_sub_C] at hw
    norm_num at hw

open scoped Classical in
/-- **R1. The finite fibres at level one.** -/
theorem levelOne_fibre (a : ℚbar) :
    (∃! v : Place ℚbar (xHFunctionFieldBar 1 H), IsOver 1 H a v) ∧
    (∀ v : Place ℚbar (xHFunctionFieldBar 1 H), IsOver 1 H a v →
      v.ord (jBar 1 H - algebraMap ℚbar (xHFunctionFieldBar 1 H) a) = 1) ∧
    (Nonempty (Marking 1 H a) ∧ ∀ s s' : Marking 1 H a, s = s') ∧
    Nonempty (PlaceOver 1 H a ≃ Marking 1 H a) ∧
    ∀ u : (ZMod 1)ˣ, diamondAutHBar 1 H u = 1 := by
  obtain ⟨e, he⟩ := exists_levelOne_equiv H
  have heA : ∀ c : ℚbar, e.toRingEquiv (algebraMap ℚbar (xHFunctionFieldBar 1 H) c) =
      algebraMap ℚbar (RatFunc ℚbar) c := fun c => e.commutes c
  set E := Place.congrEquiv e.toRingEquiv heA with hE
  have hmap : e.toRingEquiv (jBar 1 H - algebraMap ℚbar (xHFunctionFieldBar 1 H) a) =
      RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a := by
    rw [map_sub, heA]
    congr 1
  have hord : ∀ v : Place ℚbar (xHFunctionFieldBar 1 H),
      (E v).ord (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a) =
        v.ord (jBar 1 H - algebraMap ℚbar (xHFunctionFieldBar 1 H) a) := by
    intro v
    rw [← hmap]
    exact Place.ord_congrRingEquiv e.toRingEquiv heA v _
  have hord1 : (RationalFunctionField.placeOfPoint ℚbar a).ord
      (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a) = 1 := by
    rw [show RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a =
        algebraMap ℚbar[X] (RatFunc ℚbar) (X - C a) by
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C],
      RationalFunctionField.placeOfPoint_eq_ofHeightOneSpectrum]
    exact RationalFunctionField.ord_ofHeightOneSpectrum_of_span _ (X_sub_C_ne_zero a)
      (RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal _ _)
  have hover : ∀ v : Place ℚbar (xHFunctionFieldBar 1 H), IsOver 1 H a v →
      E v = RationalFunctionField.placeOfPoint ℚbar a := fun v hv =>
    ratFunc_place_of_ord_pos a (E v) (by rw [hord]; exact hv)
  set v₀ := E.symm (RationalFunctionField.placeOfPoint ℚbar a) with hv₀
  have hv₀E : E v₀ = RationalFunctionField.placeOfPoint ℚbar a := E.apply_symm_apply _
  have hv₀ord : v₀.ord (jBar 1 H - algebraMap ℚbar (xHFunctionFieldBar 1 H) a) = 1 := by
    rw [← hord, hv₀E, hord1]
  have hv₀over : IsOver 1 H a v₀ := by
    unfold IsOver
    rw [hv₀ord]
    norm_num
  have huniq : ∀ v, IsOver 1 H a v → v = v₀ := fun v hv =>
    E.injective ((hover v hv).trans hv₀E.symm)
  -- The markings.
  have hmark : ∀ s : Marking 1 H a, s = ⟨orb H 0, 0, addOrderOf_zero, rfl⟩ := by
    intro s
    obtain ⟨P, hP, hsP⟩ := s.2
    apply Subtype.ext
    rw [hsP, AddMonoid.addOrderOf_eq_one_iff.1 hP]
  have hplace : ∀ v v' : PlaceOver 1 H a, v = v' := fun v v' =>
    Subtype.ext ((huniq v.1 v.2).trans (huniq v'.1 v'.2).symm)
  refine ⟨⟨v₀, hv₀over, huniq⟩, fun v hv => by rw [huniq v hv, hv₀ord],
    ⟨⟨⟨orb H 0, 0, addOrderOf_zero, rfl⟩⟩, fun s s' => (hmark s).trans (hmark s').symm⟩,
    ⟨⟨fun _ => ⟨orb H 0, 0, addOrderOf_zero, rfl⟩, fun _ => ⟨v₀, hv₀over⟩,
      fun v => hplace _ _, fun s => ((hmark s).symm)⟩⟩, fun u => ?_⟩
  apply diamondAutHBar_eq_one_of_mem
  rw [Subsingleton.elim u 1]
  exact H.one_mem

end Paper60.Descent

#print axioms Paper60.Descent.exists_levelOne_equiv
#print axioms Paper60.Descent.levelOne_fibre
