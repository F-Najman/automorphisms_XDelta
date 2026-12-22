import FibreUnramified
import FibreLevelOne
import Definitions.Def_CuspForm_HeckeOperatorFormsGammaH
import Theorems.Thm_AlgebraicCurve_Place_sum_ramificationIndexAlong_mul_inertiaDegAlong
import Theorems.Thm_AlgebraicCurve_hasPrincipalDivisors_of_transcendental
import Theorems.Thm_AlgebraicCurve_Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint
import Theorems.Thm_AlgebraicCurve_Place_isRational_of_isAlgClosed
import Theorems.Thm_AddCommGroup_nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq
import Theorems.Thm_AddCommGroup_natCard_torsionOrbit_gammaH_eq_index

/-!
# The degree of `j` on `F_H`

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026); the "next lemma" of the
finite-fibre note.

`degree_eq_card_markings`: for `M ≥ 2` and every `a ≠ 0, 1728`,
`[F_H : ℚbar(j)] = |XH E_a(ℚbar) M H|`, the number of markings `±H·Q` of `E_a`. The proof applies
FLT's fundamental identity `Σ_{v | a} e_v f_v = [F_H : ℚbar(j)]` to `ℚbar(X) → F_H`, `X ↦ j`, with
`f_v = 1` (rational places), `e_v = 1` (`finite_fibre_unramified`) and
`#{v | a} = |markings|` (`finite_fibre`).

`degree_eq_index`: `[F_H : ℚbar(j)] = [SL₂(ℤ) : ±Γ_H]`, via `E(ℚbar)[M] ≅ (ℤ/M)²` (FLT
`card_torsion_of_isAlgClosed`, `nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq`) and
FLT's count of the `±H`-orbits (`natCard_torsionOrbit_gammaH_eq_index`). This is equality in FLT's
bound `finrank_adjoin_jqModC_qExpFunctionFieldC_le_index`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve Polynomial

noncomputable section

namespace Paper60.Descent

local notation "ℚbar" => AlgebraicClosure ℚ

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem jBar_transcendental : Transcendental ℚbar (jBar M H) :=
  (transcendental_algebraMap_iff
    (algebraMap (xHFunctionFieldBar M H) (LaurentSeries ℚbar)).injective).1
    (ModularCurve.transcendental_jqModC ℚbar)

theorem finiteDimensional_jBar :
    FiniteDimensional (IntermediateField.adjoin ℚbar {jBar M H}) (xHFunctionFieldBar M H) := by
  have key : ∀ (F' : IntermediateField ℚbar (LaurentSeries ℚbar)),
      F' = qExpFunctionFieldC ℚbar (CohCarrier.GammaH M H) →
      ∀ y : F', (y : LaurentSeries ℚbar) = jqModC ℚbar →
        FiniteDimensional (IntermediateField.adjoin ℚbar ({y} : Set F')) F' := by
    intro F' hF y hy
    subst hF
    exact (ModularCurve.finiteDimensional_and_finrank_adjoin_jqModC_qExpFunctionFieldC_le_index ℚbar
      (CohCarrier.GammaH M H) (ModularCurve.translation_mem_GammaH M H) (CohCarrier.GammaH M H)
      le_rfl (fun γ hγ => Or.inl hγ) y hy).1
  exact key _ (xHFunctionFieldBar_eq M H) (jBar M H) rfl

/-- `ℚbar(X) → F_H`, `X ↦ j`. -/
def jEmb : RatFunc ℚbar →ₐ[ℚbar] xHFunctionFieldBar M H :=
  (IntermediateField.adjoin ℚbar {jBar M H}).val.comp
    (RatFunc.algEquivOfTranscendental (jBar M H) (jBar_transcendental M H)).toAlgHom

theorem jEmb_X : jEmb M H RatFunc.X = jBar M H := by
  simp [jEmb]

theorem jEmb_comp_symm (y : IntermediateField.adjoin ℚbar {jBar M H}) :
    jEmb M H ((RatFunc.algEquivOfTranscendental (jBar M H) (jBar_transcendental M H)).symm y) =
      (y : xHFunctionFieldBar M H) := by
  simp [jEmb]

theorem jEmb_isIntegral : (jEmb M H).toRingHom.IsIntegral := by
  haveI := finiteDimensional_jBar M H
  set e := RatFunc.algEquivOfTranscendental (jBar M H) (jBar_transcendental M H) with he
  intro f
  haveI : Algebra.IsIntegral (IntermediateField.adjoin ℚbar {jBar M H}) (xHFunctionFieldBar M H) :=
    Algebra.IsIntegral.of_finite _ _
  obtain ⟨p, hpm, hp⟩ :=
    (Algebra.IsIntegral.isIntegral f : IsIntegral (IntermediateField.adjoin ℚbar {jBar M H}) f)
  refine ⟨p.map (e.symm : IntermediateField.adjoin ℚbar {jBar M H} →+* RatFunc ℚbar),
    hpm.map _, ?_⟩
  rw [eval₂_map]
  convert hp using 2
  exact RingHom.ext fun y => jEmb_comp_symm M H y

theorem finrankAlong_jEmb :
    finrankAlong ℚbar (jEmb M H) =
      Module.finrank (IntermediateField.adjoin ℚbar {jBar M H}) (xHFunctionFieldBar M H) := by
  letI := algebraAlong (jEmb M H)
  set e := RatFunc.algEquivOfTranscendental (jBar M H) (jBar_transcendental M H) with he
  show Module.finrank (RatFunc ℚbar) (xHFunctionFieldBar M H) = _
  refine (Algebra.finrank_eq_of_equiv_equiv (e.symm.toRingEquiv) (RingEquiv.refl _) ?_).symm
  exact RingHom.ext fun y => jEmb_comp_symm M H y

theorem jEmb_finiteAlong : FiniteAlong ℚbar (jEmb M H) := by
  haveI := finiteDimensional_jBar M H
  show letI := algebraAlong (jEmb M H); Module.Finite (RatFunc ℚbar) (xHFunctionFieldBar M H)
  letI := algebraAlong (jEmb M H)
  apply Module.finite_of_finrank_pos
  have h := finrankAlong_jEmb M H
  unfold finrankAlong at h
  rw [h]
  exact Module.finrank_pos

theorem jEmb_separableAlong : SeparableAlong ℚbar (jEmb M H) := by
  show letI := algebraAlong (jEmb M H); Algebra.IsSeparable (RatFunc ℚbar) (xHFunctionFieldBar M H)
  letI := algebraAlong (jEmb M H)
  haveI : Module.Finite (RatFunc ℚbar) (xHFunctionFieldBar M H) := jEmb_finiteAlong M H
  haveI : Algebra.IsAlgebraic (RatFunc ℚbar) (xHFunctionFieldBar M H) :=
    Algebra.IsAlgebraic.of_finite _ _
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

theorem hasPrincipalDivisors_F : HasPrincipalDivisors ℚbar (xHFunctionFieldBar M H) := by
  haveI := finiteDimensional_jBar M H
  exact hasPrincipalDivisors_of_transcendental ℚbar (jBar M H) (jBar_transcendental M H)

variable (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
include κ in
/-- **The degree of `j`**: `[F_H : ℚbar(j)]` is the number of markings of `E_a`, for every
`a ≠ 0, 1728`. -/
theorem degree_eq_card_markings (hM2 : 2 ≤ M) {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728) :
    Module.finrank (IntermediateField.adjoin ℚbar {jBar M H}) (xHFunctionFieldBar M H) =
      Nat.card (Marking M H a) := by
  haveI := hasPrincipalDivisors_F M H
  set φ := jEmb M H with hφdef
  have hφ := jEmb_isIntegral M H
  have hFI := Place.sum_ramificationIndexAlong_mul_inertiaDegAlong φ hφ (jEmb_finiteAlong M H)
    (jEmb_separableAlong M H) (RationalFunctionField.placeOfPoint ℚbar a)
  have hφa : φ (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a) =
      jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) a := by
    rw [map_sub, hφdef, jEmb_X, AlgHom.commutes]
  have hord1 : (RationalFunctionField.placeOfPoint ℚbar a).ord
      (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a) = 1 := by
    rw [show RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a =
        algebraMap ℚbar[X] (RatFunc ℚbar) (X - C a) by
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C],
      RationalFunctionField.placeOfPoint_eq_ofHeightOneSpectrum]
    exact RationalFunctionField.ord_ofHeightOneSpectrum_of_span _ (X_sub_C_ne_zero a)
      (RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal _ _)
  have hepos : ∀ w : Place ℚbar (xHFunctionFieldBar M H),
      0 < Place.ramificationIndexAlong φ w := by
    intro w
    letI := algebraAlong φ
    haveI := isScalarTower_along φ
    haveI := isIntegral_along φ hφ
    exact Place.ramificationIndex_pos w
  -- Membership in the fibre is lying over `a`.
  have hfib : ∀ w : Place ℚbar (xHFunctionFieldBar M H),
      w ∈ Place.fiberAlong φ hφ (RationalFunctionField.placeOfPoint ℚbar a) ↔ IsOver M H a w := by
    intro w
    rw [Place.mem_fiberAlong]
    have hord := Place.ord_restrictAlong φ hφ w (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a)
    rw [hφa] at hord
    constructor
    · intro h
      unfold IsOver
      rw [hord, h, hord1, mul_one]
      exact_mod_cast hepos w
    · intro h
      apply ratFunc_place_of_ord_pos a
      unfold IsOver at h
      rw [hord] at h
      have he := hepos w
      by_contra hle
      push_neg at hle
      have : (Place.ramificationIndexAlong φ w : ℤ) *
          (w.restrictAlong φ hφ).ord (RatFunc.X - algebraMap ℚbar (RatFunc ℚbar) a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      omega
  -- Each place in the fibre contributes `1`.
  have hone : ∀ w ∈ Place.fiberAlong φ hφ (RationalFunctionField.placeOfPoint ℚbar a),
      (Place.ramificationIndexAlong φ w : ℤ) * (w.inertiaDegAlong φ hφ : ℤ) = 1 := by
    intro w hw
    have hover := (hfib w).1 hw
    have he : (Place.ramificationIndexAlong φ w : ℤ) = 1 := by
      rw [Place.ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint φ hφ w a
        (Place.mem_fiberAlong.1 hw)]
      have h1 := finite_fibre_unramified M H κ hM2 ha0 ha1 ⟨w, hover⟩
      rw [← h1]
      congr 1
      rw [hφdef, jEmb_X]
    have hf : w.inertiaDegAlong φ hφ = 1 := by
      unfold Place.inertiaDegAlong
      letI := algebraAlong φ
      haveI := isScalarTower_along φ
      haveI := isIntegral_along φ hφ
      haveI : Module.Finite (RatFunc ℚbar) (xHFunctionFieldBar M H) := jEmb_finiteAlong M H
      have h := Place.deg_restrict_mul_inertiaDeg (F := RatFunc ℚbar) w
      rw [Place.deg_eq_one_of_isRational (Place.isRational_of_isAlgClosed w)] at h
      exact Nat.eq_one_of_mul_eq_one_left h
    rw [he, hf]
    norm_num
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one,
    finrankAlong_jEmb] at hFI
  have hcard : (Place.fiberAlong φ hφ (RationalFunctionField.placeOfPoint ℚbar a)).card =
      Nat.card (PlaceOver M H a) := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight hfib)
  obtain ⟨π, -⟩ := finite_fibre M H κ hM2 ha0 ha1
  have := Nat.card_congr π
  omega

open scoped Classical in
include κ in
/-- **`[F_H : ℚbar(j)] = [SL₂(ℤ) : ±Γ_H]`.** -/
theorem degree_eq_index (hM2 : 2 ≤ M) :
    Module.finrank (IntermediateField.adjoin ℚbar {jBar M H}) (xHFunctionFieldBar M H) =
      (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1)).index := by
  have ha0 : (1 : ℚbar) ≠ 0 := one_ne_zero
  have ha1 : (1 : ℚbar) ≠ 1728 := by norm_num
  rw [degree_eq_card_markings M H κ hM2 ha0 ha1]
  have hcard : ∀ d : ℕ, d ∣ M → Nat.card (Submodule.torsionBy ℤ
      ((fibreCurve (1 : ℚbar)).baseChange ℚbar).toAffine.Point d) = d ^ 2 := by
    intro d hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact NeZero.ne M (Nat.eq_zero_of_zero_dvd hd)
    exact WeierstrassCurve.card_torsion_of_isAlgClosed (K := ℚbar) (fibreCurve 1)
      (Nat.cast_ne_zero.2 hd0)
  obtain ⟨e⟩ := AddCommGroup.nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq
    (NeZero.ne M) hcard
  exact AddCommGroup.natCard_torsionOrbit_gammaH_eq_index M H e

end Paper60.Descent

#print axioms Paper60.Descent.degree_eq_card_markings
#print axioms Paper60.Descent.degree_eq_index
