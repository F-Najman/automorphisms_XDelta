import CheckLevelGroup
import Definitions.Def_ModularForm_HeckeOperator
import Definitions.Def_ModularCurve_XHHeckeOperator
import Theorems.Thm_ModularCurve_ComplexPlaceDictionaryOf_heckeDivHBar_single_pt
import HeckeDivisor
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine

/-! The weighted analytic Hecke divisor agrees on interior points with the transpose of the
native complex Hecke correspondence. -/

namespace Paper60.OggPort

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup NormalizerLean
open Paper60.Hecke Paper60.GonalityBridge Subgroup Subgroup.CompactifiedQuotient
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface MulAction
open scoped Manifold MatrixGroups Pointwise UpperHalfPlane

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local instance : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩

local notation "G" => Analytic.projectiveGroup (gammaDelta N Δ)
local notation "S" => Analytic.projectiveGroup (sourceGroup N ℓ Δ)

omit [NeZero N] in
theorem heckeSourceGroup (hg : ¬ ℓ ∣ N) :
    sourceGroup N ℓ Δ = CohCarrier.GammaH N Δ ⊓ Gamma0 (N * ℓ) := by
  have hc : IsCoprime (N : ℤ) (ℓ : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg).symm
  rw [(gammaH_eq_gammaDelta N Δ)]
  ext γ
  change (γ ∈ gammaDelta N Δ ∧ γ ∈ Gamma0 ℓ) ↔
    γ ∈ gammaDelta N Δ ∧ γ ∈ Gamma0 (N * ℓ)
  simp only [CongruenceSubgroup.mem_Gamma0_iff_dvd, Nat.cast_mul]
  constructor
  · rintro ⟨h, h₅⟩
    exact ⟨h, hc.mul_dvd
      (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp (gammaDelta_le_gamma0 _ _ h)) h₅⟩
  · rintro ⟨h, h₁₈₅⟩
    exact ⟨h, (dvd_mul_left (ℓ : ℤ) N).trans h₁₈₅⟩

theorem heckeDiagonalScale_smul (z : ℍ) :
    diagonalScale ℓ • z = ModularForm.heckeDiagMatrix ℓ • z := by
  have hpR : 0 < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  have hs : Real.exp (Real.log (ℓ : ℝ) / 2) = Real.sqrt (ℓ : ℝ) := by
    rw [← Real.log_sqrt hpR.le, Real.exp_log (Real.sqrt_pos.mpr hpR)]
  have heq : NormalizerLean.Dm ℓ = dilation (Real.log (ℓ : ℝ)) := by
    apply Subtype.ext
    rw [NormalizerLean.coe_Dm (Fact.out : ℓ.Prime).pos, coe_dilation, Real.exp_neg, hs]
  apply UpperHalfPlane.ext
  rw [diagonalScale, heq, UpperHalfPlane.pslMk_smul,
    TauCeti.UpperHalfPlane.coe_dilation_smul, Real.exp_log hpR,
    ModularForm.coe_heckeDiagMatrix_smul (NeZero.ne ℓ)]
  norm_num

omit [NeZero N] in
theorem heckeFirstProjection_interior (z : ℍ) :
    firstProjection N ℓ Δ (ofQuotient (Γ := S) (Quotient.mk'' z)) =
      ofQuotient (Γ := G) (Quotient.mk'' z) :=
  rfl

omit [NeZero N] in
theorem heckeSecondProjection_interior (hg : ¬ ℓ ∣ N) (z : ℍ) :
    secondProjection N ℓ Δ hg (ofQuotient (Γ := S) (Quotient.mk'' z)) =
      ofQuotient (Γ := G) (Quotient.mk'' (ModularForm.heckeDiagMatrix ℓ • z)) := by
  change ofQuotient (Quotient.mk'' (diagonalScale ℓ • z)) = _
  rw [heckeDiagonalScale_smul]

open ModularCurve

local notation "Γ₀" => CohCarrier.GammaH N Δ
local notation "Γℓ" => Γ₀ ⊓ Gamma0 (N * ℓ)
local notation "F₀" => xHFunctionField N Δ
local notation "Fℓ" => xHTopFunctionFieldC ℚ N Δ (N * ℓ)

open P2MW.S_ModularCurve_ComplexPlaceDictionaryOf_heckeDivHBar_single_pt in
omit [NeZero N] in
private theorem heckeSource_le_conjGL :
    Γℓ ≤ conjGL Γ₀ (ModularForm.heckeDiagMatrix ℓ) :=
  CohCarrier.GammaH_inf_Gamma0_le_conjGL N Δ ℓ

omit [NeZero N] [Fact ℓ.Prime] in
private theorem heckeTranslation_source : ModularGroup.T ∈ Γℓ := by
  refine ⟨translation_mem_GammaH N Δ, ?_⟩
  change ModularGroup.T ∈ Gamma0 (N * ℓ)
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  change ((N * ℓ : ℕ) : ℤ) ∣ 0
  exact dvd_zero _

omit [NeZero N] in
set_option linter.unusedSectionVars false in
/-- On the noncuspidal locus, the forgetful projection is restriction along FLT's α. -/
theorem heckeRestrictAlong_alpha
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γℓ Fℓ)
    (hα : HeckeAlphaHBarIntegral ℂ N Δ ℓ) (z : ℍ) :
    (D'.pt z).restrictAlong (heckeAlphaHBar ℂ N Δ ℓ) hα = D.pt z :=
  ComplexPlaceDictionaryOf.restrictAlong_pt_eq_pt_of_le
    (inf_le_left : Γℓ ≤ Γ₀) heckeTranslation_source rfl D D'
    (heckeAlphaHBar ℂ N Δ ℓ) (coe_heckeAlphaHBar N Δ ℓ) hα z

omit [NeZero N] in
/-- On the noncuspidal locus, the scaling projection is restriction along FLT's β. -/
theorem heckeRestrictAlong_beta
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γℓ Fℓ)
    (h₀ : HeckeBetaHDefined N Δ ℓ) (hβ : HeckeBetaHBarIntegral ℂ N Δ ℓ)
    (z : ℍ) :
    (D'.pt z).restrictAlong (heckeBetaHBar ℂ N Δ ℓ) hβ =
        D.pt (diagonalScale ℓ • z) ∧
      D'.ramification z * (D'.pt z).ramificationIndexAlong (heckeBetaHBar ℂ N Δ ℓ) =
        D.ramification (diagonalScale ℓ • z) := by
  rw [heckeDiagonalScale_smul]
  exact ComplexPlaceDictionaryOf.restrictAlong_pt_qExpand Γ₀ Γℓ
    (translation_mem_GammaH N Δ) heckeTranslation_source ℓ heckeSource_le_conjGL
    F₀ Fℓ D D' (heckeBetaHBar ℂ N Δ ℓ) (coe_heckeBetaHBar N Δ ℓ h₀) hβ z

omit [NeZero N] in
set_option linter.unusedSectionVars false in
private theorem heckeAlpha_ramification
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γℓ Fℓ)
    (hα : HeckeAlphaHBarIntegral ℂ N Δ ℓ) (z : ℍ) :
    D'.ramification z * (D'.pt z).ramificationIndexAlong (heckeAlphaHBar ℂ N Δ ℓ) =
      D.ramification z := by
  have hdiag : ModularForm.heckeDiagMatrix 1 = 1 := by
    ext i j
    rw [ModularForm.val_heckeDiagMatrix one_ne_zero]
    fin_cases i <;> fin_cases j <;> simp
  have hle : Γℓ ≤ conjGL Γ₀ (ModularForm.heckeDiagMatrix 1) := by
    intro g hg
    rw [hdiag]
    exact CongruenceSubgroup.mem_conjGL.mpr
      ⟨g, (inf_le_left : Γℓ ≤ Γ₀) hg, by simp⟩
  have h := (ComplexPlaceDictionaryOf.restrictAlong_pt_qExpand Γ₀ Γℓ
    (translation_mem_GammaH N Δ) heckeTranslation_source 1 hle F₀ Fℓ D D'
    (heckeAlphaHBar ℂ N Δ ℓ)
    (fun x => (coe_heckeAlphaHBar N Δ ℓ x).trans (qExpand_one_apply _).symm) hα z).2
  simpa [hdiag] using h

open P2MW.S_ModularCurve_ComplexPlaceDictionaryOf_heckeDivHBar_single_pt.ModularCurve.HeckeDivHBarSinglePt in

private theorem heckeAlpha_fibre_exhausts_interior
    (hg : ¬ ℓ ∣ N)
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γℓ Fℓ)
    (hα : HeckeAlphaHBarIntegral ℂ N Δ ℓ) (z : ℍ)
    (W : AlgebraicCurve.Place ℂ (laurentBaseChange ℂ Fℓ))
    (hW : W.restrictAlong (heckeAlphaHBar ℂ N Δ ℓ) hα = D.pt z) :
    ∃ t : ℍ, D'.pt t = W := by
  have : (Γℓ).FiniteIndex := by
    rw [← heckeSourceGroup (Δ := Δ) hg]
    unfold sourceGroup
    infer_instance
  apply ComplexPlaceDictionaryOf.exists_pt_eq_of_mem Γℓ heckeTranslation_source Fℓ
    rfl D' W (jX' N Δ ℓ) coeffEmb_jq_eq
  have hαj : heckeAlphaHBar ℂ N Δ ℓ (jX N Δ) =
      jX' N Δ ℓ := rfl
  rw [← hαj, ← mem_restrictAlong_iff (heckeAlphaHBar ℂ N Δ ℓ) hα, hW]
  exact jX_mem_pt N Δ D z

private theorem heckeRamification_eq_projective_stabilizer
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (hT : ModularGroup.T ∈ Γ)
    (D : ComplexPlaceDictionaryOf Γ (qExpFunctionFieldC ℚ Γ))
    (hsep : ∀ z w, D.pt z = D.pt w → ∃ γ ∈ Γ, γ • z = w) (z : ℍ) :
    D.ramification z = Nat.card (stabilizer (Analytic.projectiveGroup Γ) z) := by
  have hc : Subgroup.center SL(2, ℤ) ≤ Γ := center_le_iff_neg_one_mem.mpr hneg
  have h := D.two_mul_ramification_eq_card_stabilizer Γ hT (qExpFunctionFieldC ℚ Γ) rfl hsep z
  rw [← center_eq_zpowers_neg_one, sup_eq_left.mpr hc] at h
  have hp := TauCeti.card_stabilizer_eq_card_ker_mul_card_stabilizer
    (sl2zToPSL2R.subgroupMap Γ) (MonoidHom.subgroupMap_surjective _ _) z
    (fun g => UpperHalfPlane.sl2zToPSL2R_smul g z)
  rw [Subgroup.ker_subgroupMap, sl2zToPSL2R_ker, (card_center_subgroupOf_eq_two_iff Γ).mpr hneg] at hp
  change _ = 2 * Nat.card (stabilizer (Analytic.projectiveGroup Γ) z) at hp
  omega

set_option maxHeartbeats 1500000 in
open P2MW.S_ModularCurve_ComplexPlaceDictionaryOf_heckeDivHBar_single_pt.ModularCurve.HeckeDivHBarSinglePt in
theorem heckeAlpha_matchesLocalMultiplicity
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γℓ Fℓ)
    (hα : HeckeAlphaHBarIntegral ℂ N Δ ℓ) (z : ℍ) :
    (D'.pt z).ramificationIndexAlong (heckeAlphaHBar ℂ N Δ ℓ) =
      localMultiplicity (firstProjection N ℓ Δ)
        (ofQuotient (Γ := S) (Quotient.mk'' z)) := by
  let h := projective_source_le N ℓ Δ
  have hneg : (-1 : SL(2, ℤ)) ∈ Γ₀ := by
    rw [(gammaH_eq_gammaDelta N Δ)]
    exact (neg_one_mem_gammaDelta_iff _ _).mpr hs
  have hneg' : (-1 : SL(2, ℤ)) ∈ Γℓ := ⟨hneg, neg_one_mem_Gamma0⟩
  have : (Γ₀).FiniteIndex := (gammaH_eq_gammaDelta N Δ) ▸ inferInstanceAs (gammaDelta N Δ).FiniteIndex
  have : (Γℓ).FiniteIndex := by
    rw [← heckeSourceGroup (Δ := Δ) hg]
    unfold sourceGroup
    infer_instance
  have hbase := heckeRamification_eq_projective_stabilizer hneg
    (translation_mem_GammaH N Δ) D (sep_bot D) z
  have htop := heckeRamification_eq_projective_stabilizer hneg'
    heckeTranslation_source D' (sep_top ℓ D') z
  conv at hbase => rhs; rw [(gammaH_eq_gammaDelta N Δ)]
  conv at htop => rhs; rw [← heckeSourceGroup (Δ := Δ) hg]
  change _ = localMultiplicity (compactifiedQuotientMap h) _
  rw [localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex]
  apply Nat.eq_of_mul_eq_mul_left (D'.ramification_pos z)
  rw [heckeAlpha_ramification D D' hα z, hbase, htop,
    Subgroup.card_stabilizer_mul_ellipticRamificationIndex]

/-- The FLT dictionary on the noncuspidal points of a Paper 60 analytic quotient. -/
noncomputable def heckeInteriorPlace
    {Γ : Subgroup SL(2, ℤ)} {F : IntermediateField ℚ (LaurentSeries ℚ)}
    (D : ComplexPlaceDictionaryOf Γ F) :
    MulAction.orbitRel.Quotient (Analytic.projectiveGroup Γ) ℍ →
      AlgebraicCurve.Place ℂ (laurentBaseChange ℂ F) :=
  Quotient.lift D.pt (fun a b hab => by
    obtain ⟨g, hg, rfl⟩ := (Γ.orbitRel_map_sl2zToPSL2R_iff).mp hab
    exact D.pt_smul_of_mem hg b)

private theorem heckeInteriorPlace_cast
    {Γ Γ' : Subgroup SL(2, ℤ)} {F : IntermediateField ℚ (LaurentSeries ℚ)}
    (h : Γ = Γ') (D : ComplexPlaceDictionaryOf Γ F) (z : ℍ) :
    heckeInteriorPlace (h ▸ D) (Quotient.mk'' z) = D.pt z := by
  subst Γ'
  rfl

omit [NeZero N] in
theorem heckeInterior_squares
    (hg : ¬ ℓ ∣ N)
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γℓ Fℓ)
    (h₀ : HeckeBetaHDefined N Δ ℓ)
    (hα : HeckeAlphaHBarIntegral ℂ N Δ ℓ)
    (hβ : HeckeBetaHBarIntegral ℂ N Δ ℓ)
    (q : MulAction.orbitRel.Quotient S ℍ) :
    (∃ w, firstProjection N ℓ Δ (ofQuotient q) = ofQuotient w ∧
      (heckeInteriorPlace ((heckeSourceGroup (Δ := Δ) hg).symm ▸ D') q).restrictAlong
          (heckeAlphaHBar ℂ N Δ ℓ) hα =
        heckeInteriorPlace ((gammaH_eq_gammaDelta N Δ) ▸ D) w) ∧
    ∃ w, secondProjection N ℓ Δ hg (ofQuotient q) = ofQuotient w ∧
      (heckeInteriorPlace ((heckeSourceGroup (Δ := Δ) hg).symm ▸ D') q).restrictAlong
          (heckeBetaHBar ℂ N Δ ℓ) hβ =
        heckeInteriorPlace ((gammaH_eq_gammaDelta N Δ) ▸ D) w := by
  induction q using Quotient.inductionOn' with
  | h z =>
    refine ⟨⟨Quotient.mk'' z, rfl, ?_⟩,
      ⟨Quotient.mk'' (diagonalScale ℓ • z), rfl, ?_⟩⟩
    · simpa only [heckeInteriorPlace_cast] using heckeRestrictAlong_alpha D D' hα z
    · simpa only [heckeInteriorPlace_cast] using (heckeRestrictAlong_beta D D' h₀ hβ z).1

open P2MW.S_ModularCurve_ComplexPlaceDictionaryOf_heckeDivHBar_single_pt.ModularCurve.HeckeDivHBarSinglePt in
/-- The places represented by noncuspidal points are exactly those where the native
j-function has no pole. -/
theorem heckePlace_is_interior_iff_j_integral
    (D : ComplexPlaceDictionaryOf Γ₀ F₀)
    (j : laurentBaseChange ℂ F₀) (hj : (j : LaurentSeries ℂ) = jqModC ℂ)
    (W : AlgebraicCurve.Place ℂ (laurentBaseChange ℂ F₀)) :
    (∃ q : MulAction.orbitRel.Quotient G ℍ,
      heckeInteriorPlace ((gammaH_eq_gammaDelta N Δ) ▸ D) q = W) ↔ j ∈ W.toValuationSubring := by
  have : (Γ₀).FiniteIndex :=
    (gammaH_eq_gammaDelta N Δ) ▸ inferInstanceAs (gammaDelta N Δ).FiniteIndex
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h
    induction q using Quotient.inductionOn' with
    | h z =>
      rw [heckeInteriorPlace_cast] at hq
      have hj' : j = jX N Δ := Subtype.ext (hj.trans coeffEmb_jq_eq.symm)
      rw [← hq, hj']
      exact jX_mem_pt N Δ D z
  · intro h
    obtain ⟨z, hz⟩ := D.exists_pt_eq_of_mem Γ₀ (translation_mem_GammaH N Δ)
      F₀ rfl W j hj h
    exact ⟨Quotient.mk'' z, (heckeInteriorPlace_cast (gammaH_eq_gammaDelta N Δ) D z).trans hz⟩

local notation "qG" => (fun z : ℍ => ofQuotient (Γ := G) (Quotient.mk'' z))
local notation "qS" => (fun z : ℍ => ofQuotient (Γ := S) (Quotient.mk'' z))

set_option maxHeartbeats 1600000 in
set_option linter.concreteInstances false in
omit [NeZero N] in
open P2MW.S_ModularCurve_ComplexPlaceDictionaryOf_heckeDivHBar_single_pt.ModularCurve.HeckeDivHBarSinglePt in
/-- The actual weighted point divisor agrees with the native transpose at every interior point.
The values of the transport map at cusps can be arbitrary because the fibre stays in the interior. -/
theorem heckePointDivisor_eq_transpose_on_interior
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γℓ Fℓ)
    (h₀ : HeckeBetaHDefined N Δ ℓ)
    (hα : HeckeAlphaHBarIntegral ℂ N Δ ℓ)
    (hβ : HeckeBetaHBarIntegral ℂ N Δ ℓ)
    [AlgebraicCurve.HasPrincipalDivisors ℂ (laurentBaseChange ℂ Fℓ)]
    (f : (G).CompactifiedQuotient → AlgebraicCurve.Place ℂ (laurentBaseChange ℂ F₀))
    (hf : ∀ t, f (qG t) = D.pt t) (z : ℍ) :
    (pointDivisor N ℓ Δ hg (qG z)).mapDomain f =
      heckeDivHBarTranspose hα hβ (Finsupp.single (D.pt z) 1) := by
  classical
  have : NeZero N := ⟨fun h => hg (h.symm ▸ dvd_zero ℓ)⟩
  have : (Γℓ).FiniteIndex := by
    rw [← heckeSourceGroup (Δ := Δ) hg]
    unfold sourceGroup
    infer_instance
  change (heckeAlphaHBar ℂ N Δ ℓ).toRingHom.IsIntegral at hα
  change (heckeBetaHBar ℂ N Δ ℓ).toRingHom.IsIntegral at hβ
  let a := firstProjection N ℓ Δ
  let b := secondProjection N ℓ Δ hg
  let α := heckeAlphaHBar ℂ N Δ ℓ
  let β := heckeBetaHBar ℂ N Δ ℓ
  let A := (a.finite_fiber (qG z)).toFinset
  let B := AlgebraicCurve.Place.fiberAlong α hα (D.pt z)
  let f' : (S).CompactifiedQuotient → AlgebraicCurve.Place ℂ (laurentBaseChange ℂ Fℓ)
    | .ofQuotient q => heckeInteriorPlace ((heckeSourceGroup (Δ := Δ) hg).symm ▸ D') q
    | .ofCusp _ => D'.pt z
  have hf' (t : ℍ) : f' (qS t) = D'.pt t :=
    heckeInteriorPlace_cast (heckeSourceGroup (Δ := Δ) hg).symm D' t
  have hA (t) : qS t ∈ A ↔ qG t = qG z := by
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    rfl
  have hrep (x) (hx : x ∈ A) : ∃ t, x = qS t := by
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hx
    cases x with
    | ofCusp c => cases hx
    | ofQuotient q =>
      induction q using Quotient.inductionOn' with
      | h t => exact ⟨t, rfl⟩
  have hqG {t u : ℍ} (h : qG t = qG u) : D.pt t = D.pt u := by
    obtain ⟨g, hg, he⟩ := ((gammaDelta N Δ).orbitRel_map_sl2zToPSL2R_iff).mp
      (Quotient.exact (ofQuotient_injective h))
    rw [← he]
    exact D.pt_smul_of_mem ((gammaH_eq_gammaDelta N Δ) ▸ hg) u
  have hqG' {t u : ℍ} (h : D.pt t = D.pt u) : qG t = qG u := by
    obtain ⟨g, hg, he⟩ := sep_bot D t u h
    exact (congrArg ofQuotient (Quotient.sound
      (((gammaDelta N Δ).orbitRel_map_sl2zToPSL2R_iff).mpr
        ⟨g, (gammaH_eq_gammaDelta N Δ) ▸ hg, he⟩))).symm
  have hAnalytic : (pointDivisor N ℓ Δ hg (qG z)).mapDomain f =
      ∑ x ∈ A, Finsupp.single (f (b x)) (localMultiplicity a x : ℤ) := by
    change WeilDivisor.pushforward f
      (WeilDivisor.pushforward b (divisorPullback a (WeilDivisor.ofPoint (qG z)))) = _
    rw [divisorPullback_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum]
    simp only [map_sum, map_zsmul, WeilDivisor.pushforward_ofPoint,
      WeilDivisor.single_eq_zsmul_ofPoint]
    rfl
  have hNative : heckeDivHBarTranspose hα hβ (Finsupp.single (D.pt z) 1) =
      ∑ W ∈ B, Finsupp.single (W.restrictAlong β hβ) (W.ramificationIndexAlong α : ℤ) := by
    change AlgebraicCurve.Divisor.correspondence α β hα hβ (Finsupp.single (D.pt z) 1) = _
    rw [AlgebraicCurve.Divisor.correspondence_apply, AlgebraicCurve.Divisor.pullbackAlong_single,
      map_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [AlgebraicCurve.Divisor.pushforwardAlong_single,
      inertiaDegAlong_eq_one_laurentBaseChange_qExpFunctionFieldC Γℓ heckeTranslation_source
        Fℓ rfl β hβ W]
    simp
  rw [hAnalytic, hNative]
  refine Finset.sum_nbij f' ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨t, rfl⟩ := hrep x hx
    change f' (qS t) ∈ AlgebraicCurve.Place.fiberAlong α hα (D.pt z)
    rw [AlgebraicCurve.Place.mem_fiberAlong, hf', heckeRestrictAlong_alpha D D' hα]
    exact hqG ((hA t).mp hx)
  · intro x hx y hy hxy
    obtain ⟨t, rfl⟩ := hrep x hx
    obtain ⟨u, rfl⟩ := hrep y hy
    rw [hf', hf'] at hxy
    obtain ⟨g, hgSource, he⟩ := sep_top ℓ D' t u hxy
    exact (congrArg ofQuotient (Quotient.sound
      (((sourceGroup N ℓ Δ).orbitRel_map_sl2zToPSL2R_iff).mpr
        ⟨g, (heckeSourceGroup (Δ := Δ) hg).symm ▸ hgSource, he⟩))).symm
  · intro W hW
    have hr := AlgebraicCurve.Place.mem_fiberAlong.mp hW
    obtain ⟨t, ht⟩ := heckeAlpha_fibre_exhausts_interior hg D D' hα z W hr
    refine ⟨qS t, (hA t).mpr (hqG' ?_), (hf' t).trans ht⟩
    rwa [← ht, heckeRestrictAlong_alpha D D' hα] at hr
  · intro x hx
    obtain ⟨t, rfl⟩ := hrep x hx
    rw [hf', heckeAlpha_matchesLocalMultiplicity hg hs D D' hα,
      (heckeRestrictAlong_beta D D' h₀ hβ t).1]
    change Finsupp.single (f (qG (diagonalScale ℓ • t))) _ = _
    rw [hf]

#print axioms heckeAlpha_matchesLocalMultiplicity
#print axioms heckeAlpha_fibre_exhausts_interior
#print axioms heckePointDivisor_eq_transpose_on_interior

end Paper60.OggPort
