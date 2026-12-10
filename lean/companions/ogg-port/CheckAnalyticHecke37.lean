import CheckAnalyticHecke
import Paper60.ExceptionalLevels

/-! The two analytic degeneracy maps and the diamond change of orientation at
level 37 and Hecke prime 5. -/

namespace Paper60.OggPort

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup NormalizerLean
open Paper60.Hecke Paper60.GonalityBridge Subgroup Subgroup.CompactifiedQuotient
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface MulAction
open scoped Manifold
open scoped MatrixGroups Pointwise UpperHalfPlane

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local notation "G" => Analytic.projectiveGroup (gammaDelta 37 delta37)
local notation "S" => Analytic.projectiveGroup (sourceGroup 37 5 delta37)

theorem hecke37_good : ¬ 5 ∣ 37 := by norm_num

private theorem hecke37_baseGroup :
    CohCarrier.GammaH 37 delta37 = gammaDelta 37 delta37 := by
  have he : CohCarrier.gamma0Units 37 = gamma0UnitMap 37 := by
    ext1 γ
    exact Units.ext rfl
  unfold CohCarrier.GammaH gammaDelta
  rw [he]

theorem hecke37_sourceGroup :
    sourceGroup 37 5 delta37 = CohCarrier.GammaH 37 delta37 ⊓ Gamma0 (37 * 5) :=
  heckeSourceGroup (Δ := delta37) hecke37_good

theorem hecke37_diagonalScale_smul (z : ℍ) :
    diagonalScale 5 • z = ModularForm.heckeDiagMatrix 5 • z :=
  heckeDiagonalScale_smul z

theorem hecke37_firstProjection_interior (z : ℍ) :
    firstProjection 37 5 delta37 (ofQuotient (Γ := S) (Quotient.mk'' z)) =
      ofQuotient (Γ := G) (Quotient.mk'' z) :=
  heckeFirstProjection_interior z

theorem hecke37_secondProjection_interior (z : ℍ) :
    secondProjection 37 5 delta37 hecke37_good (ofQuotient (Γ := S) (Quotient.mk'' z)) =
      ofQuotient (Γ := G) (Quotient.mk'' (ModularForm.heckeDiagMatrix 5 • z)) :=
  heckeSecondProjection_interior hecke37_good z

open ModularCurve

local notation "Γ₀" => CohCarrier.GammaH 37 delta37
local notation "Γ₅" => Γ₀ ⊓ Gamma0 (37 * 5)
local notation "F₀" => xHFunctionField 37 delta37
local notation "F₅" => xHTopFunctionFieldC ℚ 37 delta37 (37 * 5)

theorem hecke37_restrictAlong_alpha
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γ₅ F₅)
    (hα : HeckeAlphaHBarIntegral ℂ 37 delta37 5) (z : ℍ) :
    (D'.pt z).restrictAlong (heckeAlphaHBar ℂ 37 delta37 5) hα = D.pt z :=
  heckeRestrictAlong_alpha D D' hα z

theorem hecke37_restrictAlong_beta
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γ₅ F₅)
    (h₀ : HeckeBetaHDefined 37 delta37 5) (hβ : HeckeBetaHBarIntegral ℂ 37 delta37 5)
    (z : ℍ) :
    (D'.pt z).restrictAlong (heckeBetaHBar ℂ 37 delta37 5) hβ =
        D.pt (diagonalScale 5 • z) ∧
      D'.ramification z * (D'.pt z).ramificationIndexAlong (heckeBetaHBar ℂ 37 delta37 5) =
        D.ramification (diagonalScale 5 • z) :=
  heckeRestrictAlong_beta D D' h₀ hβ z

theorem hecke37_alpha_matchesLocalMultiplicity
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γ₅ F₅)
    (hα : HeckeAlphaHBarIntegral ℂ 37 delta37 5) (z : ℍ) :
    (D'.pt z).ramificationIndexAlong (heckeAlphaHBar ℂ 37 delta37 5) =
      localMultiplicity (firstProjection 37 5 delta37)
        (ofQuotient (Γ := S) (Quotient.mk'' z)) :=
  heckeAlpha_matchesLocalMultiplicity hecke37_good neg_one_mem_delta37 D D' hα z

noncomputable def hecke37_interiorPlace
    {Γ : Subgroup SL(2, ℤ)} {F : IntermediateField ℚ (LaurentSeries ℚ)}
    (D : ComplexPlaceDictionaryOf Γ F) :
    MulAction.orbitRel.Quotient (Analytic.projectiveGroup Γ) ℍ →
      AlgebraicCurve.Place ℂ (laurentBaseChange ℂ F) :=
  heckeInteriorPlace D

theorem hecke37_interior_squares
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γ₅ F₅)
    (h₀ : HeckeBetaHDefined 37 delta37 5)
    (hα : HeckeAlphaHBarIntegral ℂ 37 delta37 5)
    (hβ : HeckeBetaHBarIntegral ℂ 37 delta37 5)
    (q : MulAction.orbitRel.Quotient S ℍ) :
    (∃ w, firstProjection 37 5 delta37 (ofQuotient q) = ofQuotient w ∧
      (hecke37_interiorPlace (hecke37_sourceGroup.symm ▸ D') q).restrictAlong
          (heckeAlphaHBar ℂ 37 delta37 5) hα =
        hecke37_interiorPlace (hecke37_baseGroup ▸ D) w) ∧
    ∃ w, secondProjection 37 5 delta37 hecke37_good (ofQuotient q) = ofQuotient w ∧
      (hecke37_interiorPlace (hecke37_sourceGroup.symm ▸ D') q).restrictAlong
          (heckeBetaHBar ℂ 37 delta37 5) hβ =
        hecke37_interiorPlace (hecke37_baseGroup ▸ D) w :=
  heckeInterior_squares hecke37_good D D' h₀ hα hβ q

theorem hecke37_place_is_interior_iff_j_integral
    (D : ComplexPlaceDictionaryOf Γ₀ F₀)
    (j : laurentBaseChange ℂ F₀) (hj : (j : LaurentSeries ℂ) = jqModC ℂ)
    (W : AlgebraicCurve.Place ℂ (laurentBaseChange ℂ F₀)) :
    (∃ q : MulAction.orbitRel.Quotient G ℍ,
      hecke37_interiorPlace (hecke37_baseGroup ▸ D) q = W) ↔ j ∈ W.toValuationSubring :=
  heckePlace_is_interior_iff_j_integral D j hj W

local notation "qG" => (fun z : ℍ => ofQuotient (Γ := G) (Quotient.mk'' z))
local notation "qS" => (fun z : ℍ => ofQuotient (Γ := S) (Quotient.mk'' z))

set_option linter.concreteInstances false in
theorem hecke37_pointDivisor_eq_transpose_on_interior
    (D : ComplexPlaceDictionaryOf Γ₀ F₀) (D' : ComplexPlaceDictionaryOf Γ₅ F₅)
    (h₀ : HeckeBetaHDefined 37 delta37 5)
    (hα : HeckeAlphaHBarIntegral ℂ 37 delta37 5)
    (hβ : HeckeBetaHBarIntegral ℂ 37 delta37 5)
    [AlgebraicCurve.HasPrincipalDivisors ℂ (laurentBaseChange ℂ F₅)]
    (f : (G).CompactifiedQuotient → AlgebraicCurve.Place ℂ (laurentBaseChange ℂ F₀))
    (hf : ∀ t, f (qG t) = D.pt t) (z : ℍ) :
    (pointDivisor 37 5 delta37 hecke37_good (qG z)).mapDomain f =
      heckeDivHBarTranspose hα hβ (Finsupp.single (D.pt z) 1) :=
  heckePointDivisor_eq_transpose_on_interior hecke37_good neg_one_mem_delta37 D D' h₀ hα hβ f hf z

/-- The good-prime diamond representative with Paper 60 lower-right label 5. -/
def hecke37_diamondMatrix : SL(2, ℤ) := mkSL 15 2 37 5 (by norm_num)

private def hecke37_returnMatrix : SL(2, ℤ) := mkSL 75 2 37 1 (by norm_num)

theorem hecke37_diamondMatrix_mem : hecke37_diamondMatrix ∈ Gamma0 37 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  change (37 : ℤ) ∣ 37
  exact dvd_refl _

theorem hecke37_diamondMatrix_label :
    (gamma0UnitMap 37 ⟨hecke37_diamondMatrix, hecke37_diamondMatrix_mem⟩ : ZMod 37) = 5 :=
  rfl

theorem hecke37_diamondMatrix_inv_label :
    (((hecke37_diamondMatrix⁻¹) 0 0 : ℤ) : ZMod 37) = 5 :=
  rfl

private theorem hecke37_returnMatrix_mem : hecke37_returnMatrix ∈ gammaDelta 37 delta37 := by
  apply gamma1_le_gammaDelta
  exact (Gamma1_mem 37 _).mpr (by decide)

theorem hecke37_inverse_diagonalScale :
    ∃ s ∈ G,
      (diagonalScale 5)⁻¹ = sl2zToPSL2R hecke37_diamondMatrix * diagonalScale 5 * s := by
  have hpR : 0 < (5 : ℝ) := by norm_num
  have hs : Real.sqrt (5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpR).ne'
  have hss := Real.mul_self_sqrt hpR.le
  have h :
      diagonalScale 5 * sl2zToPSL2R hecke37_diamondMatrix * diagonalScale 5 =
        sl2zToPSL2R hecke37_returnMatrix := by
    let π := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
    change π (Dm 5) * π (ofZ hecke37_diamondMatrix) * π (Dm 5) =
      π (ofZ hecke37_returnMatrix)
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      NormalizerLean.coe_Dm (by norm_num : 0 < (5 : ℕ)), hecke37_diamondMatrix,
      hecke37_returnMatrix, coe_ofZ_mkSL, coe_ofZ_mkSL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecHead, mul_assoc] <;> field_simp <;> nlinarith
  refine ⟨(sl2zToPSL2R hecke37_returnMatrix)⁻¹, Subgroup.inv_mem _
    (Subgroup.mem_map_of_mem _ hecke37_returnMatrix_mem), ?_⟩
  rw [← h]
  group

/-- The support of the reversed analytic correspondence is the inverse double coset. -/
theorem hecke37_mem_support_reverse (z : ℍ) (w : (G).CompactifiedQuotient) :
    w ∈ (correspondencePointDivisor (secondProjection 37 5 delta37 hecke37_good)
      (firstProjection 37 5 delta37) (ofQuotient (Quotient.mk'' z))).support ↔
      ∃ γ : G, w = ofQuotient (Quotient.mk'' ((diagonalScale 5)⁻¹ • (γ • z))) := by
  rw [mem_support_correspondencePointDivisor]
  constructor
  · rintro ⟨y, ha, hb⟩
    cases y with
    | ofCusp c => cases ha
    | ofQuotient q =>
      induction q using Quotient.inductionOn' with
      | h t =>
        change ofQuotient (Quotient.mk'' (diagonalScale 5 • t)) =
          ofQuotient (Quotient.mk'' z) at ha
        obtain ⟨γ, hγ⟩ := mem_orbit_iff.mp
          (orbitRel_apply.mp (Quotient.exact (ofQuotient_injective ha)))
        refine ⟨γ, ?_⟩
        rw [hγ, inv_smul_smul]
        exact hb.symm
  · rintro ⟨γ, rfl⟩
    refine ⟨ofQuotient (Quotient.mk'' ((diagonalScale 5)⁻¹ • (γ • z))), ?_, rfl⟩
    change ofQuotient (Quotient.mk'' (diagonalScale 5 • ((diagonalScale 5)⁻¹ • (γ • z)))) =
      ofQuotient (Quotient.mk'' z)
    rw [smul_inv_smul]
    exact congrArg ofQuotient (Quotient.sound (orbitRel_apply.mpr (mem_orbit z γ)))

/-- Reversing the analytic correspondence changes its interior support by the
diamond action with Paper 60 lower-right label 5. -/
theorem hecke37_mem_support_reverse_diamond (z : ℍ) (w : (G).CompactifiedQuotient) :
    w ∈ (correspondencePointDivisor (secondProjection 37 5 delta37 hecke37_good)
      (firstProjection 37 5 delta37) (ofQuotient (Quotient.mk'' z))).support ↔
      ∃ γ : G, w = ofQuotient (Quotient.mk''
        (sl2zToPSL2R hecke37_diamondMatrix • (diagonalScale 5 • (γ • z)))) := by
  obtain ⟨s, hs, h⟩ := hecke37_inverse_diagonalScale
  let a : G := ⟨s, hs⟩
  rw [hecke37_mem_support_reverse, h]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨a * γ, by simp only [mul_smul]; rfl⟩
  · rintro ⟨γ, rfl⟩
    refine ⟨a⁻¹ * γ, ?_⟩
    change _ = ofQuotient (Quotient.mk''
      ((sl2zToPSL2R hecke37_diamondMatrix * diagonalScale 5 * (a : PSL(2, ℝ))) •
        ((a⁻¹ * γ) • z)))
    have hact : ((a : PSL(2, ℝ)) • ((a⁻¹ * γ) • z)) = γ • z := by
      change a • ((a⁻¹ * γ) • z) = γ • z
      rw [mul_smul, smul_inv_smul]
    simp only [mul_smul]
    rw [← mul_smul (a⁻¹) γ, hact]

#print axioms hecke37_sourceGroup
#print axioms hecke37_firstProjection_interior
#print axioms hecke37_secondProjection_interior
#print axioms hecke37_restrictAlong_alpha
#print axioms hecke37_restrictAlong_beta
#print axioms hecke37_interior_squares
#print axioms hecke37_place_is_interior_iff_j_integral
#print axioms hecke37_alpha_matchesLocalMultiplicity
#print axioms hecke37_pointDivisor_eq_transpose_on_interior
#print axioms hecke37_diamondMatrix_label
#print axioms hecke37_diamondMatrix_inv_label
#print axioms hecke37_inverse_diagonalScale
#print axioms hecke37_mem_support_reverse_diamond

end Paper60.OggPort
