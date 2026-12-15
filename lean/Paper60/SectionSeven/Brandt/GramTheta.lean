import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.LinearAlgebra.IntegralLattice.Even
import TauCeti.LinearAlgebra.IntegralLattice.Level
import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
import TauCeti.Algebra.Module.ZLattice.Level
import TauCeti.Algebra.Module.ZLattice.RealModel
import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel

/-!
# Theta series of an explicit quaternary Gram matrix of prime level

From an explicit even positive definite `4 × 4` integral Gram matrix `G` of determinant `p²` and
level `p` (certified by an integral matrix `H = p • G⁻¹` with even diagonal and an `LDLᵀ`
certificate of positive definiteness) we build its theta series as a weight-two modular form on
`Γ₀(p)` with trivial character, and identify its `q`-expansion coefficients with the numbers of
integer vectors `v` with `vᵀ G v = 2m`.
-/

open Module Matrix.SpecialLinearGroup UpperHalfPlane TauCeti TauCeti.IntegralLattice
open scoped MatrixGroups Matrix

namespace Paper60.SectionSeven.Brandt

/-- Certified data of an even positive definite quaternary Gram matrix of level `p` and
determinant `p²`. -/
structure PrimeGram (p : ℕ) where
  G : Matrix (Fin 4) (Fin 4) ℤ
  symm : G.transpose = G
  even : ∀ i, Even (G i i)
  /-- equals `p • G⁻¹` -/
  H : Matrix (Fin 4) (Fin 4) ℤ
  mul : G * H = (p : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)
  evenH : ∀ i, Even (H i i)
  det : G.det = (p : ℤ) ^ 2
  /-- positive definiteness certificate: `G = Uᵀ D U` with `U` upper unitriangular, `D > 0` -/
  U : Matrix (Fin 4) (Fin 4) ℚ
  D : Fin 4 → ℚ
  posD : ∀ i, 0 < D i
  ldl : G.map (Int.cast : ℤ → ℚ) = U.transpose * Matrix.diagonal D * U
  triU : ∀ i j : Fin 4, j < i → U i j = 0
  diagU : ∀ i, U i i = 1

variable {p : ℕ}

namespace PrimeGram

variable (c : PrimeGram p)

theorem isSymm : c.G.IsSymm := c.symm

/-- The rational lattice `ℤ⁴ ⊂ ℚ⁴` with Gram matrix `G`. -/
noncomputable def lattice : IntegralLattice (Fin 4 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 4)) c.G c.isSymm

theorem posDef_map : (c.G.map (Int.cast : ℤ → ℚ)).PosDef := by
  have hU : c.U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j h ↦ c.triU i j h)]
    simp [c.diagU]
  have hinj : Function.Injective c.U.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (by simp [hU]))
  rw [c.ldl, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posDef_diagonal_iff.mpr c.posD).conjTranspose_mul_mul_same hinj

theorem isPosDef : c.lattice.IsPosDef :=
  (isPosDef_ofGramMatrix_iff _ _ _).mpr c.posDef_map

theorem isEven : c.lattice.IsEven :=
  (isEven_ofGramMatrix_iff _ _ _).mpr c.even

variable [hp : Fact p.Prime]

include hp in
theorem det_ne_zero : c.G.det ≠ 0 := by
  rw [c.det]
  exact pow_ne_zero 2 (by exact_mod_cast hp.out.ne_zero)

instance : c.lattice.IsNondegenerate :=
  isNondegenerate_ofGramMatrix _ _ _ (by convert c.det_ne_zero)

omit hp in
theorem determinant_lattice : c.lattice.determinant = (p : ℤ) ^ 2 := by
  rw [lattice, determinant_ofGramMatrix, c.det]

omit hp in
theorem finrank_lattice : Module.finrank ℤ c.lattice = 4 := by
  rw [finrank_carrier, Module.finrank_fin_fun]

theorem map_H : c.H.map (Int.cast : ℤ → ℚ) = (p : ℚ) • (c.G.map (Int.cast : ℤ → ℚ))⁻¹ := by
  have hdet : IsUnit (c.G.map (Int.cast : ℤ → ℚ)).det := by
    have h : (c.G.map (Int.cast : ℤ → ℚ)).det = (c.G.det : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) c.G).symm
    rw [h, isUnit_iff_ne_zero]
    exact_mod_cast c.det_ne_zero
  have hGH : c.G.map (Int.cast : ℤ → ℚ) * c.H.map (Int.cast : ℤ → ℚ) =
      (p : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    ext i j
    have h := congrFun₂ c.mul i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    exact_mod_cast h
  calc c.H.map (Int.cast : ℤ → ℚ)
      = (c.G.map (Int.cast : ℤ → ℚ))⁻¹ * (c.G.map (Int.cast : ℤ → ℚ) * c.H.map Int.cast) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ hdet).symm
    _ = _ := by rw [hGH, Matrix.mul_smul, Matrix.mul_one]

theorem level_lattice_dvd : c.lattice.level ∣ p := by
  have h := (c.lattice.level_dvd_iff_gramMatrix
    (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.isSymm) p).mpr
    ⟨c.H, c.evenH, by simp only [lattice, gramMatrix_ofGramMatrix, c.map_H]; simp⟩
  exact_mod_cast h

theorem level_lattice : c.lattice.level = p := by
  rcases (Nat.dvd_prime hp.out).mp c.level_lattice_dvd with h | h
  · exfalso
    have hu := ((c.lattice.level_eq_one_iff).mp h).2
    rw [isUnimodular_iff_isUnit_determinant, determinant_lattice, Int.isUnit_iff] at hu
    have h2 := hp.out.two_le
    rcases hu with hu | hu <;> nlinarith
  · exact h

omit hp in
theorem isEven_realModel : ZLattice.IsEven (c.lattice.realModel c.isPosDef) :=
  (isEven_realModel_iff _ c.isPosDef).mpr c.isEven

omit hp in
theorem finrank_realModelSpace :
    finrank ℝ (c.lattice.RealModelSpace c.isPosDef) = 2 * 2 := by
  simp [finrank_carrier]

theorem level_realModel_lattice : ZLattice.level (c.lattice.realModel c.isPosDef) = p := by
  rw [level_realModel, c.level_lattice]

omit hp in
theorem signedDiscr_realModel_lattice :
    ZLattice.signedDiscr (c.lattice.realModel c.isPosDef) = (p : ℤ) ^ 2 := by
  rw [signedDiscr_realModel, c.finrank_lattice, c.determinant_lattice]
  norm_num

omit hp in
/-- The nebentypus of the theta series is trivial: the signed discriminant `p²` is a square. -/
theorem nebentypus_realModel_lattice :
    c.isEven_realModel.nebentypus ℂ ⟨2, by simp [finrank_carrier]⟩ = 1 :=
  (ZLattice.IsEven.nebentypus_eq_one_iff_isSquare _ _).mpr
    ⟨(p : ℤ), by rw [c.signedDiscr_realModel_lattice]; ring⟩

/-- The theta series as a modular form on `Γ₀(p)`. -/
noncomputable def thetaForm (c : PrimeGram p) :
    ModularForm ((CongruenceSubgroup.Gamma0 p).map (mapGL ℝ)) 2 :=
  (ZLattice.thetaFormGamma0 c.isEven_realModel (k := 2) c.finrank_realModelSpace
    c.nebentypus_realModel_lattice).mcast rfl (by rw [c.level_realModel_lattice])

/-- The underlying function of `thetaForm` is the theta series of the real model. -/
theorem coe_thetaForm : ⇑c.thetaForm = ZLattice.thetaSeries (c.lattice.realModel c.isPosDef) := by
  dsimp only [thetaForm, ModularForm.coe_mcast]
  exact ZLattice.coe_thetaFormGamma0 c.isEven_realModel c.finrank_realModelSpace
    c.nebentypus_realModel_lattice

omit hp in
/-- The representation numbers of the lattice are integer-vector counts. -/
theorem representationNumber_lattice (m : ℕ) :
    c.lattice.representationNumber (2 * m) =
      Nat.card {v : Fin 4 → ℤ // v ⬝ᵥ (c.G *ᵥ v) = 2 * m} := by
  rw [representationNumber_def, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr ((ofGramMatrixBasisFunEquiv c.G c.isSymm).toEquiv.subtypeEquiv
    fun v ↦ ?_)).symm
  change _ ↔ (ofGramMatrix (Pi.basisFun ℚ (Fin 4)) c.G c.isSymm).norm
    ((ofGramMatrixBasisFunEquiv c.G c.isSymm v : Fin 4 → ℚ)) = _
  rw [coe_ofGramMatrixBasisFunEquiv_apply, norm_ofGramMatrix_basisFun_intCast,
    ← Matrix.dotProduct_mulVec]
  constructor
  · intro h; rw [h]; push_cast; ring
  · intro h; exact_mod_cast h

theorem coeff_thetaForm (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 c.thetaForm).coeff m =
      (Nat.card {v : Fin 4 → ℤ // v ⬝ᵥ (c.G *ᵥ v) = 2 * m} : ℂ) := by
  rw [c.coe_thetaForm, c.isEven.qExpansion_thetaSeries_realModel_coeff c.isPosDef m,
    c.representationNumber_lattice]

omit hp in
/-- Only the zero vector has norm zero. -/
theorem card_norm_zero : Nat.card {v : Fin 4 → ℤ // v ⬝ᵥ (c.G *ᵥ v) = 2 * (0 : ℕ)} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, by simp⟩, fun ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
  change v = 0
  by_contra hne
  have hq : (fun i ↦ (v i : ℚ)) ≠ 0 := fun h ↦ hne (funext fun i ↦ by simpa using congrFun h i)
  have hpos := c.posDef_map.dotProduct_mulVec_pos hq
  have key : star (fun i ↦ (v i : ℚ)) ⬝ᵥ (c.G.map (Int.cast : ℤ → ℚ) *ᵥ fun i ↦ (v i : ℚ)) =
      ((v ⬝ᵥ (c.G *ᵥ v) : ℤ) : ℚ) := by
    simp [dotProduct, Matrix.mulVec]
  rw [key, hv] at hpos
  simp at hpos

theorem coeff_zero_thetaForm : (UpperHalfPlane.qExpansion 1 c.thetaForm).coeff 0 = 1 := by
  rw [c.coeff_thetaForm, c.card_norm_zero, Nat.cast_one]

/-- What the cusp-form worker needs: the underlying function is the theta series of an even
lattice of rank four, level `p`, covolume `p` (and determinant `p²`) in a real inner product
space, equipped with its Borel measurable structure. -/
theorem exists_lattice (c : PrimeGram p) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E) (_ : BorelSpace E)
      (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      Module.finrank ℝ E = 4 ∧ ZLattice.IsEven L ∧ ZLattice.level L = p ∧
      ZLattice.covolume L = p ∧ ZLattice.det L = (p : ℝ) ^ 2 ∧
      ⇑c.thetaForm = ZLattice.thetaSeries L := by
  let _ : MeasurableSpace (c.lattice.RealModelSpace c.isPosDef) := borel _
  have _ : BorelSpace (c.lattice.RealModelSpace c.isPosDef) := ⟨rfl⟩
  have hdet : ZLattice.det (c.lattice.realModel c.isPosDef) = (p : ℝ) ^ 2 := by
    rw [det_realModel, c.determinant_lattice]
    push_cast
    rfl
  have hcov : ZLattice.covolume (c.lattice.realModel c.isPosDef) = p := by
    have hpos := ZLattice.covolume_pos (c.lattice.realModel c.isPosDef) MeasureTheory.volume
    rw [ZLattice.det_def] at hdet
    exact (pow_left_inj₀ hpos.le (Nat.cast_nonneg p) two_ne_zero).mp hdet
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    c.lattice.realModel c.isPosDef, inferInstance, inferInstance,
    by rw [c.finrank_realModelSpace], c.isEven_realModel, c.level_realModel_lattice, hcov, hdet,
    c.coe_thetaForm⟩

end PrimeGram


/-! ## Acceptance test: a quaternary form of level `41` -/

section Example41

instance fact_prime_41 : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- The Gram matrix `[2,1,1,1; 1,2,0,1; 1,0,28,14; 1,1,14,28]` of determinant `41²`, level `41`. -/
def c41 : PrimeGram 41 where
  G := !![2, 1, 1, 1; 1, 2, 0, 1; 1, 0, 28, 14; 1, 1, 14, 28]
  symm := by decide
  even := by decide
  H := !![28, -14, -1, 0; -14, 28, 1, -1; -1, 1, 2, -1; 0, -1, -1, 2]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 1/2, 1/2, 1/2; 0, 1, -1/3, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
  D := ![2, 3/2, 82/3, 41/2]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl

example : (UpperHalfPlane.qExpansion 1 c41.thetaForm).coeff 0 = 1 :=
  c41.coeff_zero_thetaForm

end Example41

end Paper60.SectionSeven.Brandt

