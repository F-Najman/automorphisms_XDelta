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
import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
import Paper60.SectionSeven.Brandt.ThetaCusp

/-! # Binary theta series of discriminant `−31` and a weight-one cusp form of level `31`

From an explicit even positive definite binary Gram matrix `G` of determinant `31` (certified by
`H = 31 G⁻¹` with even diagonal) we build the theta series `θ_G = Σ_v q^{vᵀGv/2}` as a weight-one
modular form on `Γ₁(31)` (Tau Ceti's Hecke–Schoeneberg theorem `ZLattice.thetaFormOfLevel`), with
`q`-coefficients the representation numbers (`coeff_thetaForm`). Under `γ ∈ Γ₀(31)` it is
multiplied by the Legendre symbol `(d/31)`, `d` the lower-right entry (`slash_theta`): the signed
discriminant is `−31 ≡ 1 (mod 4)`.

The difference `θ₁ − θ₂` of the theta series of `x² + xy + 8y²` and `2x² + xy + 4y²` (the two
classes of discriminant `−31` up to inversion) vanishes at every cusp (`zero_g`, as in
`SectionSeven.Brandt.ThetaCusp`: at a cusp of `Γ₀(31)` both theta series tend to `1`; otherwise
the inversion formula gives the difference of the dual theta series, the covolumes being equal);
so all its constant terms vanish (`ct_g`). -/

open Module Matrix.SpecialLinearGroup UpperHalfPlane TauCeti TauCeti.IntegralLattice
open CongruenceSubgroup ModularGroup Filter Topology
open scoped MatrixGroups Matrix ModularForm

namespace Paper60.OpusBases.T1R9

/-- Certified data of an even positive definite binary Gram matrix of determinant `31`. -/
structure BinGram where
  G : Matrix (Fin 2) (Fin 2) ℤ
  symm : G.transpose = G
  even : ∀ i, Even (G i i)
  /-- equals `31 • G⁻¹` -/
  H : Matrix (Fin 2) (Fin 2) ℤ
  mul : G * H = (31 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)
  evenH : ∀ i, Even (H i i)
  det : G.det = 31
  /-- positive definiteness certificate: `G = Uᵀ D U` with `U` upper unitriangular, `D > 0` -/
  U : Matrix (Fin 2) (Fin 2) ℚ
  D : Fin 2 → ℚ
  posD : ∀ i, 0 < D i
  ldl : G.map (Int.cast : ℤ → ℚ) = U.transpose * Matrix.diagonal D * U
  triU : ∀ i j : Fin 2, j < i → U i j = 0
  diagU : ∀ i, U i i = 1

namespace BinGram

variable (c : BinGram)

theorem isSymm : c.G.IsSymm := c.symm

/-- The rational lattice `ℤ² ⊂ ℚ²` with Gram matrix `G`. -/
noncomputable def lattice : IntegralLattice (Fin 2 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 2)) c.G c.isSymm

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

theorem det_ne_zero : c.G.det ≠ 0 := by rw [c.det]; norm_num

instance : c.lattice.IsNondegenerate :=
  isNondegenerate_ofGramMatrix _ _ _ (by convert c.det_ne_zero)

theorem determinant_lattice : c.lattice.determinant = 31 := by
  rw [lattice, determinant_ofGramMatrix, c.det]

theorem finrank_lattice : Module.finrank ℤ c.lattice = 2 := by
  rw [finrank_carrier, Module.finrank_fin_fun]

theorem map_H : c.H.map (Int.cast : ℤ → ℚ) = (31 : ℚ) • (c.G.map (Int.cast : ℤ → ℚ))⁻¹ := by
  have hdet : IsUnit (c.G.map (Int.cast : ℤ → ℚ)).det := by
    have h : (c.G.map (Int.cast : ℤ → ℚ)).det = (c.G.det : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) c.G).symm
    rw [h, isUnit_iff_ne_zero]
    exact_mod_cast c.det_ne_zero
  have hGH : c.G.map (Int.cast : ℤ → ℚ) * c.H.map (Int.cast : ℤ → ℚ) =
      (31 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    have h := congrFun₂ c.mul i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    exact_mod_cast h
  calc c.H.map (Int.cast : ℤ → ℚ)
      = (c.G.map (Int.cast : ℤ → ℚ))⁻¹ * (c.G.map (Int.cast : ℤ → ℚ) * c.H.map Int.cast) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ hdet).symm
    _ = _ := by rw [hGH, Matrix.mul_smul, Matrix.mul_one]

theorem level_lattice_dvd : c.lattice.level ∣ 31 := by
  have h := (c.lattice.level_dvd_iff_gramMatrix
    (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2)) c.G c.isSymm) 31).mpr
    ⟨c.H, c.evenH, by simp only [lattice, gramMatrix_ofGramMatrix, c.map_H]; simp⟩
  exact_mod_cast h

theorem level_lattice : c.lattice.level = 31 := by
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp c.level_lattice_dvd with h | h
  · exfalso
    have hu := ((c.lattice.level_eq_one_iff).mp h).2
    rw [isUnimodular_iff_isUnit_determinant, determinant_lattice, Int.isUnit_iff] at hu
    omega
  · exact h

theorem isEven_realModel : ZLattice.IsEven (c.lattice.realModel c.isPosDef) :=
  (isEven_realModel_iff _ c.isPosDef).mpr c.isEven

theorem finrank_realModelSpace :
    finrank ℝ (c.lattice.RealModelSpace c.isPosDef) = 2 * 1 := by
  simp [finrank_carrier]

theorem level_realModel_lattice : ZLattice.level (c.lattice.realModel c.isPosDef) = 31 := by
  rw [level_realModel, c.level_lattice]

theorem signedDiscr_realModel_lattice :
    ZLattice.signedDiscr (c.lattice.realModel c.isPosDef) = -31 := by
  rw [signedDiscr_realModel, c.finrank_lattice, c.determinant_lattice]
  norm_num

/-- The theta series as a weight-one modular form on `Γ₁(31)`. -/
noncomputable def thetaForm : ModularForm ((Gamma1 31).map (mapGL ℝ)) 1 :=
  (ZLattice.thetaFormOfLevel c.isEven_realModel (k := 1) c.finrank_realModelSpace).mcast rfl
    (by rw [c.level_realModel_lattice])

theorem coe_thetaForm : ⇑c.thetaForm = ZLattice.thetaSeries (c.lattice.realModel c.isPosDef) := rfl

/-- The representation numbers of the lattice are integer-vector counts. -/
theorem representationNumber_lattice (m : ℕ) :
    c.lattice.representationNumber (2 * m) =
      Nat.card {v : Fin 2 → ℤ // v ⬝ᵥ (c.G *ᵥ v) = 2 * m} := by
  rw [representationNumber_def, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr ((ofGramMatrixBasisFunEquiv c.G c.isSymm).toEquiv.subtypeEquiv
    fun v ↦ ?_)).symm
  change _ ↔ (ofGramMatrix (Pi.basisFun ℚ (Fin 2)) c.G c.isSymm).norm
    ((ofGramMatrixBasisFunEquiv c.G c.isSymm v : Fin 2 → ℚ)) = _
  rw [coe_ofGramMatrixBasisFunEquiv_apply, norm_ofGramMatrix_basisFun_intCast,
    ← Matrix.dotProduct_mulVec]
  constructor
  · intro h; rw [h]; push_cast; ring
  · intro h; exact_mod_cast h

theorem coeff_thetaForm (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 c.thetaForm).coeff m =
      (Nat.card {v : Fin 2 → ℤ // v ⬝ᵥ (c.G *ᵥ v) = 2 * m} : ℂ) := by
  rw [c.coe_thetaForm, c.isEven.qExpansion_thetaSeries_realModel_coeff c.isPosDef m,
    c.representationNumber_lattice]

/-- **The transformation law under `Γ₀(31)`.** -/
theorem slash_theta (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 31) :
    ⇑c.thetaForm ∣[(1 : ℤ)] γ = (jacobiSym (γ 1 1) 31 : ℂ) • ⇑c.thetaForm := by
  rw [c.coe_thetaForm]
  have hγ' : γ ∈ Gamma0 (ZLattice.level (c.lattice.realModel c.isPosDef)) := by
    rw [c.level_realModel_lattice]; exact hγ
  have h := c.isEven_realModel.thetaSeries_slash_eq_kroneckerSym_smul_of_mem_Gamma0
    c.finrank_realModelSpace hγ'
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at h
  rw [h, c.signedDiscr_realModel_lattice,
    kroneckerSym_eq_jacobiSym_natAbs (by decide : (-31 : ℤ) ≡ 1 [ZMOD 4])]
  rfl

theorem covolume_realModel
    [MeasurableSpace (c.lattice.RealModelSpace c.isPosDef)]
    [BorelSpace (c.lattice.RealModelSpace c.isPosDef)] :
    ZLattice.covolume (c.lattice.realModel c.isPosDef) = Real.sqrt 31 := by
  have hdet : ZLattice.det (c.lattice.realModel c.isPosDef) = 31 := by
    rw [det_realModel, c.determinant_lattice]
    push_cast
    rfl
  have hpos := ZLattice.covolume_pos (c.lattice.realModel c.isPosDef) MeasureTheory.volume
  rw [ZLattice.det_def] at hdet
  rw [← hdet, Real.sqrt_sq hpos.le]

end BinGram

end Paper60.OpusBases.T1R9
