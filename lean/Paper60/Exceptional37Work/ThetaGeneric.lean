import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.LinearAlgebra.IntegralLattice.Level
import TauCeti.LinearAlgebra.IntegralLattice.Even
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Gram
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
import TauCeti.Algebra.Module.ZLattice.Level
import Paper60.Congruence

/-!
# Theta series of even quaternary lattices of level `37`

For an integral symmetric `4 × 4` Gram matrix `G` with even diagonal, determinant `37²` and
`37 G⁻¹` integral with even diagonal (and not `G⁻¹` itself), the lattice `ℤ⁴` with Gram matrix `G`
is even of level `37` with square signed discriminant.  By the Hecke–Schoeneberg theorem
(`ZLattice.thetaFormGamma0`) its theta series is a weight-two modular form on `Γ₀(37)`, whose
`q^m` coefficient is the number of `v ∈ ℤ⁴` with `vᵀ G v = 2m`.
-/

namespace Paper60.Theta37

open TauCeti TauCeti.IntegralLattice Matrix CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

noncomputable section

variable (G : Matrix (Fin 4) (Fin 4) ℤ) (hG : G.IsSymm)

/-- The lattice `ℤ⁴ ⊂ ℚ⁴` with Gram matrix `G`. -/
abbrev lat : IntegralLattice (Fin 4 → ℚ) := ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG

/-- The integral quadratic form `v ↦ vᵀ G v`. -/
def qf (v : Fin 4 → ℤ) : ℤ := (v ᵥ* G) ⬝ᵥ v

theorem norm_equiv (v : Fin 4 → ℤ) :
    (lat G hG).norm (ofGramMatrixBasisFunEquiv G hG v : Fin 4 → ℚ) = (qf G v : ℚ) := by
  rw [coe_ofGramMatrixBasisFunEquiv_apply, norm_ofGramMatrix_basisFun_intCast]
  rfl

theorem isPosDef_of (h : ∀ v : Fin 4 → ℤ, v ≠ 0 → 0 < qf G v) : (lat G hG).IsPosDef := by
  rw [isPosDef_iff_posDef_integralNorm]
  intro x hx
  obtain ⟨v, rfl⟩ := (ofGramMatrixBasisFunEquiv G hG).surjective x
  have hv : v ≠ 0 := by
    rintro rfl
    exact hx (map_zero _)
  have hc : ((lat G hG).integralNorm (ofGramMatrixBasisFunEquiv G hG v) : ℚ) = qf G v := by
    rw [integralNorm_cast]
    exact norm_equiv G hG v
  have h1 := h v hv
  exact_mod_cast hc ▸ (show (0 : ℚ) < qf G v by exact_mod_cast h1)

theorem isEven_of (h : ∀ i, Even (G i i)) : (lat G hG).IsEven :=
  (isEven_ofGramMatrix_iff _ G hG).mpr h

/-- Representation numbers as finite counts, given a box containing the shell. -/
theorem representationNumber_eq (n : ℤ) (box : Finset (Fin 4 → ℤ))
    (hbox : ∀ v, qf G v = n → v ∈ box) :
    (lat G hG).representationNumber (n : ℚ) = (box.filter fun v ↦ qf G v = n).card := by
  classical
  rw [representationNumber_def]
  have hset : (lat G hG).vectorsOfNorm (n : ℚ) =
      (ofGramMatrixBasisFunEquiv G hG) '' ↑(box.filter fun v ↦ qf G v = n) := by
    ext x
    obtain ⟨v, rfl⟩ := (ofGramMatrixBasisFunEquiv G hG).surjective x
    simp only [mem_vectorsOfNorm, Set.mem_image, Finset.coe_filter, Set.mem_ofPred_eq,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    rw [norm_equiv]
    constructor
    · intro hq
      have hq' : qf G v = n := by exact_mod_cast hq
      exact ⟨hbox v hq', hq'⟩
    · rintro ⟨-, hq⟩
      rw [hq]
  rw [hset, Set.ncard_image_of_injective _ (ofGramMatrixBasisFunEquiv G hG).injective,
    Set.ncard_coe_finset]

section Level

variable (A : Matrix (Fin 4) (Fin 4) ℤ)

theorem nondegenerate_of (hdet : G.det ≠ 0) : (lat G hG).IsNondegenerate :=
  ⟨(determinant_ne_zero_iff _).mp (by rw [determinant_ofGramMatrix]; exact hdet)⟩

/-- `A` is the adjugate: `A G = d • 1`. -/
theorem inv_eq (d : ℤ) (hd : d ≠ 0) (hA : A * G = d • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :
    (G.map (Int.cast : ℤ → ℚ))⁻¹ = ((d : ℚ)⁻¹) • A.map (Int.cast : ℤ → ℚ) := by
  apply Matrix.inv_eq_left_inv
  have h : A.map (Int.cast : ℤ → ℚ) * G.map (Int.cast : ℤ → ℚ) =
      (d : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    ext i j
    have := congrFun (congrFun hA i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at this ⊢
    split_ifs at this ⊢ <;> exact_mod_cast this
  rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hd), one_smul]

theorem level_eq_37 (hdet : G.det ≠ 0)
    (hA : A * G = (1369 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (M : Matrix (Fin 4) (Fin 4) ℤ) (hM : ∀ i j, A i j = 37 * M i j) (hMe : ∀ i, Even (M i i))
    (i₀ : Fin 4) (hi₀ : ¬ (1369 : ℤ) ∣ A i₀ i₀) :
    (lat G hG).level = 37 := by
  have := nondegenerate_of G hG hdet
  have hgram := gramMatrix_ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG
  have hinv := inv_eq G A 1369 (by norm_num) hA
  have hdvd : ((lat G hG).level : ℤ) ∣ 37 := by
    rw [level_dvd_iff_gramMatrix _ (ofGramMatrix.basis _ G hG), hgram]
    refine ⟨M, hMe, ?_⟩
    rw [hinv]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hM i j]
    push_cast
    ring
  have hne : ¬ ((lat G hG).level : ℤ) ∣ 1 := by
    rw [level_dvd_iff_gramMatrix _ (ofGramMatrix.basis _ G hG), hgram]
    rintro ⟨M', -, hM'⟩
    rw [hinv] at hM'
    have h := congrFun (congrFun hM' i₀) i₀
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
    apply hi₀
    refine ⟨M' i₀ i₀, ?_⟩
    have : ((A i₀ i₀ : ℤ) : ℚ) = ((1369 * M' i₀ i₀ : ℤ) : ℚ) := by
      push_cast at h ⊢
      rw [h]
      field_simp
    exact_mod_cast this
  have h37 : (lat G hG).level ∣ 37 := by exact_mod_cast hdvd
  rcases (Nat.prime_def.mp (by decide : Nat.Prime 37)).2 _ h37 with h | h
  · exact absurd (by rw [h]; norm_num) hne
  · exact h

end Level

/-! ### The theta form -/

variable {G hG}

/-- The data making `lat G` an even lattice of level `37` and determinant `37²`. -/
structure Data (G : Matrix (Fin 4) (Fin 4) ℤ) (hG : G.IsSymm) : Prop where
  posDef : (lat G hG).IsPosDef
  even : (lat G hG).IsEven
  level : (lat G hG).level = 37
  det : G.det = 1369

theorem Data.realEven (h : Data G hG) : ZLattice.IsEven ((lat G hG).realModel h.posDef) :=
  (isEven_realModel_iff _ h.posDef).mpr h.even

theorem Data.finrank (h : Data G hG) :
    Module.finrank ℝ ((lat G hG).RealModelSpace h.posDef) = 2 * 2 := by
  rw [RealModelSpace.finrank_eq, finrank_carrier, Module.finrank_fin_fun]

theorem Data.nebentypus (h : Data G hG) :
    h.realEven.nebentypus ℂ ⟨2, by rw [h.finrank]⟩ = 1 := by
  apply (ZLattice.IsEven.nebentypus_eq_one_iff_isSquare _ _).mpr
  refine ⟨37, ?_⟩
  rw [signedDiscr_realModel, finrank_carrier, Module.finrank_fin_fun, determinant_ofGramMatrix,
    h.det]
  norm_num

theorem Data.level_real (h : Data G hG) : ZLattice.level ((lat G hG).realModel h.posDef) = 37 := by
  rw [level_realModel, h.level]

/-- The group `Γ₀(37)` in `GL₂(ℝ)`, in the project's normalization. -/
abbrev G37 := (gammaDelta 37 ⊤).map (mapGL ℝ)

theorem gammaDelta37_eq : gammaDelta 37 ⊤ = Gamma0 37 := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- **The theta form** of `lat G`, a weight-two modular form on `Γ₀(37)`. -/
def thetaForm (h : Data G hG) : ModularForm G37 2 :=
  (ZLattice.thetaFormGamma0 h.realEven (k := 2) h.finrank h.nebentypus).mcast rfl
    (by rw [h.level_real]; exact congrArg (Subgroup.map (mapGL ℝ)) gammaDelta37_eq)

theorem coe_thetaForm (h : Data G hG) :
    ⇑(thetaForm h) = ZLattice.thetaSeries ((lat G hG).realModel h.posDef) := by
  dsimp only [thetaForm, ModularForm.coe_mcast]
  exact ZLattice.coe_thetaFormGamma0 h.realEven h.finrank h.nebentypus

theorem thetaForm_coeff (h : Data G hG) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (thetaForm h)).coeff m =
      ((lat G hG).representationNumber (2 * m) : ℂ) := by
  rw [coe_thetaForm]
  exact IsEven.qExpansion_thetaSeries_realModel_coeff h.even h.posDef m

end

end Paper60.Theta37
