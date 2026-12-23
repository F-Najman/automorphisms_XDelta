import Paper60.SectionSeven.Brandt.GramTheta
import Paper60.SectionSeven.Brandt.GaussCusp
import Paper60.SectionSeven.Brandt.Shell
import Paper60.SectionSeven.Brandt.RationalTrace
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Theta series of quaternary Gram matrices of composite level

`LevelGram N` is `PrimeGram` without primality: an even positive definite `4 × 4` Gram matrix of
determinant `N²` with `N G⁻¹` even integral. Its theta series is a weight-two modular form on
`Γ₀(N)` (Tau Ceti's Hecke–Schoeneberg theorem at the level of the lattice, which divides `N`,
restricted to `Γ₀(N)`).

The Gauss sums `G_L(a, c)` of its real model are the explicit sums
`∑_{r ∈ (ℤ/c)⁴} e(a rᵀGr / (2c))` (`LevelGram.gaussSumC_eq`). An `IsoCert G₀ G₁ N` is an integral
matrix `U`, invertible modulo `N`, with `UᵀG₀U ≡ G₁` as quadratic forms modulo `N`; it makes the
Gauss sums of `G₀` and `G₁` agree at every divisor of `N` (`IsoCert.gSum_eq`). With
`isCusp_sub_of_gaussSum` this gives the cusp forms `thetaDiffL` at composite level.
-/

open Module Matrix.SpecialLinearGroup UpperHalfPlane TauCeti TauCeti.IntegralLattice Complex
open scoped MatrixGroups Matrix Real Pointwise

namespace Paper60.SectionSeven.Brandt

/-! ### Explicit Gauss sums of an integral Gram matrix -/

/-- `e(a · vᵀGv / (2n))` for an integer vector `v`. -/
noncomputable def gTerm (G : Matrix (Fin 4) (Fin 4) ℤ) (a : ℤ) (n : ℕ) (v : Fin 4 → ℤ) : ℂ :=
  cexp (2 * π * Complex.I * ((((a : ℝ) * ((v ⬝ᵥ (G *ᵥ v) : ℤ) : ℝ) / 2) / n : ℝ) : ℂ))

/-- The Gauss sum `∑_{r ∈ (ℤ/n)⁴} e(a · rᵀGr / (2n))`. -/
noncomputable def gSum (G : Matrix (Fin 4) (Fin 4) ℤ) (a : ℤ) (n : ℕ) [NeZero n] : ℂ :=
  ∑ r : Fin 4 → ZMod n, gTerm G a n fun i ↦ ((r i).val : ℤ)

/-- An even symmetric matrix takes even values. -/
theorem even_quad {G : Matrix (Fin 4) (Fin 4) ℤ} (hs : G.transpose = G) (he : ∀ i, Even (G i i))
    (v : Fin 4 → ℤ) : Even (v ⬝ᵥ (G *ᵥ v)) := by
  obtain ⟨d0, h0⟩ := he 0
  obtain ⟨d1, h1⟩ := he 1
  obtain ⟨d2, h2⟩ := he 2
  obtain ⟨d3, h3⟩ := he 3
  have s (i j : Fin 4) : G j i = G i j := by
    have := congrFun₂ hs i j
    simpa using this
  refine ⟨d0 * v 0 ^ 2 + d1 * v 1 ^ 2 + d2 * v 2 ^ 2 + d3 * v 3 ^ 2 + G 0 1 * v 0 * v 1 +
    G 0 2 * v 0 * v 2 + G 0 3 * v 0 * v 3 + G 1 2 * v 1 * v 2 + G 1 3 * v 1 * v 3 +
    G 2 3 * v 2 * v 3, ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  rw [s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3, h0, h1, h2, h3]
  ring

theorem quad_add_smul {G : Matrix (Fin 4) (Fin 4) ℤ} (hs : G.transpose = G) (w z : Fin 4 → ℤ)
    (n : ℤ) :
    (w + n • z) ⬝ᵥ (G *ᵥ (w + n • z)) =
      w ⬝ᵥ (G *ᵥ w) + 2 * n * (w ⬝ᵥ (G *ᵥ z)) + n ^ 2 * (z ⬝ᵥ (G *ᵥ z)) := by
  have hzw : z ⬝ᵥ (G *ᵥ w) = w ⬝ᵥ (G *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hzw]
  ring

/-- `gTerm` only depends on `v` modulo `n`. -/
theorem gTerm_eq_of_cast_eq {G : Matrix (Fin 4) (Fin 4) ℤ} (hs : G.transpose = G)
    (he : ∀ i, Even (G i i)) (a : ℤ) {n : ℕ} [NeZero n] {v w : Fin 4 → ℤ}
    (h : ∀ i, ((v i : ℤ) : ZMod n) = (w i : ZMod n)) : gTerm G a n v = gTerm G a n w := by
  have hd (i : Fin 4) : (n : ℤ) ∣ v i - w i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, h i, sub_self])
  choose z hz using hd
  have hv : v = w + (n : ℤ) • z := by
    funext i
    have := hz i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨m, hm⟩ := even_quad hs he z
  have hq := quad_add_smul hs w z n
  rw [← hv, hm] at hq
  unfold gTerm
  rw [hq]
  generalize w ⬝ᵥ (G *ᵥ w) = X
  generalize w ⬝ᵥ (G *ᵥ z) = Y
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have key : (((a : ℝ) * ((X + 2 * n * Y + n ^ 2 * (m + m) : ℤ) : ℝ) / 2) / n : ℝ) =
      (((a : ℝ) * (X : ℝ) / 2) / n : ℝ) + ((a * Y + a * n * m : ℤ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [key, Complex.ofReal_add, Complex.ofReal_intCast]
  exact Complex.exp_two_pi_mul_I_mul_add_intCast _ _

/-- A certificate that `G₀` and `G₁` are isometric as quadratic forms modulo `N`:
`UᵀG₀U - G₁ = N (Y + Yᵀ)` and `U` is invertible modulo `N` with inverse `V`. -/
structure IsoCert (G₀ G₁ : Matrix (Fin 4) (Fin 4) ℤ) (N : ℕ) where
  U : Matrix (Fin 4) (Fin 4) ℤ
  V : Matrix (Fin 4) (Fin 4) ℤ
  Y : Matrix (Fin 4) (Fin 4) ℤ
  E₁ : Matrix (Fin 4) (Fin 4) ℤ
  E₂ : Matrix (Fin 4) (Fin 4) ℤ
  quad : U.transpose * G₀ * U - G₁ = (N : ℤ) • (Y + Y.transpose)
  inv₁ : U * V = 1 + (N : ℤ) • E₁
  inv₂ : V * U = 1 + (N : ℤ) • E₂

theorem mulVec_dotProduct' (A : Matrix (Fin 4) (Fin 4) ℤ) (w v : Fin 4 → ℤ) :
    (A *ᵥ w) ⬝ᵥ v = w ⬝ᵥ (A.transpose *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

namespace IsoCert

variable {G₀ G₁ : Matrix (Fin 4) (Fin 4) ℤ} {N : ℕ}

theorem quad_apply (cert : IsoCert G₀ G₁ N) (w : Fin 4 → ℤ) :
    (cert.U *ᵥ w) ⬝ᵥ (G₀ *ᵥ (cert.U *ᵥ w)) =
      w ⬝ᵥ (G₁ *ᵥ w) + 2 * N * (w ⬝ᵥ (cert.Y *ᵥ w)) := by
  have e : cert.U.transpose * G₀ * cert.U = G₁ + (N : ℤ) • (cert.Y + cert.Y.transpose) := by
    rw [← cert.quad]
    abel
  have hY : w ⬝ᵥ (cert.Y.transpose *ᵥ w) = w ⬝ᵥ (cert.Y *ᵥ w) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  rw [mulVec_dotProduct', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hY]
  ring

/-- **Gauss sums of mod-`N` isometric forms agree at every divisor of `N`.** -/
theorem gSum_eq (cert : IsoCert G₀ G₁ N) (hs : G₀.transpose = G₀) (he : ∀ i, Even (G₀ i i))
    {n : ℕ} [NeZero n] (hn : n ∣ N) (a : ℤ) : gSum G₀ a n = gSum G₁ a n := by
  let f := Int.castRingHom (ZMod n)
  have hN : ((N : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff N n).mpr hn
  have hmap (A B E : Matrix (Fin 4) (Fin 4) ℤ) (h : A * B = 1 + (N : ℤ) • E) :
      A.map f * B.map f = 1 := by
    have h0 : ((N : ℤ) • E).map f = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        show f (N : ℤ) = 0 from hN, zero_mul, Matrix.zero_apply]
    rw [← Matrix.map_mul, h, Matrix.map_add _ (map_add f),
      Matrix.map_one _ (map_zero f) (map_one f), h0, add_zero]
  have hUV := hmap _ _ _ cert.inv₁
  have hVU := hmap _ _ _ cert.inv₂
  let σ : (Fin 4 → ZMod n) ≃ (Fin 4 → ZMod n) :=
    { toFun := fun r ↦ cert.U.map f *ᵥ r
      invFun := fun r ↦ cert.V.map f *ᵥ r
      left_inv := fun r ↦ by simp [Matrix.mulVec_mulVec, hVU]
      right_inv := fun r ↦ by simp [Matrix.mulVec_mulVec, hUV] }
  unfold gSum
  rw [← σ.sum_comp]
  refine Fintype.sum_congr _ _ fun r ↦ ?_
  let w : Fin 4 → ℤ := fun i ↦ ((r i).val : ℤ)
  have hcast : ∀ i, ((((σ r) i).val : ℤ) : ZMod n) = (((cert.U *ᵥ w) i : ℤ) : ZMod n) := by
    intro i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have e1 : (⇑f ∘ w) = r := by
      funext j
      rw [Function.comp_apply]
      show (((r j).val : ℤ) : ZMod n) = r j
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    change (cert.U.map f *ᵥ r) i = f ((cert.U *ᵥ w) i)
    rw [RingHom.map_mulVec, e1]
  rw [gTerm_eq_of_cast_eq hs he a hcast]
  unfold gTerm
  rw [cert.quad_apply]
  obtain ⟨m, rfl⟩ := hn
  generalize w ⬝ᵥ (G₁ *ᵥ w) = X
  generalize w ⬝ᵥ (cert.Y *ᵥ w) = Y
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have key : (((a : ℝ) * ((X + 2 * ((n * m : ℕ) : ℤ) * Y : ℤ) : ℝ) / 2) / n : ℝ) =
      (((a : ℝ) * (X : ℝ) / 2) / n : ℝ) + ((a * m * Y : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [key, Complex.ofReal_add, Complex.ofReal_intCast]
  exact Complex.exp_two_pi_mul_I_mul_add_intCast _ _

end IsoCert

/-! ### Gram matrices of composite level -/

/-- Certified data of an even positive definite quaternary Gram matrix with `N G⁻¹` even
integral and determinant `N²`. -/
structure LevelGram (N : ℕ) where
  G : Matrix (Fin 4) (Fin 4) ℤ
  symm : G.transpose = G
  even : ∀ i, Even (G i i)
  /-- equals `N • G⁻¹` -/
  H : Matrix (Fin 4) (Fin 4) ℤ
  mul : G * H = (N : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)
  evenH : ∀ i, Even (H i i)
  det : G.det = (N : ℤ) ^ 2
  /-- positive definiteness certificate: `G = Uᵀ D U` with `U` upper unitriangular, `D > 0` -/
  U : Matrix (Fin 4) (Fin 4) ℚ
  D : Fin 4 → ℚ
  posD : ∀ i, 0 < D i
  ldl : G.map (Int.cast : ℤ → ℚ) = U.transpose * Matrix.diagonal D * U
  triU : ∀ i j : Fin 4, j < i → U i j = 0
  diagU : ∀ i, U i i = 1

variable {N : ℕ}

namespace LevelGram

variable (c : LevelGram N)

/-- The same data as a `PrimeGram`-shaped record, to reuse its lattice lemmas that do not
use primality. -/
abbrev toPrimeShape : PrimeGram N where
  G := c.G
  symm := c.symm
  even := c.even
  H := c.H
  mul := c.mul
  evenH := c.evenH
  det := c.det
  U := c.U
  D := c.D
  posD := c.posD
  ldl := c.ldl
  triU := c.triU
  diagU := c.diagU

/-- The rational lattice `ℤ⁴ ⊂ ℚ⁴` with Gram matrix `G`. -/
noncomputable abbrev lattice : IntegralLattice (Fin 4 → ℚ) := c.toPrimeShape.lattice

theorem isPosDef : c.lattice.IsPosDef := c.toPrimeShape.isPosDef

theorem isEven_realModel : ZLattice.IsEven (c.lattice.realModel c.isPosDef) :=
  c.toPrimeShape.isEven_realModel

theorem finrank_realModelSpace :
    finrank ℝ (c.lattice.RealModelSpace c.isPosDef) = 2 * 2 :=
  c.toPrimeShape.finrank_realModelSpace

variable [NeZero N]

theorem det_ne_zero : c.G.det ≠ 0 := by
  rw [c.det]
  exact pow_ne_zero 2 (by exact_mod_cast NeZero.ne N)

instance : c.lattice.IsNondegenerate :=
  isNondegenerate_ofGramMatrix _ _ _ (by convert c.det_ne_zero)

theorem map_H : c.H.map (Int.cast : ℤ → ℚ) = (N : ℚ) • (c.G.map (Int.cast : ℤ → ℚ))⁻¹ := by
  have hdet : IsUnit (c.G.map (Int.cast : ℤ → ℚ)).det := by
    have h : (c.G.map (Int.cast : ℤ → ℚ)).det = (c.G.det : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) c.G).symm
    rw [h, isUnit_iff_ne_zero]
    exact_mod_cast c.det_ne_zero
  have hGH : c.G.map (Int.cast : ℤ → ℚ) * c.H.map (Int.cast : ℤ → ℚ) =
      (N : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    ext i j
    have h := congrFun₂ c.mul i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h ⊢
    exact_mod_cast h
  calc c.H.map (Int.cast : ℤ → ℚ)
      = (c.G.map (Int.cast : ℤ → ℚ))⁻¹ * (c.G.map (Int.cast : ℤ → ℚ) * c.H.map Int.cast) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ hdet).symm
    _ = _ := by rw [hGH, Matrix.mul_smul, Matrix.mul_one]

theorem level_lattice_dvd : c.lattice.level ∣ N := by
  have h := (c.lattice.level_dvd_iff_gramMatrix
    (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.toPrimeShape.G c.toPrimeShape.isSymm) N).mpr
    ⟨c.H, c.evenH, by
      simp only [lattice, PrimeGram.lattice, gramMatrix_ofGramMatrix]
      exact c.map_H⟩
  exact_mod_cast h

theorem level_dvd : ZLattice.level (c.lattice.realModel c.isPosDef) ∣ N := by
  rw [level_realModel]
  exact c.level_lattice_dvd

theorem le_level : (CongruenceSubgroup.Gamma0 N).map (mapGL ℝ) ≤
    (CongruenceSubgroup.Gamma0 (ZLattice.level (c.lattice.realModel c.isPosDef))).map
      (mapGL ℝ) :=
  Subgroup.map_mono (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd c.level_dvd)

/-- The theta series as a modular form on `Γ₀(N)`. -/
noncomputable def thetaForm : ModularForm ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)) 2 :=
  ModularForm.restrict c.le_level
    (ZLattice.thetaFormGamma0 c.isEven_realModel (k := 2) c.finrank_realModelSpace
      c.toPrimeShape.nebentypus_realModel_lattice)

theorem coe_thetaForm : ⇑c.thetaForm = ZLattice.thetaSeries (c.lattice.realModel c.isPosDef) :=
  ZLattice.coe_thetaFormGamma0 c.isEven_realModel c.finrank_realModelSpace
    c.toPrimeShape.nebentypus_realModel_lattice

theorem coeff_thetaForm (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 c.thetaForm).coeff m =
      (Nat.card {v : Fin 4 → ℤ // v ⬝ᵥ (c.G *ᵥ v) = 2 * m} : ℂ) := by
  rw [c.coe_thetaForm, c.toPrimeShape.isEven.qExpansion_thetaSeries_realModel_coeff c.isPosDef m,
    c.toPrimeShape.representationNumber_lattice]

omit [NeZero N] in
theorem covolume_realModel [MeasurableSpace (c.lattice.RealModelSpace c.isPosDef)]
    [BorelSpace (c.lattice.RealModelSpace c.isPosDef)] :
    ZLattice.covolume (c.lattice.realModel c.isPosDef) = N := by
  have hdet : ZLattice.det (c.lattice.realModel c.isPosDef) = (N : ℝ) ^ 2 := by
    rw [det_realModel, c.toPrimeShape.determinant_lattice]
    push_cast
    rfl
  have hpos := ZLattice.covolume_pos (c.lattice.realModel c.isPosDef) MeasureTheory.volume
  rw [ZLattice.det_def] at hdet
  exact (pow_left_inj₀ hpos.le (Nat.cast_nonneg N) two_ne_zero).mp hdet

/-- Integer coordinates of the real model. -/
noncomputable def coordEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] c.lattice.realModel c.isPosDef :=
  (ofGramMatrixBasisFunEquiv c.G c.toPrimeShape.isSymm).trans
    (c.lattice.realModelCarrierEquiv c.isPosDef)

omit [NeZero N] in
theorem norm_sq_coordEquiv (v : Fin 4 → ℤ) :
    ‖((c.coordEquiv v : c.lattice.RealModelSpace c.isPosDef))‖ ^ 2 =
      ((v ⬝ᵥ (c.G *ᵥ v) : ℤ) : ℝ) := by
  change ‖c.lattice.realModelMap c.isPosDef
    ((ofGramMatrixBasisFunEquiv c.G c.toPrimeShape.isSymm v : Fin 4 → ℚ))‖ ^ 2 = _
  rw [norm_sq_realModelMap, coe_ofGramMatrixBasisFunEquiv_apply]
  have e := norm_ofGramMatrix_basisFun_intCast c.G c.toPrimeShape.isSymm v
  erw [e]
  rw [Matrix.dotProduct_mulVec]
  push_cast
  rfl

/-- Classes of `(ℤ/n)⁴` give the classes of `L / nL`. -/
noncomputable def toQuot (n : ℕ) (r : Fin 4 → ZMod n) :
    c.lattice.realModel c.isPosDef ⧸ ((n : ℝ) • c.lattice.realModel c.isPosDef).submoduleOf
      (c.lattice.realModel c.isPosDef) :=
  Submodule.Quotient.mk (c.coordEquiv fun i ↦ ((r i).val : ℤ))

omit [NeZero N] in
theorem toQuot_bijective (n : ℕ) [NeZero n] : Function.Bijective (c.toQuot n) := by
  constructor
  · intro r r' h
    rw [toQuot, toQuot, Submodule.Quotient.eq] at h
    obtain ⟨w, hw⟩ := ZLattice.mem_smul_submoduleOf_iff.mp h
    have e : (fun i ↦ ((r i).val : ℤ)) - (fun i ↦ ((r' i).val : ℤ)) =
        n • c.coordEquiv.symm w := by
      apply c.coordEquiv.injective
      rw [map_sub, map_nsmul, LinearEquiv.apply_symm_apply, hw]
    funext i
    have h1 := congrFun e i
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] at h1
    have h2 := congrArg (Int.cast : ℤ → ZMod n) h1
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul] at h2
    exact sub_eq_zero.mp h2
  · intro y
    induction y using Submodule.Quotient.induction_on with | H x
    set v := c.coordEquiv.symm x
    refine ⟨fun i ↦ (v i : ZMod n), ?_⟩
    have hd (i : Fin 4) : (n : ℤ) ∣ (((v i : ZMod n)).val : ℤ) - v i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp
    choose z hz using hd
    rw [toQuot, Submodule.Quotient.eq]
    apply ZLattice.mem_smul_submoduleOf_iff.mpr
    refine ⟨c.coordEquiv z, ?_⟩
    have e : (fun i ↦ (((v i : ZMod n)).val : ℤ)) = v + n • z := by
      funext i
      have := hz i
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      linarith
    rw [e, map_add, map_nsmul, LinearEquiv.apply_symm_apply]
    abel

omit [NeZero N] in
/-- **The Gauss sums of the real model are the explicit sums `gSum`.** -/
theorem gaussSumC_eq (a : ℤ) (n : ℕ) [NeZero n] :
    gaussSumC (c.lattice.realModel c.isPosDef) c.isEven_realModel a n = gSum c.G a n := by
  classical
  let _ := Fintype.ofFinite (c.lattice.realModel c.isPosDef ⧸
    ((n : ℝ) • c.lattice.realModel c.isPosDef).submoduleOf (c.lattice.realModel c.isPosDef))
  rw [← gaussSum_eq_gaussSumC, ZLattice.gaussSum_def]
  symm
  refine Fintype.sum_bijective (c.toQuot n) (c.toQuot_bijective n) _ _ fun r ↦ ?_
  rw [toQuot, ZLattice.gaussTerm_mk, c.norm_sq_coordEquiv]
  simp [gTerm]

end LevelGram

/-- A certified Gram matrix of level dividing `N` with its shell counts up to norm `2T`. -/
structure CountedLevelGram (N T : ℕ) extends LevelGram N where
  B : Fin 4 → ℕ
  counts : List ℕ
  hB : ∀ i, H i i * (2 * T) < (N : ℤ) * ((B i : ℤ) + 1) ^ 2
  hcounts : boxCounts G B T = counts

variable {T : ℕ} [NeZero N]

theorem CountedLevelGram.card (c : CountedLevelGram N T) {n : ℕ} (hn : n ≤ T) :
    Nat.card {v : Fin 4 → ℤ // v ⬝ᵥ (c.G *ᵥ v) = 2 * n} = c.counts.getD n 0 := by
  rw [← c.hcounts]
  exact card_shell_eq c.G c.B T (box_of_cert c.G c.H N (NeZero.pos N) c.symm c.mul
    (psd_of_ldl c.G c.U c.D (fun i ↦ (c.posD i).le) c.ldl) c.B T c.hB) hn

/-- The cusp form `θ_a - θ_b` on `Γ₀(N)`, given a mod-`N` isometry from `b` to `a`. -/
noncomputable def thetaDiffL (a b : CountedLevelGram N T) (cert : IsoCert b.G a.G N) :
    Paper60.IndependentWork.HeckeInclusion.SH (CongruenceSubgroup.Gamma0 N) :=
  letI : MeasurableSpace (a.lattice.RealModelSpace a.isPosDef) := borel _
  haveI : BorelSpace (a.lattice.RealModelSpace a.isPosDef) := ⟨rfl⟩
  letI : MeasurableSpace (b.lattice.RealModelSpace b.isPosDef) := borel _
  haveI : BorelSpace (b.lattice.RealModelSpace b.isPosDef) := ⟨rfl⟩
  thetaCuspDiffGauss a.thetaForm b.thetaForm (a.lattice.realModel a.isPosDef)
    (b.lattice.realModel b.isPosDef) a.isEven_realModel b.isEven_realModel
    a.finrank_realModelSpace b.finrank_realModelSpace
    (a.covolume_realModel.trans b.covolume_realModel.symm) a.coe_thetaForm b.coe_thetaForm
    fun n _ hn x ↦ by
      rw [a.gaussSumC_eq, b.gaussSumC_eq]
      exact (cert.gSum_eq b.symm b.even hn x).symm

/-- Integer coefficients of `θ_a - θ_b`. -/
def countDiffL {N' T' : ℕ} (a b : CountedLevelGram N' T') (n : ℕ) : ℤ :=
  (a.counts.getD n 0 : ℤ) - (b.counts.getD n 0 : ℤ)

theorem coeffLin_thetaDiffL (a b : CountedLevelGram N T) (cert : IsoCert b.G a.G N) {n : ℕ}
    (hn : n ≤ T) :
    Paper60.CharacterHeckeWork.Hecke510.coeffLin N n (thetaDiffL a b cert) =
      (countDiffL a b n : ℂ) := by
  let _ : MeasurableSpace (a.lattice.RealModelSpace a.isPosDef) := borel _
  have _ : BorelSpace (a.lattice.RealModelSpace a.isPosDef) := ⟨rfl⟩
  let _ : MeasurableSpace (b.lattice.RealModelSpace b.isPosDef) := borel _
  have _ : BorelSpace (b.lattice.RealModelSpace b.isPosDef) := ⟨rfl⟩
  rw [thetaDiffL, coeffLin_thetaCuspDiffGauss, a.coeff_thetaForm, b.coeff_thetaForm,
    a.card hn, b.card hn, countDiffL]
  push_cast
  rfl


end Paper60.SectionSeven.Brandt
