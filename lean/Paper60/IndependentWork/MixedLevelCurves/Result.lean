import Paper60.CompactCurve
import Paper60.IndependentWork.MixedLevelConjugacy.Result

/-!
# Remark 10.8: the mixed-level curve isomorphism

For `M ≠ 0`, `M² ∣ N` and `Δ = {u ∈ (ℤ/Nℤ)ˣ : u ≡ ±1 (mod N/M)}`, the reviewed group equality
`MixedLevelConjugacy.result` (conjugation by `diag(M,1)` carries `Γ_Δ(N)` onto
`±(Γ(M) ∩ Γ₁(N/M))`) is lifted to a biholomorphism of compactified modular curves

  `X_Δ(N) = Paper60.Analytic.Curve (Γ_Δ(N)) ≃ₘ Paper60.Analytic.Curve (Γ(M) ∩ Γ₁(N/M))`,

given on the open part by `z ↦ M z` and sending cusps to cusps.  For `N = M²` the target is
`Curve (Γ(M)) = X(M)`.

The real matrix `diag(M,1)` is replaced by its determinant-one normalization
`diag(√M, 1/√M) ∈ SL(2,ℝ)`, which induces the same conjugation and the same Möbius map.
The biholomorphism is Tau Ceti's `Subgroup.CompactifiedQuotient.conjBiholomorph`
(functoriality of the compactified quotient under conjugation, including the cusp charts).
No classification and no Ogg-type input is used.
-/

namespace Paper60.IndependentWork.MixedLevelCurves

open scoped MatrixGroups Pointwise Manifold UpperHalfPlane ContDiff
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ConjAct
open Paper60.Analytic
open Paper60.IndependentWork.MixedLevelConjugacy

/-! ## The normalized diagonal matrix -/

theorem sqrt_ne_zero (M : ℕ) [NeZero M] : Real.sqrt M ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))

theorem sqrt_mul_self (M : ℕ) : Real.sqrt M * Real.sqrt M = M :=
  Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- `diag(√M, 1/√M) ∈ SL(2,ℝ)`, the determinant-one normalization of `diag(M,1)`. -/
noncomputable def sqrtDiagSL (M : ℕ) [NeZero M] : SL(2, ℝ) :=
  ⟨!![Real.sqrt M, 0; 0, (Real.sqrt M)⁻¹], by
    rw [Matrix.det_fin_two_of]; field_simp [sqrt_ne_zero M]; ring⟩

@[simp] theorem coe_sqrtDiagSL (M : ℕ) [NeZero M] :
    ((sqrtDiagSL M : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.sqrt M, 0; 0, (Real.sqrt M)⁻¹] := rfl

/-- The class of `diag(√M, 1/√M)` in `PSL(2,ℝ)`. -/
noncomputable def sqrtDiag (M : ℕ) [NeZero M] : PSL(2, ℝ) := (sqrtDiagSL M : PSL(2, ℝ))

/-- `diag(√M, 1/√M)` acts on `ℍ` as `z ↦ M z`. -/
theorem coe_sqrtDiag_smul (M : ℕ) [NeZero M] (z : ℍ) :
    ((sqrtDiag M • z : ℍ) : ℂ) = (M : ℂ) * z := by
  rw [sqrtDiag, UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hs : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_ne_zero M)
  have hsq : (Real.sqrt M : ℂ) * (Real.sqrt M : ℂ) = M := by
    rw [← Complex.ofReal_mul, sqrt_mul_self]; simp
  simp only [coe_sqrtDiagSL, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Algebra.algebraMap_self,
    RingHom.id_apply, Complex.ofReal_zero, Complex.ofReal_inv, zero_mul, add_zero, zero_add]
  field_simp
  rw [← hsq]; ring

/-! ## The conjugation in `SL(2,ℝ)` and `PSL(2,ℝ)` -/

/-- If `diag(M,1) g diag(M,1)⁻¹ = h` in `GL(2,ℝ)`, then `diag(√M,1/√M)` conjugates the real images
of `g` to `h` in `SL(2,ℝ)`. -/
theorem sqrtDiagSL_conj {M : ℕ} [NeZero M] {g h : SL(2, ℤ)}
    (he : diagGL M * mapGL ℝ g * (diagGL M)⁻¹ = mapGL ℝ h) :
    sqrtDiagSL M * map (Int.castRingHom ℝ) g * (sqrtDiagSL M)⁻¹ = map (Int.castRingHom ℝ) h := by
  obtain ⟨h00, h01, h10, h11⟩ := (conj_eq_iff M g h).mp he
  rw [mul_inv_eq_iff_eq_mul]
  have hs := sqrt_ne_zero M
  have hsq := sqrt_mul_self M
  apply Subtype.ext
  change ((sqrtDiagSL M : Matrix (Fin 2) (Fin 2) ℝ) *
      ((map (Int.castRingHom ℝ) g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
    ((map (Int.castRingHom ℝ) h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (sqrtDiagSL M : Matrix (Fin 2) (Fin 2) ℝ)
  simp only [coe_sqrtDiagSL, map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h11, ← h10]
  all_goals
    generalize Real.sqrt (M : ℝ) = s at hs hsq ⊢
    first
      | ring1
      | (rw [← hsq]; field_simp)

/-- The same conjugation in `PSL(2,ℝ)`, through `sl2zToPSL2R`. -/
theorem sqrtDiag_conj {M : ℕ} [NeZero M] {g h : SL(2, ℤ)}
    (he : diagGL M * mapGL ℝ g * (diagGL M)⁻¹ = mapGL ℝ h) :
    sqrtDiag M * sl2zToPSL2R g * (sqrtDiag M)⁻¹ = sl2zToPSL2R h := by
  simp only [sqrtDiag, sl2zToPSL2R_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    sqrtDiagSL_conj he]

/-- `±Γ` and `Γ` have the same image in `PSL(2,ℝ)`. -/
theorem projectiveGroup_pmSubgroup (H : Subgroup SL(2, ℤ)) :
    projectiveGroup (pmSubgroup H) = projectiveGroup H := by
  apply le_antisymm
  · rintro _ ⟨g, hg | hg, rfl⟩
    · exact ⟨g, hg, rfl⟩
    · exact ⟨-g, hg, sl2zToPSL2R_neg g⟩
  · exact Subgroup.map_mono (le_pmSubgroup H)

/-- **Remark 10.8 in `PSL(2,ℝ)`.** `diag(√M,1/√M)` conjugates the image of `Γ_Δ(N)` onto the image
of `Γ(M) ∩ Γ₁(N/M)`. -/
theorem conj_projectiveGroup {M N : ℕ} [NeZero M] (hMN : M ^ 2 ∣ N) :
    toConjAct (sqrtDiag M) • projectiveGroup (gammaDelta N (mixedDelta N M (dvd_of_sq_dvd' hMN))) =
      projectiveGroup (Gamma M ⊓ Gamma1 (N / M)) := by
  rw [← projectiveGroup_pmSubgroup (Gamma M ⊓ Gamma1 (N / M))]
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨h, hh, he⟩ := conj_mem_of_mem hMN hg
    exact ⟨h, hh, by rw [toConjAct_smul, sqrtDiag_conj he]⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨g, hg, he⟩ := mem_of_conj_mem hMN hh
    exact ⟨sl2zToPSL2R g, ⟨g, hg, rfl⟩, by rw [toConjAct_smul, sqrtDiag_conj he]⟩

/-- The principal-level case `N = M²`: the image is that of `Γ(M)`. -/
theorem conj_projectiveGroup_sq (M : ℕ) [NeZero M] :
    toConjAct (sqrtDiag M) •
        projectiveGroup (gammaDelta (M ^ 2) (mixedDelta (M ^ 2) M (dvd_of_sq_dvd' dvd_rfl))) =
      projectiveGroup (Gamma M) := by
  rw [conj_projectiveGroup (M := M) (N := M ^ 2) dvd_rfl, sq_div_self, Gamma_inf_Gamma1_self]

/-! ## The biholomorphisms of compactified curves -/

/-- `X_Δ(N) ≅ X(Γ(M) ∩ Γ₁(N/M))` for `M² ∣ N`, `Δ = {±1 mod N/M}`. -/
noncomputable def mixedLevelBiholomorph {M N : ℕ} [NeZero M] (hMN : M ^ 2 ∣ N) :
    Curve (gammaDelta N (mixedDelta N M (dvd_of_sq_dvd' hMN))) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      Curve (Gamma M ⊓ Gamma1 (N / M)) :=
  Subgroup.CompactifiedQuotient.conjBiholomorph (conj_projectiveGroup hMN)

/-- `X_Δ(M²) ≅ X(M)` for `Δ = {±1 mod M}`. -/
noncomputable def principalLevelBiholomorph (M : ℕ) [NeZero M] :
    Curve (gammaDelta (M ^ 2) (mixedDelta (M ^ 2) M (dvd_of_sq_dvd' dvd_rfl))) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      Curve (Gamma M) :=
  Subgroup.CompactifiedQuotient.conjBiholomorph (conj_projectiveGroup_sq M)

theorem mixedLevelBiholomorph_ofQuotient {M N : ℕ} [NeZero M] (hMN : M ^ 2 ∣ N) (z : ℍ) :
    mixedLevelBiholomorph hMN (.ofQuotient (Quotient.mk'' z)) =
      .ofQuotient (Quotient.mk'' (sqrtDiag M • z)) := rfl

theorem principalLevelBiholomorph_ofQuotient (M : ℕ) [NeZero M] (z : ℍ) :
    principalLevelBiholomorph M (.ofQuotient (Quotient.mk'' z)) =
      .ofQuotient (Quotient.mk'' (sqrtDiag M • z)) := rfl

theorem mixedLevelBiholomorph_ofCusp {M N : ℕ} [NeZero M] (hMN : M ^ 2 ∣ N)
    (c : (projectiveGroup (gammaDelta N (mixedDelta N M (dvd_of_sq_dvd' hMN)))).CuspOrbit) :
    mixedLevelBiholomorph hMN (.ofCusp c) =
      .ofCusp (Subgroup.cuspOrbitConjEquiv (conj_projectiveGroup hMN) c) := rfl

theorem principalLevelBiholomorph_ofCusp (M : ℕ) [NeZero M]
    (c : (projectiveGroup
      (gammaDelta (M ^ 2) (mixedDelta (M ^ 2) M (dvd_of_sq_dvd' dvd_rfl)))).CuspOrbit) :
    principalLevelBiholomorph M (.ofCusp c) =
      .ofCusp (Subgroup.cuspOrbitConjEquiv (conj_projectiveGroup_sq M) c) := rfl

/-- The point of `ℍ` with coordinate `M z` is `diag(√M,1/√M) • z`. -/
theorem eq_sqrtDiag_smul {M : ℕ} [NeZero M] {z w : ℍ} (hw : (w : ℂ) = M * z) :
    w = sqrtDiag M • z :=
  UpperHalfPlane.ext (hw.trans (coe_sqrtDiag_smul M z).symm)

/-- **Remark 10.8, curves.**  For `M ≠ 0`, `M² ∣ N` and `Δ = {u ≡ ±1 mod N/M}`, there is a
biholomorphism of compactified analytic curves `X_Δ(N) ≅ X(Γ(M) ∩ Γ₁(N/M))` which on the open
part is induced by `z ↦ M z` and sends cusps to cusps; for `N = M²` the target is `X(M)`. -/
theorem result :
    (∀ (M N : ℕ) [NeZero M] (hMN : M ^ 2 ∣ N),
      ∃ φ : Curve (gammaDelta N (mixedDelta N M (dvd_of_sq_dvd' hMN))) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
          Curve (Gamma M ⊓ Gamma1 (N / M)),
        (∀ z w : ℍ, (w : ℂ) = M * z →
          φ (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' w)) ∧
        (∀ c, ∃ c', φ (.ofCusp c) = .ofCusp c')) ∧
    (∀ (M : ℕ) [NeZero M],
      ∃ φ : Curve (gammaDelta (M ^ 2) (mixedDelta (M ^ 2) M (dvd_of_sq_dvd' dvd_rfl))) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
          Curve (Gamma M),
        (∀ z w : ℍ, (w : ℂ) = M * z →
          φ (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' w)) ∧
        (∀ c, ∃ c', φ (.ofCusp c) = .ofCusp c')) :=
  ⟨fun M N _ hMN => ⟨mixedLevelBiholomorph hMN,
      fun z w hw => by rw [eq_sqrtDiag_smul hw]; rfl,
      fun c => ⟨_, mixedLevelBiholomorph_ofCusp hMN c⟩⟩,
    fun M _ => ⟨principalLevelBiholomorph M,
      fun z w hw => by rw [eq_sqrtDiag_smul hw]; rfl,
      fun c => ⟨_, principalLevelBiholomorph_ofCusp M c⟩⟩⟩

end Paper60.IndependentWork.MixedLevelCurves
