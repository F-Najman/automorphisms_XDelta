import Paper60.CMBridgeWork.ThetaIdealClasses
import TauCeti.Algebra.Module.ZLattice.Level

/-! # The binary lattice of a translated ideal sum

Scale the image of `J f` in the complex plane by `√(2 / N J)`. Its basis
has squared area `D (N f)²`, and the squared norms are multiples of
`2 N f`. For a dual vector `x` the integral pairings with two basis
vectors give a lattice vector of squared norm `D (N f)² ‖x‖²`.
Consequently the level divides `D N f`. The chosen translates belong
to the larger even lattice from `J`, hence lie in the dual.
-/

namespace Paper60.CMBridgeWork.IdealCharacters.ThetaClasses

open NumberField Ideal Module ZLattice
open scoped NumberField Matrix Real RealInnerProductSpace

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {f : Ideal (𝓞 K)} {D : ℕ}

private theorem area_ideal (σ : K →+* ℂ) (hK : finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ a ∈ I, ∃ b ∈ I,
      4 * ((σ (a : K)).re * (σ (b : K)).im - (σ (a : K)).im * (σ (b : K)).re) ^ 2 =
        D * (absNorm I : ℝ) ^ 2 := by
  have hn := NumberField.discr_ne_zero K
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero (by omega) hK
  let B := finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hK)
  have hi : finrank ℤ I = 2 :=
    (Ideal.finrank_eq_finrank B I hI).trans ((RingOfIntegers.rank K).trans hK)
  let A := finBasisOfFinrankEq ℤ I hi
  let v : Fin 2 → 𝓞 K := (↑) ∘ A
  have hv : v = B ᵥ* (B.toMatrix v).map (algebraMap ℤ (𝓞 K)) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Basis.toMatrix_apply, mul_comm (B _),
      ← Algebra.smul_def, B.sum_repr]
  have hdisc : Algebra.discr ℤ v = B.det v ^ 2 * discr K := by
    rw [hv, Algebra.discr_of_matrix_vecMul, ← Basis.det_apply, ← hv,
      NumberField.discr_eq_discr K B]
  have ht (i j : Fin 2) : (Algebra.trace ℤ (𝓞 K) (v i * v j) : ℝ) =
      2 * (σ (v i : K) * σ (v j : K)).re := by
    rw [← Rat.cast_intCast, Algebra.coe_trace_int,
      TauCeti.NumberField.trace_eq_two_mul_re_of_finrank_eq_two hK σ, show ((v i * v j : 𝓞 K) : K) = (v i : K) * v j from rfl, map_mul]
  have he : (Algebra.discr ℤ v : ℝ) = -(4 *
      ((σ (v 0 : K)).re * (σ (v 1 : K)).im - (σ (v 0 : K)).im * (σ (v 1 : K)).re) ^ 2) := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Int.cast_sub, Int.cast_mul,
      ht, Complex.mul_re]
    ring
  refine ⟨v 0, (A 0).property, v 1, (A 1).property, ?_⟩
  have hdet : (B.det v).natAbs = absNorm I := Ideal.natAbs_det_basis_change B I A
  rw [← neg_inj, ← he, hdisc, hd, ← hdet, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  push_cast
  ring

/-- The factor normalizes a principal ideal in the class to twice its relative norm. -/
def scale (J : good f) : ℝ := √(2 / (absNorm J.val : ℝ))

theorem scale_pos (J : good f) : 0 < scale J := by
  have hn := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr (mem_good.mp J.property).1)
  unfold scale
  positivity

theorem scale_sq (J : good f) : scale J ^ 2 = 2 / (absNorm J.val : ℝ) :=
  Real.sq_sqrt (by positivity)

/-- The scaled embedding into the complex plane. -/
def point (σ : K →+* ℂ) (J : good f) : 𝓞 K →ₗ[ℤ] ℂ :=
  LinearMap.mulLeft ℤ (scale J : ℂ) ∘ₗ
    (σ.comp (algebraMap (𝓞 K) K)).toAddMonoidHom.toIntLinearMap

theorem point_apply (σ : K →+* ℂ) (J : good f) (a : 𝓞 K) :
    point σ J a = (scale J : ℂ) * σ (a : K) := rfl

theorem point_injective (σ : K →+* ℂ) (J : good f) : Function.Injective (point σ J) :=
  fun _ _ h ↦ RingOfIntegers.ext (σ.injective
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos J).ne') h))

def idealImage (σ : K →+* ℂ) (J : good f) (I : Ideal (𝓞 K)) : Submodule ℤ ℂ :=
  (I.restrictScalars ℤ).map (point σ J)

/-- The actual lattice of the ideal sum. -/
def cmLattice (σ : K →+* ℂ) (J : good f) : Submodule ℤ ℂ := idealImage σ J (J.val * f)

theorem mem_image (σ : K →+* ℂ) (J : good f) (I : Ideal (𝓞 K)) {z : ℂ} :
    z ∈ idealImage σ J I ↔ ∃ a ∈ I, point σ J a = z := Iff.rfl

theorem mem_cmLattice (σ : K →+* ℂ) (J : good f) {z : ℂ} :
    z ∈ cmLattice σ J ↔ ∃ a ∈ J.val * f, point σ J a = z := Iff.rfl

theorem point_norm_sq (σ : K →+* ℂ) (hK : finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (J : good f) (a : 𝓞 K) :
    ‖point σ J a‖ ^ 2 = 2 / (absNorm J.val : ℝ) * (absNorm (span {a}) : ℝ) := by
  have hn := NumberField.discr_ne_zero K
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero (by omega) hK
  rw [point_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    scale_sq, ← TauCeti.NumberField.abs_norm_eq_norm_sq_of_finrank_eq_two hK,
    ← Algebra.coe_norm_int, Rat.cast_intCast, Ideal.absNorm_span_singleton,
    Nat.cast_natAbs, Int.cast_abs]

theorem point_norm_sq_of_mem (σ : K →+* ℂ) (hK : finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (J : good f) {a : 𝓞 K} (ha : a ∈ J.val) :
    ‖point σ J a‖ ^ 2 = 2 * ((absNorm (span {a}) / absNorm J.val : ℕ) : ℝ) := by
  have hn := absNorm_eq_zero_iff.not.mpr (mem_good.mp J.property).1
  rw [point_norm_sq σ hK hd, Nat.cast_div (norm_dvd _ ha) (by exact_mod_cast hn)]
  ring

theorem even_image (σ : K →+* ℂ) (hK : finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (J : good f) : ZLattice.IsEven (idealImage σ J J.val) := by
  rintro z ⟨a,ha,rfl⟩
  exact ⟨↑(absNorm (span {a}) / absNorm J.val), by
    rw [point_norm_sq_of_mem σ hK hd J ha, Int.cast_natCast]⟩

theorem cmLattice_le (σ : K →+* ℂ) (J : good f) :
    cmLattice σ J ≤ idealImage σ J J.val := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,Ideal.mul_le_left (show a ∈ J.val * f from ha),rfl⟩

theorem even_cmLattice (σ : K →+* ℂ) (hK : finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (J : good f) : ZLattice.IsEven (cmLattice σ J) :=
  (even_image σ hK hd J).mono (cmLattice_le _ _)

theorem point_mem_dual (σ : K →+* ℂ) (hK : finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (J : good f) {a : 𝓞 K} (ha : a ∈ J.val) : point σ J a ∈ dual (cmLattice σ J) := by
  have h : point σ J a ∈ dual (idealImage σ J J.val) :=
    (even_image σ hK hd J).isIntegral ⟨a,ha,rfl⟩
  exact ZLattice.mem_dual.mpr fun y hy ↦ ZLattice.mem_dual.mp h y (cmLattice_le σ J hy)

theorem cmLattice_norm_sq (σ : K →+* ℂ) (hK : finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (J : good f) {z : ℂ} (hz : z ∈ cmLattice σ J) :
    ∃ n : ℤ, ‖z‖ ^ 2 = 2 * (absNorm f : ℝ) * n := by
  obtain ⟨a,ha,rfl⟩ := (mem_cmLattice σ J).mp hz
  obtain ⟨n,hn⟩ := norm_dvd _ ha
  have hp := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr (mem_good.mp J.property).1)
  refine ⟨n, ?_⟩
  rw [point_norm_sq σ hK hd, hn, map_mul]
  push_cast
  field_simp

/-- Two lattice vectors whose squared area is exactly `D (N f)²`. -/
theorem cmLattice_area (σ : K →+* ℂ) (hK : finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) (J : good f) :
    ∃ a ∈ cmLattice σ J, ∃ b ∈ cmLattice σ J,
      (a.re * b.im - a.im * b.re) ^ 2 = D * (absNorm f : ℝ) ^ 2 := by
  obtain ⟨a,ha,b,hb,h⟩ := area_ideal σ hK hd (J.val * f)
    (mul_ne_zero (mem_good.mp J.property).1 hf)
  refine ⟨point σ J a, ⟨a,ha,rfl⟩, point σ J b, ⟨b,hb,rfl⟩, ?_⟩
  have hp := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr (mem_good.mp J.property).1)
  simp only [point_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]
  rw [show scale J * _ * (scale J * _) - scale J * _ * (scale J * _) =
    scale J ^ 2 * ((σ (a : K)).re * (σ (b : K)).im - (σ (a : K)).im * (σ (b : K)).re)
    from by ring, scale_sq]
  rw [map_mul, Nat.cast_mul] at h
  field_simp
  linear_combination h

/-- In dimension two the integer combination from the two pairings has norm
equal to the norm of the dual vector times the area. -/
private theorem dual_norm_identity (x a b : ℂ) {m n : ℤ}
    (hm : ⟪x,a⟫ = m) (hn : ⟪x,b⟫ = n) :
    ‖m • b - n • a‖ ^ 2 = (a.re * b.im - a.im * b.re) ^ 2 * ‖x‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    zsmul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, sub_zero, ← hm, ← hn, Complex.inner, Complex.conj_re, Complex.conj_im]
  ring

/-- The expected CM level kills the quadratic form on the discriminant group. -/
theorem level_cmLattice_dvd (σ : K →+* ℂ) (hK : finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) (J : good f) :
    level (cmLattice σ J) ∣ D * absNorm f := by
  obtain ⟨a,ha,b,hb,h⟩ := cmLattice_area σ hK hd hf J
  apply ZLattice.level_dvd_iff.mpr
  intro x hx
  obtain ⟨m,hm⟩ := ZLattice.mem_dual.mp hx a ha
  obtain ⟨n,hn⟩ := ZLattice.mem_dual.mp hx b hb
  obtain ⟨r,hr⟩ := cmLattice_norm_sq σ hK hd J ((cmLattice σ J).sub_mem
    ((cmLattice σ J).smul_mem m hb) ((cmLattice σ J).smul_mem n ha))
  rw [dual_norm_identity x a b hm hn, h] at hr
  refine ⟨r, ?_⟩
  apply mul_left_cancel₀ (show (absNorm f : ℝ) ≠ 0 from by
    exact_mod_cast (absNorm_eq_zero_iff.not.mpr hf))
  push_cast
  linear_combination hr

/-- These even lattices are full, since the nonzero level bound rules out
a nontrivial orthogonal complement. -/
theorem isZLattice_cmLattice (σ : K →+* ℂ) (hK : finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) (J : good f)
    [DiscreteTopology (cmLattice σ J)] : IsZLattice ℝ (cmLattice σ J) := by
  constructor
  by_contra h
  have he := level_cmLattice_dvd σ hK hd hf J
  rw [ZLattice.level_eq_zero_of_span_ne_top h, zero_dvd_iff] at he
  have hn := NumberField.discr_ne_zero K
  exact mul_ne_zero (show D ≠ 0 by omega) (absNorm_eq_zero_iff.not.mpr hf) he

end
end Paper60.CMBridgeWork.IdealCharacters.ThetaClasses
