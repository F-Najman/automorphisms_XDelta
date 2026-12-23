import Paper60.CMBridgeWork.ThetaLevelSupport

/-! # The dual lattice at a prime of the theta conductor

Rotation through a right angle and multiplication by the area carry
a dual vector to a vector of the original lattice. If its relative norm
is divisible by p, this dual vector already pairs integrally with the
lattice obtained by deleting a prime of the conductor.
-/

namespace Paper60.CMBridgeWork.IdealCharacters.ThetaClasses

open NumberField Ideal Module ZLattice
open scoped NumberField Matrix Real RealInnerProductSpace

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {f : Ideal (𝓞 K)} {D p : ℕ}

private def area (a b : ℂ) := a.re * b.im - a.im * b.re

/-- Two arbitrary elements of an ideal span a parallelogram of area
an integral multiple of the area of that ideal. -/
private theorem ideal_area_mul (σ : K →+* ℂ) (hK : finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    {x y : 𝓞 K} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ r : ℤ, (2 * area (σ (x : K)) (σ (y : K))) ^ 2 =
        D * (absNorm I : ℝ) ^ 2 * r ^ 2 := by
  have hn := NumberField.discr_ne_zero K
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero (by omega) hK
  let B := finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hK)
  let A := finBasisOfFinrankEq ℤ I
    ((Ideal.finrank_eq_finrank B I hI).trans ((RingOfIntegers.rank K).trans hK))
  let v : Fin 2 → 𝓞 K := (↑) ∘ A
  let z : Fin 2 → I := ![⟨x,hx⟩,⟨y,hy⟩]
  let w : Fin 2 → 𝓞 K := (↑) ∘ z
  have hv : v = B ᵥ* (B.toMatrix v).map (algebraMap ℤ (𝓞 K)) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Basis.toMatrix_apply, mul_comm (B _),
      ← Algebra.smul_def, B.sum_repr]
  have hw : w = v ᵥ* (A.toMatrix z).map (algebraMap ℤ (𝓞 K)) := by
    funext j
    have e := congrArg (fun t : I => (t : 𝓞 K)) (A.sum_repr (z j))
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at e
    simpa only [w,v,Function.comp_apply,Matrix.vecMul,dotProduct,Matrix.map_apply,
      Basis.toMatrix_apply,mul_comm (A _).val, ← Algebra.smul_def] using e.symm
  have hdisc : Algebra.discr ℤ w = A.det z ^ 2 * (B.det v ^ 2 * discr K) := by
    rw [hw,Algebra.discr_of_matrix_vecMul,← Basis.det_apply,hv,
      Algebra.discr_of_matrix_vecMul, ← Basis.det_apply, ← hv,
      NumberField.discr_eq_discr K B]
  have ht (i j : Fin 2) : (Algebra.trace ℤ (𝓞 K) (w i * w j) : ℝ) =
      2 * (σ (w i : K) * σ (w j : K)).re := by
    rw [← Rat.cast_intCast, Algebra.coe_trace_int,
      TauCeti.NumberField.trace_eq_two_mul_re_of_finrank_eq_two hK σ,
      show ((w i * w j : 𝓞 K) : K) = (w i : K) * w j from rfl, map_mul]
  have he : (Algebra.discr ℤ w : ℝ) =
      -((2 * area (σ (w 0 : K)) (σ (w 1 : K))) ^ 2) := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Int.cast_sub, Int.cast_mul,
      ht, Complex.mul_re,area]
    ring
  refine ⟨A.det z, ?_⟩
  have hdet : (B.det v).natAbs = absNorm I := Ideal.natAbs_det_basis_change B I A
  change (2 * area (σ (w 0 : K)) (σ (w 1 : K))) ^ 2 = _
  rw [← neg_inj, ← he, hdisc, hd, ← hdet, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  push_cast
  ring

private theorem point_area_mul (σ : K →+* ℂ) (hK : finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (J : good f) {g : Ideal (𝓞 K)} (hg : g ≠ ⊥)
    {x y : 𝓞 K} (hx : x ∈ J.val * g) (hy : y ∈ J.val * g) :
    ∃ r : ℤ, area (point σ J x) (point σ J y) ^ 2 =
        D * (absNorm g : ℝ) ^ 2 * r ^ 2 := by
  have hj := (mem_good.mp J.property).1
  obtain ⟨r,hr⟩ := ideal_area_mul σ hK hd (mul_ne_zero hj hg) hx hy
  have hp := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hj)
  refine ⟨r, ?_⟩
  have e : area (point σ J x) (point σ J y) =
      scale J ^ 2 * area (σ (x : K)) (σ (y : K)) := by
    simp only [area,point_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [e, scale_sq]
  rw [map_mul, Nat.cast_mul] at hr
  field_simp
  linear_combination hr

/-- A dual vector gives a lattice vector whose oriented area pairing
recovers its original inner product. -/
private theorem rotate_dual (σ : K →+* ℂ) (hK : finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) (J : good f)
    {x : ℂ} (hx : x ∈ dual (cmLattice σ J)) :
    ∃ A : ℝ, A ^ 2 = D * (absNorm f : ℝ) ^ 2 ∧
      ∃ b ∈ J.val * f, ‖point σ J b‖ ^ 2 = A ^ 2 * ‖x‖ ^ 2 ∧
        ∀ z : ℂ, area z (point σ J b) = A * ⟪z,x⟫ := by
  obtain ⟨u,hu,v,hv,h⟩ := cmLattice_area σ hK hd hf J
  obtain ⟨m,hm⟩ := ZLattice.mem_dual.mp hx u hu
  obtain ⟨n,hn⟩ := ZLattice.mem_dual.mp hx v hv
  obtain ⟨b,hb,he⟩ := (mem_cmLattice σ J).mp ((cmLattice σ J).sub_mem
    ((cmLattice σ J).smul_mem m hv) ((cmLattice σ J).smul_mem n hu))
  refine ⟨area u v,h,b,hb,?_,fun z => ?_⟩ <;>
    simp only [he,area,Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      zsmul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, sub_zero, ← hm, ← hn, Complex.inner, Complex.conj_re, Complex.conj_im] <;>
    ring


private theorem integral_of_area_mul (σ : K →+* ℂ) (hK : finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) (J : good f)
    {A : ℝ} (hA : A ^ 2 = D * (absNorm f : ℝ) ^ 2)
    {x : ℂ} {b : 𝓞 K} (he : ∀ z : ℂ, area z (point σ J b) = A * ⟪z,x⟫)
    {P g : Ideal (𝓞 K)} (hg : f = P * g) (hb : b ∈ span {(absNorm P : 𝓞 K)} * (J.val * g))
    (y : 𝓞 K) (hy : y ∈ J.val * g) : ∃ n : ℤ, ⟪point σ J y,x⟫ = n := by
  have hD0 : D ≠ 0 := fun h => discr_ne_zero K (by simp [hd,h])
  have hg0 : g ≠ ⊥ := fun h => hf (by rw [hg,h]; exact mul_zero _)
  have hn := absNorm_eq_zero_iff.not.mpr hf
  have hA0 : A ^ 2 ≠ 0 := by rw [hA]; positivity
  obtain ⟨c,hc,rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
  obtain ⟨r,hr⟩ := point_area_mul σ hK hd J hg0 hy hc
  have hp : point σ J ((absNorm P : 𝓞 K) * c) = (absNorm P : ℂ) * point σ J c := by
    rw [← nsmul_eq_mul, map_nsmul,nsmul_eq_mul]
  have harea : A * ⟪point σ J y,x⟫ = (absNorm P : ℝ) * area (point σ J y) (point σ J c) := by
    rw [← he,hp]
    simp only [area,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im]
    ring
  have hs : ⟪point σ J y,x⟫ ^ 2 = (r : ℝ) ^ 2 := by
    apply mul_left_cancel₀ hA0
    rw [← mul_pow,harea,mul_pow,hr,hA,hg,map_mul,Nat.cast_mul]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact ⟨r,h⟩
  · exact ⟨-r, by rw [Int.cast_neg,h]⟩

/-- At a frequency divisible by p the additive character on the residue ring
factors through a proper divisor of the conductor. The ideal may depend
on the dual vector, including at a split prime. -/
theorem dual_frequency (σ : K →+* ℂ) (hK : finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) (J : good f)
    (hp : p.Prime) (hs : p ∣ absNorm f ∧ (DimensionBridge.splitType D p = .split →
      f ≤ span {(p : 𝓞 K)})) {x : ℂ} (hx : x ∈ dual (cmLattice σ J)) :
    ∃ n : ℕ, (D * absNorm f : ℝ) * ‖x‖ ^ 2 = 2 * n ∧
      (p ∣ n → ∃ g : Ideal (𝓞 K), f < g ∧
        ∀ y ∈ J.val * g, ∃ m : ℤ, ⟪point σ J y,x⟫ = m) := by
  obtain ⟨A,hA,b,hb,hb',he⟩ := rotate_dual σ hK hd hf J hx
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hb)
  refine ⟨absNorm I,?_,fun hi => ?_⟩
  · have hn := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hf)
    have hj := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr (mem_good.mp J.property).1)
    rw [point_norm_sq σ hK hd,hI,map_mul,map_mul,Nat.cast_mul,Nat.cast_mul,hA] at hb'
    field_simp at hb'
    linear_combination -hb'
  · obtain ⟨-,P,hP,⟨g,hg⟩,hPI⟩ := norm_support hK hd hp hs hi
    have hg' : f < g := by
      refine lt_of_le_of_ne (by rw [hg]; exact Ideal.mul_le_right) ?_
      intro h
      have h' : g ≠ 0 := h ▸ hf
      exact hP ((mul_right_cancel₀ h' (show P * g = 1 * g by rw [← hg, h, one_mul])).trans
        Ideal.one_eq_top)
    refine ⟨g,hg',integral_of_area_mul σ hK hd hf J hA he hg ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem,hI,congrArg (fun t => J.val * t) hg]
    exact (show J.val * (P * g) * I = P * I * (J.val * g) by ac_rfl).le.trans
      (Ideal.mul_mono hPI le_rfl)

end
end Paper60.CMBridgeWork.IdealCharacters.ThetaClasses
