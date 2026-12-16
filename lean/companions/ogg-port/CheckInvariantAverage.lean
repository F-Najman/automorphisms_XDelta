import CheckInvariantTrace

/-! # Averaging the quotient trace estimate

In an eigenbasis of the normalized operator g = F² D⁻¹ / ℓ, write z for
its eigenvalues. The bare Hecke operator is F(1 + g⁻¹) and its transpose
is ℓ(1 + g)F⁻¹. We prove positivity of the quotient contribution using
only normalization of the finite automorphism group by g and nonnegativity
of the eigenvalues (1 + z)(1 + z⁻¹) of the scaled Hecke norm.

The modulus of z need not be one. Averaging over the finite group gives
a positive definite matrix M commuting with g. The modulus matrix R
commutes with every automorphism. The two maps in the trace are adjoints
for the two different metrics M and MR.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate

noncomputable section

namespace InvariantAverage

variable {J G : Type*} [Fintype J] [DecidableEq J] [Group G] [Fintype G]
  (z : J → ℂ) (A : G →* Matrix J J ℂ) (φ : Equiv.Perm G)

private theorem scale_identity {w : ℂ} (hw : w ≠ 0) (hp : 0 ≤ (1 + w) * (1 + w⁻¹)) :
    1 + w = conj (1 + w⁻¹) * (‖w‖ : ℂ) := by
  have he : 1 + w = w * (1 + w⁻¹) := by rw [mul_add, mul_one, mul_inv_cancel₀ hw, add_comm]
  by_cases hb : 1 + w⁻¹ = 0
  · rw [he, hb, mul_zero, map_zero, zero_mul]
  have hx : (1 + w) * (1 + w⁻¹) = (‖(1 + w) * (1 + w⁻¹)‖ : ℂ) := by
    obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hp
    have hu : (1 + w) * (1 + w⁻¹) = (((1 + w) * (1 + w⁻¹)).re : ℂ) :=
      Complex.ext rfl hi.symm
    rw [hu, Complex.norm_of_nonneg hr]
  apply mul_right_cancel₀ hb
  rw [hx, norm_mul, he, norm_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    mul_right_comm (conj _), Complex.conj_mul']
  ring

local notation "D" => diagonal z
local notation "R" => diagonal (fun i => (‖z i‖ : ℂ))
local notation "M" => ∑ a : G, (A a)ᴴ * A a

variable (hn : ∀ a, diagonal z * A a = A (φ a) * diagonal z)

include hn in
private theorem modulus_eq (a : G) (i j : J) (h : A a i j ≠ 0) : ‖z i‖ = ‖z j‖ := by
  have he (n : ℕ) : D ^ n * A a = A ((φ ^ n) a) * D ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' D, mul_assoc, ih, ← mul_assoc, hn, mul_assoc, pow_succ' φ,
        Equiv.Perm.mul_apply]
  have hpow := congrArg (fun B : Matrix J J ℂ => B i j) (he (orderOf φ))
  simp only [pow_orderOf_eq_one, Equiv.Perm.one_apply, diagonal_pow, diagonal_mul, mul_diagonal,
    Pi.pow_apply] at hpow
  rw [mul_comm (A a i j)] at hpow
  have hnorm := congrArg norm (mul_right_cancel₀ h hpow)
  rw [norm_pow, norm_pow] at hnorm
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (orderOf_pos φ).ne').mp hnorm

include hn in
private theorem modulus_comm (a : G) : A a * R = R * A a := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases h : A a i j = 0
  · rw [h, zero_mul, mul_zero]
  rw [modulus_eq z A φ hn a i j h, mul_comm]

include hn in
private theorem adjoint_normalized (hz : ∀ i, z i ≠ 0) (a : G) :
    D * (A a)ᴴ = (A (φ a))ᴴ * D := by
  ext i j
  rw [diagonal_mul, mul_diagonal, conjTranspose_apply, conjTranspose_apply,
    Complex.star_def]
  have he := congrArg (fun B : Matrix J J ℂ => B j i) (hn a)
  simp only [diagonal_mul, mul_diagonal] at he
  by_cases h : A a j i = 0
  · rw [h, mul_zero] at he
    rw [h, (mul_eq_zero.mp he.symm).resolve_right (hz i), map_zero, zero_mul, mul_zero]
  have hc := congrArg (starRingEnd ℂ) he
  rw [map_mul, map_mul] at hc
  apply mul_right_cancel₀ (show conj (z i) ≠ 0 by simpa using hz i)
  calc
    _ = conj (z i) * z i * conj (A a j i) := by ring
    _ = conj (z j) * z j * conj (A a j i) := by
      rw [Complex.conj_mul', Complex.conj_mul', modulus_eq z A φ hn a j i h]
    _ = conj (z j) * conj (A a j i) * z j := by ring
    _ = _ := by rw [hc]; ring

include hn in
private theorem metric_comm (hz : ∀ i, z i ≠ 0) : D * M = M * D := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Eq.trans ?_ (Equiv.sum_comp φ (fun a => (A a)ᴴ * A a * D))
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc, adjoint_normalized z A φ hn hz, mul_assoc, hn, mul_assoc]

private theorem metric_pos : (M).PosDef := by
  apply Matrix.posDef_sum Finset.univ_nonempty
  intro a _
  exact Matrix.PosDef.conjTranspose_mul_self _
    (Matrix.mulVec_injective_of_isUnit ((Group.isUnit a).map A))

private theorem metric_invariant (a : G) : (A a)ᴴ * M = M * A a⁻¹ := by
  have h : (A a)ᴴ * M * A a = M := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight a) (fun b => (A b)ᴴ * A b))
    apply Finset.sum_congr rfl
    intro b _
    simp only [Equiv.coe_mulRight, map_mul, conjTranspose_mul, mul_assoc]
  calc
    _ = (A a)ᴴ * M * A a * A a⁻¹ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = _ := by rw [h]

include hn in
private theorem modulus_adjoint_comm (a : G) : (A a)ᴴ * R = R * (A a)ᴴ := by
  ext i j
  rw [mul_diagonal, diagonal_mul, conjTranspose_apply]
  by_cases h : A a j i = 0
  · rw [h, star_zero, zero_mul, mul_zero]
  rw [modulus_eq z A φ hn a j i h, mul_comm]

include hn in
private theorem metric_trace (K L : Matrix J J ℂ) (h : M * L = Kᴴ * (R * M)) :
    0 ≤ (L * K).trace := by
  have hp := metric_pos A
  have hL : L = (M)⁻¹ * (Kᴴ * (R * M)) := by
    rw [← h, ← mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hp.isUnit), one_mul]
  rw [hL, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_nonneg
  intro a _
  have he : (M)⁻¹ * (Kᴴ * (R * ((A a)ᴴ * A a))) * K =
      ((M)⁻¹ * (A a * K)ᴴ) * (R * (A a * K)) := by
    rw [← mul_assoc R, ← modulus_adjoint_comm z A φ hn a, conjTranspose_mul]
    simp only [mul_assoc]
  rw [he, Matrix.trace_mul_comm, mul_assoc R, ← mul_assoc (A a * K)]
  let Y := A a * K * (M)⁻¹ * (A a * K)ᴴ
  have hy : Y.PosSemidef := hp.inv.posSemidef.mul_mul_conjTranspose_same _
  change 0 ≤ (R * Y).trace
  rw [Matrix.trace]
  apply Finset.sum_nonneg
  intro i _
  rw [diag_apply, diagonal_mul]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨norm_nonneg _, rfl⟩) hy.diag_nonneg

local notation "H" => (1 + diagonal (fun i => (z i)⁻¹) : Matrix J J ℂ)
local notation "P" => (1 + diagonal z : Matrix J J ℂ)

private theorem scale_matrix (hz : ∀ i, z i ≠ 0)
    (hp : ∀ i, 0 ≤ (1 + z i) * (1 + (z i)⁻¹)) :
    (H)ᴴ * R = P := by
  ext i j
  rw [mul_diagonal, conjTranspose_apply, Matrix.add_apply, Matrix.add_apply]
  by_cases h : i = j
  · subst j
    rw [one_apply_eq, diagonal_apply_eq, diagonal_apply_eq, Complex.star_def]
    exact (scale_identity (hz i) (hp i)).symm
  · simp [h, Ne.symm h]

include hn in
/-- The nonnegative trace of the scaled quotient contribution in the mixed
Hecke identity. There is no assumption of a unitary action in this basis. -/
theorem trace_nonneg (hz : ∀ i, z i ≠ 0)
    (hp : ∀ i, 0 ≤ (1 + z i) * (1 + (z i)⁻¹)) (a : G) :
    0 ≤ Matrix.trace ((A a⁻¹ * P + P * A a⁻¹) * (H * A a + A a * H)) := by
  have hP : P * M = M * P := by
    rw [add_mul, mul_add, one_mul, mul_one, metric_comm z A φ hn hz]
  apply metric_trace z A φ hn
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, add_mul _ _ (R * M), mul_add M]
  have hH : (H)ᴴ * (R * M) = M * P := by rw [← mul_assoc, scale_matrix z hz hp, hP]
  congr 1
  · rw [mul_assoc (A a)ᴴ, hH, ← mul_assoc (A a)ᴴ, metric_invariant, mul_assoc]
  · rw [mul_assoc (H)ᴴ, ← mul_assoc (A a)ᴴ, modulus_adjoint_comm z A φ hn, mul_assoc R,
      metric_invariant, ← mul_assoc R, ← mul_assoc (H)ᴴ, hH, mul_assoc]

#print axioms trace_nonneg

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [Module.Finite k W]

local notation "tr" => LinearMap.trace k W

/-- The arithmetic trace formula passes to the quotient by cyclicity.
The section need not intertwine the operators. -/
theorem quotient_trace (π : W →ₗ[k] (J → k)) (r : (J → k) →ₗ[k] W)
    (hr : π.comp r = LinearMap.id) (E X Y : Module.End k W)
    (hE : r.comp π = 1 - E) (x y : Matrix J J k)
    (hx : ∀ w, π (X w) = x.toLin' (π w)) (hy : ∀ w, π (Y w) = y.toLin' (π w)) :
    tr (Y * X * (1 - E)) = (y * x).trace := by
  have he : π.comp ((Y * X).comp r) = (y * x).toLin' := by
    refine LinearMap.ext fun v => ?_
    change π (Y (X (r v))) = _
    rw [hy, hx, show π (r v) = v from LinearMap.congr_fun hr v, Matrix.toLin'_mul_apply]
  rw [← hE, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    he, Matrix.trace_toLin'_eq]

include hn in
/-- The mixed trace estimate with quotient coordinates. The two displayed
factorizations are the Eichler–Shimura formulas after moving Frobenius
through the automorphism. This version does not require adjoints in any
basis or an action on the ambient space over the complex numbers. -/
theorem mixedHeckeTrace_bound_of_averaging (hz : ∀ i, z i ≠ 0)
    (hp : ∀ i, 0 ≤ (1 + z i) * (1 + (z i)⁻¹)) (a : G)
    (τ : k →+* ℂ) (E T B U U' V V' : Module.End k W)
    (he : mixedHeckeTrace T B U U' V V' + 2 * tr (B * T) =
      4 * tr (B * T * E) + tr ((U' * B + B * V') * (T * U + V * T) * (1 - E)))
    (π : W →ₗ[k] (J → k)) (r : (J → k) →ₗ[k] W)
    (hr : π.comp r = LinearMap.id) (hE : r.comp π = 1 - E) (x y : Matrix J J k)
    (hx : ∀ w, π ((T * U + V * T) w) = x.toLin' (π w))
    (hy : ∀ w, π ((U' * B + B * V') w) = y.toLin' (π w))
    (ℓ : ℕ) (F F' : Matrix J J ℂ) (hF : F' * F = 1)
    (hX : x.map τ = F * (H * A a + A a * H))
    (hY : y.map τ = (ℓ : ℂ) • ((A a⁻¹ * P + P * A a⁻¹) * F')) :
    2 * (2 * (τ (tr (B * T * E))).re - (τ (tr (B * T))).re) ≤
      (τ (mixedHeckeTrace T B U U' V V')).re := by
  rw [quotient_trace π r hr E _ _ hE x y hx hy] at he
  have hs : 0 ≤ τ (y * x).trace := by
    rw [AddMonoidHom.map_trace, Matrix.map_mul, hX, hY, smul_mul_assoc, ← mul_assoc,
      mul_assoc _ F', hF, mul_one, Matrix.trace_smul, smul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (trace_nonneg z A φ hn hz hp a)
  have he' := congrArg (fun w => (τ w).re) he
  simp only [map_add, map_mul, map_ofNat, Complex.add_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at he'
  linarith [(Complex.nonneg_iff.mp hs).1]

#print axioms quotient_trace
#print axioms mixedHeckeTrace_bound_of_averaging

end InvariantAverage
end
end Paper60.OggPort
