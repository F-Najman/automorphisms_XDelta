import Check69Mobius

/-! # Branch preservation for the two square roots

If P(t)Q(t) is a square in ℂ(t) and P is squarefree, P divides Q.
The degrees 4,6,10 then distinguish all three square classes. -/
namespace Paper60.OpusBases.X69
open Model Polynomial Paper60.X13ModelWork.SexticExtension
open scoped IntermediateField

noncomputable section
set_option maxHeartbeats 1500000

private theorem divides_of_square {P Q : ℂ[X]} (hp : P.Separable)
    {w : L} (hw : w ∈ K) (he : w^2 = aeval t (P*Q)) : P ∣ Q := by
  obtain ⟨r, hr⟩ := (mem_range_ratFuncEmb_iff transcendental_t w).mpr hw
  have eq : r^2 = algebraMap ℂ[X] (RatFunc ℂ) (P*Q) := by
    apply ratFuncEmb_injective transcendental_t
    rw [map_pow, hr, ratFuncEmb_algebraMap, he]
  have h : P * (Q * r.denom^2) = r.num^2 := by
    apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    have hd : algebraMap ℂ[X] (RatFunc ℂ) r.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr r.denom_ne_zero
    have e := (eq_div_iff hd).mp r.num_div_denom.symm
    rw [← mul_assoc, map_mul, map_pow, ← eq, ← mul_pow, e, map_pow]
  have hn : P ∣ r.num := (hp.squarefree.dvd_pow_iff_dvd two_ne_zero).mp ⟨_, h.symm⟩
  have hc : IsCoprime P r.denom := r.isCoprime_num_denom.of_isCoprime_of_dvd_left hn
  exact hc.pow_right.dvd_of_dvd_mul_right
    (hp.squarefree.dvd_of_isSquare_mul ⟨r.num, by rw [h, sq]⟩)

private theorem divides {P Q : ℂ[X]} (hp : P.Separable) {x y : L}
    (hx : x^2 = aeval t P) (hy : y^2 = aeval t Q) (hm : y*x ∈ K) : P ∣ Q := by
  apply divides_of_square hp hm
  rw [mul_pow, map_mul, hx, hy, mul_comm]

private theorem out_ne {x : L} (ho : x ∉ K) : x ≠ 0 := by
  rintro rfl
  exact ho K.zero_mem

private theorem p_ne {P : ℂ[X]} {x : L} (hx : x^2 = aeval t P) (ho : x ∉ K) : P ≠ 0 := by
  rintro rfl
  rw [map_zero] at hx
  exact pow_ne_zero 2 (out_ne ho) hx

private theorem small_class {P : ℂ[X]} (hd : P.natDegree ≤ 4) {x : L}
    (hx : x^2 = aeval t P) (ho : x ∉ K) (hm : x^2 ∈ K) : x*v ∈ K := by
  rcases classes hm ho with h|h|h
  · exact h
  · have := natDegree_le_of_dvd (divides sep_B z_sq hx h) (p_ne hx ho)
    rw [deg_B] at this
    omega
  · have hvz : (v*z)^2 = aeval t (A*B) := by rw [mul_pow, v_sq, z_sq, map_mul]
    have := natDegree_le_of_dvd (divides sep_AB hvz hx h) (p_ne hx ho)
    rw [natDegree_mul sep_A.ne_zero sep_B.ne_zero, deg_A, deg_B] at this
    omega

private theorem large_class {P : ℂ[X]} (hd : P.natDegree ≤ 6) {y : L}
    (hy : y^2 = aeval t P) (ho : y ∉ K) (hm : y^2 ∈ K)
    {x : L} (hx : x*v ∈ K) (hxy : x*y ∉ K) : y*z ∈ K := by
  rcases classes hm ho with h|h|h
  · apply (hxy _).elim
    have hh := K.div_mem (K.mul_mem hx h) v_sq_mem
    rwa [show x*v*(y*v)/v^2 = x*y by field_simp [out_ne v_out]] at hh
  · exact h
  · have hvz : (v*z)^2 = aeval t (A*B) := by rw [mul_pow, v_sq, z_sq, map_mul]
    have := natDegree_le_of_dvd (divides sep_AB hvz hy h) (p_ne hy ho)
    rw [natDegree_mul sep_A.ne_zero sep_B.ne_zero, deg_A, deg_B] at this
    omega

private theorem proportional {P Q : ℂ[X]} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hd : Q.natDegree ≤ P.natDegree) (h : P ∣ Q) : ∃ c : ℂ, Q = C c * P := by
  obtain ⟨r, rfl⟩ := h
  have hr := right_ne_zero_of_mul hq
  rw [natDegree_mul hp hr] at hd
  refine ⟨r.coeff 0, ?_⟩
  rw [← eq_C_of_natDegree_le_zero (show r.natDegree ≤ 0 by omega), mul_comm]

theorem branch_forms {P Q : ℂ[X]} (hp : P.natDegree ≤ 4) (hq : Q.natDegree ≤ 6)
    {x y : L} (hx : x^2 = aeval t P) (hy : y^2 = aeval t Q)
    (ho : x ∉ K) (ho' : y ∉ K) (hxy : x*y ∉ K) :
    (∃ i : ℂ, P = C i * A) ∧ (∃ j : ℂ, Q = C j * B) := by
  have hm (r : ℂ[X]) : aeval t r ∈ K := by
    exact (mem_range_ratFuncEmb_iff transcendental_t _).mp
      ⟨_, ratFuncEmb_algebraMap transcendental_t r⟩
  have hv := small_class hp hx ho (hx.symm ▸ hm P)
  have hz := large_class hq hy ho' (hy.symm ▸ hm Q) hv hxy
  exact ⟨proportional sep_A.ne_zero (p_ne hx ho) (by rwa [deg_A]) (divides sep_A v_sq hx hv),
    proportional sep_B.ne_zero (p_ne hy ho') (by rwa [deg_B]) (divides sep_B z_sq hy hz)⟩

end
end Paper60.OpusBases.X69
#print axioms Paper60.OpusBases.X69.branch_forms
