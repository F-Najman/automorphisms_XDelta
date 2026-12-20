import Check69Branch

/-! # The normalizer of the sign changes on X₀(69)

Clear the denominators of the two square roots. The distinct degrees of
their branch divisors distinguish both forms, including the point at infinity. -/

namespace Paper60.OpusBases.X69
open Model Pencil Polynomial
open scoped IntermediateField

noncomputable section
set_option maxHeartbeats 2600000

private def p4 (x y : ℂ[X]) : ℂ[X] :=
  x^4 - 2*x^3*y - 5*x^2*y^2 + 6*x*y^3 - 3*y^4

private def p6 (x y : ℂ[X]) : ℂ[X] :=
  x^6 + 4*x^5*y + 6*x^4*y^2 + 2*x^3*y^3 - 3*x^2*y^4 + 2*x*y^5 + 5*y^6

private theorem scale4 {a b c d u : ℂ}
    (h : p4 (C a * X + C b) (C c * X + C d) = C u * A) (x y : ℂ) :
    quartic (a*x + b*y) (c*x + d*y) = u * quartic x y := by
  let f (z : ℂ) := quartic (a*x + b*z) (c*x + d*z)
  let k (z : ℂ) := u * quartic x z
  have he : f = k := by
    refine Continuous.ext_on (f := f) (g := k) (dense_compl_singleton (0 : ℂ))
      (by unfold f quartic; fun_prop) (by unfold k quartic; fun_prop) ?_
    intro z hz
    change z ≠ 0 at hz
    have e := congrArg (eval (x/z)) h
    simp [p4, A] at e
    unfold f k quartic
    field_simp at e
    linear_combination e
  exact congrFun he y

private theorem scale6 {a b c d u : ℂ}
    (h : p6 (C a * X + C b) (C c * X + C d) = C u * B) (x y : ℂ) :
    sextic (a*x + b*y) (c*x + d*y) = u * sextic x y := by
  let f (z : ℂ) := sextic (a*x + b*z) (c*x + d*z)
  let k (z : ℂ) := u * sextic x z
  have he : f = k := by
    refine Continuous.ext_on (f := f) (g := k) (dense_compl_singleton (0 : ℂ))
      (by unfold f sextic; fun_prop) (by unfold k sextic; fun_prop) ?_
    intro z hz
    change z ≠ 0 at hz
    have e := congrArg (eval (x/z)) h
    simp [p6, B] at e
    unfold f k sextic
    field_simp at e
    linear_combination e
  exact congrFun he y

local notation "ι" => algebraMap ℂ L

private theorem scaled_out {g : Aut69} (hg : g ∈ Subgroup.normalizer (deck : Set Aut69))
    {w m : L} (ho : w ∉ K) (hm : m ∈ K) (hn : m ≠ 0) : m * g w ∉ K := by
  intro h
  have hdiv := K.div_mem h hm
  rw [mul_div_cancel_left₀ _ hn] at hdiv
  exact ho ((norm_iff hg w).mp hdiv)

theorem preserves : PreservesPencil := by
  intro g hg
  obtain ⟨a,b,c,d,hd,hm⟩ := mobius hg
  have hn := denom_ne hd
  let m := ι c * t + ι d
  have h0 : m ≠ 0 := hn
  have hK : m ∈ K := K.add_mem (K.mul_mem (K.algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self _ _))
    (K.algebraMap_mem _)
  let P := p4 (C a * X + C b) (C c * X + C d)
  let Q := p6 (C a * X + C b) (C c * X + C d)
  have hp : P.natDegree ≤ 4 := by unfold P p4; compute_degree!
  have hq : Q.natDegree ≤ 6 := by unfold Q p6; compute_degree!
  have h4 : (m^2 * g v)^2 = aeval t P := by
    rw [mul_pow, ← map_pow, model.2.2.2.1]
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, hm, P, p4, aeval_C, aeval_X]
    unfold m
    field_simp
  have h6 : (m^3 * g z)^2 = aeval t Q := by
    rw [mul_pow, ← map_pow, model.2.2.2.2]
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, hm, Q, p6, aeval_C, aeval_X]
    unfold m
    field_simp
  have hprod : m^2 * g v * (m^3 * g z) ∉ K := by
    rw [mul_mul_mul_comm, ← map_mul]
    exact scaled_out hg vz_out (K.mul_mem (pow_mem hK _) (pow_mem hK _))
      (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩⟩ := branch_forms hp hq h4 h6
    (scaled_out hg v_out (pow_mem hK _) (pow_ne_zero _ h0))
    (scaled_out hg z_out (pow_mem hK _) (pow_ne_zero _ h0)) hprod
  exact ⟨a,b,c,d,u,w,hd,by rw [hm, mul_div_cancel₀ _ hn], scale4 hu, scale6 hw⟩

theorem full69_of_two_power (h : IsPGroup 2 Aut69) : X0Batch.Full 69 7 4 := by
  apply X0Batch.full_of_card_eq X0Batch.Cover69.base_genus (by decide)
    OpusFour.TgapBases.modular69
  exact (X0Batch.card_aut_eq_card_fieldAut (N := 69)).trans
    (order_of_two_power deck_card preserves h)

theorem full69_of_counts
    (h17 : ¬17 ∣ Nat.card Aut69 → Nat.card Aut69 ∣ 12*16)
    (h41 : Nat.card Aut69 ∣ 40*40) : X0Batch.Full 69 7 4 :=
  full69_of_reductions deck_card preserves h17 h41

end
end Paper60.OpusBases.X69
#print axioms Paper60.OpusBases.X69.preserves
#print axioms Paper60.OpusBases.X69.full69_of_two_power
#print axioms Paper60.OpusBases.X69.full69_of_counts
