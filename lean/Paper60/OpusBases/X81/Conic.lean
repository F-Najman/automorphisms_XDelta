import Mathlib

/-! # Invertible maps of the conic `x₀ x₂ = x₁²`

Let `N` be an invertible `3 × 3` complex matrix and `aᵢ = Nᵢ₀ + Nᵢ₁ X + Nᵢ₂ X²` the quadratics
given by its rows. If `a₀ a₂ = a₁²`, then `N` maps the conic `(1 : s : s²)` to itself and comes from
a Möbius transformation: `(a₀, a₁, a₂) = κ (p², p q, q²)` for linear `p, q` with
`p₀ q₁ − p₁ q₀ ≠ 0` (`conic_factor`).

Proof: with `d = gcd(a₀, a₁)`, `a₀ = d p` and `a₁ = d q` with `p, q` coprime. From `p a₂ = d q²`
we get `p ∣ d`, so `d = p e`, `a₀ = p² e`, `a₁ = p q e`, `a₂ = q² e`. A root of `e` would be a common
root of the three rows, contradicting `det N ≠ 0`, so `e` is a constant `κ`. The degree bound gives
`deg p, deg q ≤ 1`, and `det N = κ³ (p₀ q₁ − p₁ q₀)³`. -/

namespace Paper60.OpusBases.X81

open Polynomial

noncomputable section

/-- `v₀ + v₁ X + v₂ X²`. -/
def quadPoly (v : Fin 3 → ℂ) : ℂ[X] := C (v 0) + C (v 1) * X + C (v 2) * X ^ 2

theorem quadPoly_eval (v : Fin 3 → ℂ) (s : ℂ) :
    (quadPoly v).eval s = v 0 + v 1 * s + v 2 * s ^ 2 := by
  simp [quadPoly]

theorem quadPoly_coeff_zero (v : Fin 3 → ℂ) : (quadPoly v).coeff 0 = v 0 := by
  simp [quadPoly]

theorem quadPoly_coeff_one (v : Fin 3 → ℂ) : (quadPoly v).coeff 1 = v 1 := by
  simp [quadPoly, coeff_X_pow]

theorem quadPoly_coeff_two (v : Fin 3 → ℂ) : (quadPoly v).coeff 2 = v 2 := by
  simp [quadPoly, coeff_X_pow]

theorem quadPoly_natDegree_le (v : Fin 3 → ℂ) : (quadPoly v).natDegree ≤ 2 := by
  unfold quadPoly
  compute_degree

theorem quadPoly_eq_zero {v : Fin 3 → ℂ} (h : quadPoly v = 0) : v = 0 := by
  have h0 := quadPoly_coeff_zero v
  have h1 := quadPoly_coeff_one v
  have h2 := quadPoly_coeff_two v
  rw [h, coeff_zero] at h0 h1 h2
  ext i
  fin_cases i <;> simp [← h0, ← h1, ← h2]

/-- A common root of the three rows forces `det N = 0`. -/
theorem det_eq_zero_of_common_root (N : Matrix (Fin 3) (Fin 3) ℂ) (r : ℂ)
    (h : ∀ i, (quadPoly (N i)).eval r = 0) : N.det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨![1, r, r ^ 2], fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
  ext i
  have hi := h i
  rw [quadPoly_eval] at hi
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  linear_combination hi

theorem coeff_prodLin (κ a b c d : ℂ) :
    (C κ * ((C a + C b * X) * (C c + C d * X))).coeff 0 = κ * (a * c) ∧
    (C κ * ((C a + C b * X) * (C c + C d * X))).coeff 1 = κ * (a * d + b * c) ∧
    (C κ * ((C a + C b * X) * (C c + C d * X))).coeff 2 = κ * (b * d) := by
  have e : C κ * ((C a + C b * X) * (C c + C d * X)) =
      C (κ * (a * c)) + C (κ * (a * d + b * c)) * X + C (κ * (b * d)) * X ^ 2 := by
    simp only [C_mul, C_add]
    ring
  rw [e]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

theorem lin_coeff (p : ℂ[X]) (hp : p.natDegree ≤ 1) : p = C (p.coeff 0) + C (p.coeff 1) * X := by
  rw [eq_X_add_C_of_natDegree_le_one hp]
  simp [add_comm]

/-- **The conic lemma.** -/
theorem conic_factor (N : Matrix (Fin 3) (Fin 3) ℂ) (hN : N.det ≠ 0)
    (h : quadPoly (N 0) * quadPoly (N 2) = quadPoly (N 1) ^ 2) :
    ∃ κ p₀ p₁ q₀ q₁ : ℂ, κ ≠ 0 ∧ p₀ * q₁ - p₁ * q₀ ≠ 0 ∧
      quadPoly (N 0) = C κ * (C p₀ + C p₁ * X) ^ 2 ∧
      quadPoly (N 1) = C κ * ((C p₀ + C p₁ * X) * (C q₀ + C q₁ * X)) ∧
      quadPoly (N 2) = C κ * (C q₀ + C q₁ * X) ^ 2 := by
  set a₀ := quadPoly (N 0) with ha₀
  set a₁ := quadPoly (N 1) with ha₁
  set a₂ := quadPoly (N 2) with ha₂
  have hrow (i : Fin 3) (hi : quadPoly (N i) = 0) : False :=
    hN (Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
      rw [quadPoly_eq_zero hi]; rfl)
  have h0 : a₀ ≠ 0 := fun e ↦ hrow 0 e
  have h1 : a₁ ≠ 0 := by
    intro e
    have : a₀ * a₂ = 0 := by rw [h, e]; ring
    exact hrow 2 ((mul_eq_zero.mp this).resolve_left h0)
  have h2 : a₂ ≠ 0 := fun e ↦ hrow 2 e
  set d := GCDMonoid.gcd a₀ a₁ with hd
  have hd0 : d ≠ 0 := gcd_ne_zero_of_right h1
  set p := a₀ / d with hp
  set q := a₁ / d with hq
  have hcop : IsCoprime p q := isCoprime_div_gcd_div_gcd h1
  have hpd : a₀ = d * p := (EuclideanDomain.mul_div_cancel' hd0 (gcd_dvd_left _ _)).symm
  have hqd : a₁ = d * q := (EuclideanDomain.mul_div_cancel' hd0 (gcd_dvd_right _ _)).symm
  have hp0 : p ≠ 0 := by intro e; rw [e, mul_zero] at hpd; exact h0 hpd
  have key : p * a₂ = d * q ^ 2 := by
    have e : d * (p * a₂) = d * (d * q ^ 2) := by
      calc d * (p * a₂) = a₀ * a₂ := by rw [hpd]; ring
        _ = a₁ ^ 2 := h
        _ = d * (d * q ^ 2) := by rw [hqd]; ring
    exact mul_left_cancel₀ hd0 e
  have hpdvd : p ∣ d := (hcop.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨a₂, key.symm⟩
  obtain ⟨e, he⟩ := hpdvd
  have ha0 : a₀ = p ^ 2 * e := by rw [hpd, he]; ring
  have ha1 : a₁ = p * q * e := by rw [hqd, he]; ring
  have ha2 : a₂ = q ^ 2 * e := by
    have : p * a₂ = p * (q ^ 2 * e) := by rw [key, he]; ring
    exact mul_left_cancel₀ hp0 this
  -- `e` is a nonzero constant
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at ha0; exact h0 ha0
  have hedeg : e.natDegree = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root e (by
      rw [degree_eq_natDegree he0]; exact_mod_cast hne)
    apply hN
    apply det_eq_zero_of_common_root N r
    intro i
    fin_cases i
    · change a₀.eval r = 0; rw [ha0, eval_mul, hr.eq_zero, mul_zero]
    · change a₁.eval r = 0; rw [ha1, eval_mul, hr.eq_zero, mul_zero]
    · change a₂.eval r = 0; rw [ha2, eval_mul, hr.eq_zero, mul_zero]
  obtain ⟨κ, rfl⟩ : ∃ κ, e = C κ := ⟨e.coeff 0, eq_C_of_natDegree_eq_zero hedeg⟩
  have hκ : κ ≠ 0 := fun k ↦ he0 (by rw [k, C_0])
  -- degree bounds
  have hpdeg : p.natDegree ≤ 1 := by
    have h' := quadPoly_natDegree_le (N 0)
    rw [← ha₀, ha0, natDegree_mul (pow_ne_zero 2 hp0) (C_ne_zero.mpr hκ), natDegree_C,
      natDegree_pow] at h'
    omega
  have hq0 : q ≠ 0 := by intro e; rw [e, mul_zero] at hqd; exact h1 hqd
  have hqdeg : q.natDegree ≤ 1 := by
    have h' := quadPoly_natDegree_le (N 2)
    rw [← ha₂, ha2, natDegree_mul (pow_ne_zero 2 hq0) (C_ne_zero.mpr hκ), natDegree_C,
      natDegree_pow] at h'
    omega
  have hpl := lin_coeff p hpdeg
  have hql := lin_coeff q hqdeg
  set p₀ := p.coeff 0
  set p₁ := p.coeff 1
  set q₀ := q.coeff 0
  set q₁ := q.coeff 1
  have fa0 : quadPoly (N 0) = C κ * ((C p₀ + C p₁ * X) * (C p₀ + C p₁ * X)) := by
    rw [← ha₀, ha0, hpl]; ring
  have fa1 : quadPoly (N 1) = C κ * ((C p₀ + C p₁ * X) * (C q₀ + C q₁ * X)) := by
    rw [← ha₁, ha1, hpl, hql]; ring
  have fa2 : quadPoly (N 2) = C κ * ((C q₀ + C q₁ * X) * (C q₀ + C q₁ * X)) := by
    rw [← ha₂, ha2, hql]; ring
  refine ⟨κ, p₀, p₁, q₀, q₁, hκ, ?_, by rw [ha₀, fa0]; ring, by rw [ha₁]; exact fa1,
    by rw [ha₂, fa2]; ring⟩
  intro hdet
  apply hN
  have r0 := coeff_prodLin κ p₀ p₁ p₀ p₁
  have r1 := coeff_prodLin κ p₀ p₁ q₀ q₁
  have r2 := coeff_prodLin κ q₀ q₁ q₀ q₁
  rw [← fa0, quadPoly_coeff_zero, quadPoly_coeff_one, quadPoly_coeff_two] at r0
  rw [← fa1, quadPoly_coeff_zero, quadPoly_coeff_one, quadPoly_coeff_two] at r1
  rw [← fa2, quadPoly_coeff_zero, quadPoly_coeff_one, quadPoly_coeff_two] at r2
  rw [Matrix.det_fin_three, r0.1, r0.2.1, r0.2.2, r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2]
  linear_combination (κ ^ 3 * (p₀ * q₁ - p₁ * q₀) ^ 2) * hdet

end

end Paper60.OpusBases.X81

#print axioms Paper60.OpusBases.X81.conic_factor
