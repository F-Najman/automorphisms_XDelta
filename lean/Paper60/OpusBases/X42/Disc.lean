import Paper60.OpusBases.X42.Net

/-! # The discriminant of the net of X₀(42)

`det (a H₁ + b H₂ + c H₃) = 3 c (9a² − 9ac − b²)(−(7a + c)(a + c) − b²)`: a line and two smooth
conics. A projectivity of the parameter plane preserving this quintic up to scale preserves the
line `c = 0`, because neither conic contains a line (`no_graph`, `no_vertical`). On the
remaining quartic, the binary quartic on the line forces a diagonal or an antidiagonal matrix
(`pq(ps − qu)³` lies in the ideal of its coefficients), and the terms involving `c` exclude the
antidiagonal case and force `diag(1, ±1, 1)` up to scale. The certificates were found with Sage
(`certificates/opusbases/x42/README.md`); Lean checks every identity by `linear_combination`.
-/

namespace Paper60.OpusBases.X42
open Matrix
set_option autoImplicit false

/-- The discriminant quintic divided by three. -/
def form (a b c : ℂ) : ℂ :=
  c * ((9*a^2 - 9*a*c - b^2) * (-(7*a + c)*(a + c) - b^2))

set_option maxHeartbeats 1500000 in
theorem det_net (t : V3) : (net t).det = 3 * form (t 0) (t 1) (t 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero,
    Matrix.submatrix_apply, net, H₁, H₂, H₃]
  norm_num [Fin.succAbove, Fin.predAbove, form]
  ring

/-- Neither conic contains a line of the form `c = p a + q b` with `(p, q) ≠ 0`. -/
theorem no_graph (p q : ℂ) (h : ∀ x y : ℂ, form x y (p*x + q*y) = 0) : p = 0 ∧ q = 0 := by
  have e0 := h 1 0
  have e1 := h 0 1
  have e2 := h 1 1
  have e3 := h 1 (-1)
  have e4 := h 1 2
  have e5 := h 2 1
  unfold form at e0 e1 e2 e3 e4 e5
  have c0 : q^3 + q = 0 := by linear_combination e1
  have c1 : 9*q^4 + 3*p*q^2 + 17*q^2 + p = 0 := by
    linear_combination (-1) * e0 + (-5/2) * e1 + (-1) * e2 + (1/9) * e3 + (1/9) * e4 + (1/18) * e5
  have c2 : 36*p*q^3 + 3*p^2*q + 63*q^3 + 34*p*q - 2*q = 0 := by
    linear_combination (5/2) * e0 + (3/2) * e2 + (-7/18) * e3 + (-1/18) * e4 + (-1/9) * e5
  have c4 : 36*p^3*q + 189*p^2*q - 18*p*q - 63*q = 0 := by
    linear_combination (-5/2) * e0 + (-1) * e1 + (-1) * e2 + (-1/9) * e3 + (1/18) * e4 +
      (1/9) * e5
  constructor
  · linear_combination (24/13*p^2*q - 803/26*q^3 + 301/78*p*q - 4057/234*q) * c0 +
      (803/234*q^2 + 1) * c1 + (-2/39*p*q - 71/234*q) * c2 + (1/234*q) * c4
  · linear_combination (6/13*p^2 - 113/26*q^2 + 163/78*p + 857/936) * c0 + (113/234*q) * c1 +
      (-1/78*p - 71/936) * c2 + (1/936) * c4

/-- Neither conic contains a line through `(0, 0, 1)` other than `c = 0`. -/
theorem no_vertical (α β : ℂ) (h : ∀ u : ℂ, form β (-α) u = 0) : α = 0 ∧ β = 0 := by
  have f0 := h 1
  have f1 := h (-1)
  have f2 := h 2
  have f3 := h (-2)
  unfold form at f0 f1 f2 f3
  have hb : β = 0 := by
    linear_combination ((-1/6) * f0 + (-1/6) * f1 + (1/24) * f2 + (1/24) * f3) / 9
  have ha : α ^ 2 = 0 := by
    linear_combination (-1/6) * f0 + (1/6) * f1 + (1/12) * f2 + (-1/12) * f3 - 63 * (β + 0) * hb
  exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ha, hb⟩

private theorem form_zero_right (a b : ℂ) : form a b 0 = 0 := by
  simp [form]

/-- A projectivity preserving the discriminant fixes the line `c = 0`. -/
theorem bottom_row {B : M3} (hb : B.det ≠ 0) {k : ℂ} (hk : k ≠ 0)
    (he : ∀ t : V3, form ((B *ᵥ t) 0) ((B *ᵥ t) 1) ((B *ᵥ t) 2) = k * form (t 0) (t 1) (t 2)) :
    B 2 0 = 0 ∧ B 2 1 = 0 ∧ B 2 2 ≠ 0 := by
  have hz (t : V3) (ht : (B *ᵥ t) 2 = 0) : form (t 0) (t 1) (t 2) = 0 := by
    have e := he t
    rw [ht, form_zero_right] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hk
  have hγ : B 2 2 ≠ 0 := by
    intro hγ
    obtain ⟨h0, h1⟩ := no_vertical (B 2 0) (B 2 1) fun u => by
      simpa using hz ![B 2 1, -B 2 0, u] (by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hγ]
        ring)
    apply hb
    rw [Matrix.det_fin_three, h0, h1, hγ]
    ring
  obtain ⟨h0, h1⟩ := no_graph (-B 2 0 / B 2 2) (-B 2 1 / B 2 2) fun x y => by
    simpa using hz ![x, y, -B 2 0 / B 2 2 * x + -B 2 1 / B 2 2 * y] (by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp
      ring)
  refine ⟨?_, ?_, hγ⟩
  · simpa [hγ] using h0
  · simpa [hγ] using h1

/-- The projectivities of the plane fixing `c = 0` and preserving the quintic. -/
theorem block {p q r u s v w k : ℂ} (hw : w ≠ 0) (hd : p*s - q*u ≠ 0)
    (h : ∀ a b : ℂ, form (p*a + q*b + r) (u*a + s*b + v) w = k * form a b 1) :
    q = 0 ∧ u = 0 ∧ r = 0 ∧ v = 0 ∧ p = w ∧ (s = w ∨ s = -w) := by
  have e0 := h 0 0
  have e1 := h 0 1
  have e2 := h 0 2
  have e3 := h 0 3
  have e4 := h 0 4
  have e5 := h 1 0
  have e6 := h 1 1
  have e7 := h 1 2
  have e8 := h 1 3
  have e9 := h 2 0
  have e10 := h 2 1
  have e11 := h 2 2
  have e12 := h 3 0
  have e13 := h 3 1
  have e14 := h 4 0
  unfold form at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  -- the coefficients of `a⁴, a³b, a²b², ab³, b⁴, a³c, b³c, a²c², ab²c, c⁴`
  have E40 : -63*p^4*w - 2*p^2*u^2*w + u^4*w + 63*k = 0 := by
    linear_combination (1/24) * e0 + (-1/6) * e5 + (1/4) * e9 + (-1/6) * e12 + (1/24) * e14
  have E31 : -252*p^3*q*w - 4*p*q*u^2*w - 4*p^2*u*s*w + 4*u^3*s*w = 0 := by
    linear_combination (1/6) * e0 + (-1/6) * e1 + (-1/2) * e5 + (1/2) * e6 + (1/2) * e9 +
      (-1/2) * e10 + (-1/6) * e12 + (1/6) * e13
  have E22 : -378*p^2*q^2*w - 2*q^2*u^2*w - 8*p*q*u*s*w - 2*p^2*s^2*w + 6*u^2*s^2*w + 2*k = 0 := by
    linear_combination (1/4) * e0 + (-1/2) * e1 + (1/4) * e2 + (-1/2) * e5 + (1) * e6 +
      (-1/2) * e7 + (1/4) * e9 + (-1/2) * e10 + (1/4) * e11
  have E13 : -252*p*q^3*w - 4*q^2*u*s*w - 4*p*q*s^2*w + 4*u*s^3*w = 0 := by
    linear_combination (1/6) * e0 + (-1/2) * e1 + (1/2) * e2 + (-1/6) * e3 + (-1/6) * e5 +
      (1/2) * e6 + (-1/2) * e7 + (1/6) * e8
  have E04 : -63*q^4*w - 2*q^2*s^2*w + s^4*w - k = 0 := by
    linear_combination (1/24) * e0 + (-1/6) * e1 + (1/4) * e2 + (-1/6) * e3 + (1/24) * e4
  have E30 : -252*p^3*r*w - 4*p*r*u^2*w - 4*p^2*u*v*w + 4*u^3*v*w - 9*p^3*w^2 +
      17*p*u^2*w^2 + 9*k = 0 := by
    linear_combination (-5/12) * e0 + (3/2) * e5 + (-2) * e9 + (7/6) * e12 + (-1/4) * e14
  have E03 : -252*q^3*r*w - 4*q*r*s^2*w - 4*q^2*s*v*w + 4*s^3*v*w - 9*q^3*w^2 +
      17*q*s^2*w^2 = 0 := by
    linear_combination (-5/12) * e0 + (3/2) * e1 + (-2) * e2 + (7/6) * e3 + (-1/4) * e4
  have E20 : -378*p^2*r^2*w - 2*r^2*u^2*w - 8*p*r*u*v*w - 2*p^2*v^2*w + 6*u^2*v^2*w -
      27*p^2*r*w^2 + 17*r*u^2*w^2 + 34*p*u*v*w^2 + 63*p^2*w^3 + u^2*w^3 - 63*k = 0 := by
    linear_combination (35/24) * e0 + (-13/3) * e5 + (19/4) * e9 + (-7/3) * e12 + (11/24) * e14
  have E12 : -756*p*q^2*r*w - 8*q*r*u*s*w - 4*p*r*s^2*w - 4*q^2*u*v*w - 8*p*q*s*v*w +
      12*u*s^2*v*w - 27*p*q^2*w^2 + 34*q*u*s*w^2 + 17*p*s^2*w^2 - 17*k = 0 := by
    linear_combination (-5/4) * e0 + (3) * e1 + (-9/4) * e2 + (1/2) * e3 + (3/2) * e5 +
      (-7/2) * e6 + (5/2) * e7 + (-1/2) * e8 + (-1/4) * e9 + (1/2) * e10 + (-1/4) * e11
  have E00 : -63*r^4*w - 2*r^2*v^2*w + v^4*w - 9*r^3*w^2 + 17*r*v^2*w^2 + 63*r^2*w^3 +
      v^2*w^3 + 9*r*w^4 = 0 := by
    linear_combination e0
  clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 h
  -- the binary quartic on the line `c = 0`
  have hk : k = w * (s^4 - 2*q^2*s^2 - 63*q^4) := by linear_combination -E04
  have B40 : -63*p^4 - 2*p^2*u^2 + u^4 + 63*(s^4 - 2*q^2*s^2 - 63*q^4) = 0 := by
    apply mul_left_cancel₀ hw
    linear_combination E40 - 63 * hk
  have B31 : 63*p^3*q + p*q*u^2 + p^2*u*s - u^3*s = 0 := by
    apply mul_left_cancel₀ hw
    linear_combination -E31 / 4
  have B22 : -189*p^2*q^2 - q^2*u^2 - 4*p*q*u*s - p^2*s^2 + 3*u^2*s^2 +
      (s^4 - 2*q^2*s^2 - 63*q^4) = 0 := by
    apply mul_left_cancel₀ hw
    linear_combination E22 / 2 - hk
  have B13 : 63*p*q^3 + q^2*u*s + p*q*s^2 - u*s^3 = 0 := by
    apply mul_left_cancel₀ hw
    linear_combination -E13 / 4
  have hpq : p * q * (p*s - q*u)^3 = 0 := by
    linear_combination
      (-189/854272*p*q^2*u + 95/854272*q^3*s + 1/3008*q*u^2*s + 1/854272*p*u*s^2 +
        1/854272*q*s^3) * B40 +
      (-189/427136*p^2*q*u + 1/188*q^3*u + 1/3008*q*u^3 - 143/9088*p*q^2*s +
        143/427136*p*u^2*s - 20305/427136*q*u*s^2 + 1/64*p*s^3) * B31 +
      (-63/854272*p^3*u - 5985/854272*p*q^2*u + 95/854272*p*u^3 - 63/854272*p^2*q*s -
        5985/854272*q^3*s - 18081/854272*q*u^2*s - 63/854272*p*u*s^2 - 63/854272*q*s^3) * B22 +
      (-11281/427136*p^2*q*u - 63/3008*q^3*u - 3/188*q*u^3 + 1/64*p^3*s -
        9009/427136*p*q^2*s - 143/9088*p*u^2*s - 189/427136*q*u*s^2) * B13
  have hpq' : p * q = 0 :=
    (mul_eq_zero.mp hpq).resolve_right (pow_ne_zero 3 hd)
  rcases mul_eq_zero.mp hpq' with hp | hq
  · -- the antidiagonal case is impossible
    exfalso
    subst hp
    have hq : q ≠ 0 := by intro hq; apply hd; rw [hq]; ring
    have hu : u ≠ 0 := by intro hu; apply hd; rw [hu]; ring
    have hs : s = 0 := by
      have e : u^3 * s = 0 := by linear_combination -B31
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 3 hu)
    subst hs
    have hu2 : u^2 = -63 * q^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hq)
      linear_combination -B22
    have h30 : 4*u^3*v = 567*q^4 := by
      apply mul_left_cancel₀ hw
      linear_combination E30 - 9 * hk
    have h12 : 4*u*v = 1071*q^2 := by
      apply mul_left_cancel₀ (mul_ne_zero hw (pow_ne_zero 2 hq))
      linear_combination -E12 - 17 * hk
    have h0 : (68040 : ℂ) * q^4 = 0 := by
      linear_combination u^2 * h12 - h30 + 1071 * q^2 * hu2
    exact hq (pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
      ((mul_eq_zero.mp h0).resolve_left (by norm_num)))
  · subst hq
    have hp : p ≠ 0 := by intro hp; apply hd; rw [hp]; ring
    have hs : s ≠ 0 := by intro hs; apply hd; rw [hs]; ring
    have hu : u = 0 := by
      have e : u * s^3 = 0 := by linear_combination -B13
      exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero 3 hs)
    subst hu
    have hs2 : s^2 = p^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hs)
      linear_combination B22
    have hk' : k = w * p^4 := by linear_combination hk + w * (s^2 + p^2) * hs2
    have hv : v = 0 := by
      have e : (4*s^3*w) * v = 0 := by linear_combination E03
      exact (mul_eq_zero.mp e).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs)) hw)
    subst hv
    have hpr : p = w + 28*r := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (9:ℂ) ≠ 0)
        (pow_ne_zero 3 hp)) hw)
      linear_combination E30 - 9 * hk'
    have h20 : 42*r^2 + 3*r*w - 7*w^2 + 7*p^2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (-9:ℂ) ≠ 0)
        (pow_ne_zero 2 hp)) hw)
      linear_combination E20 + 63 * hk'
    have hr1 : r * (14*r + w) = 0 := by
      linear_combination (h20 - 7 * (p + w + 28*r) * hpr) / 395
    have hr2 : r * ((7*r + w) * (r - w) * (r + w)) = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-9:ℂ) ≠ 0) hw)
      linear_combination E00
    have hr : r = 0 := by
      by_contra hr
      have hw' : w = -14 * r := by
        linear_combination (mul_eq_zero.mp hr1).resolve_left hr
      have e := (mul_eq_zero.mp hr2).resolve_left hr
      rw [hw'] at e
      have e' : (1365 : ℂ) * r^3 = 0 := by linear_combination e
      exact hr (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
        ((mul_eq_zero.mp e').resolve_left (by norm_num)))
    subst hr
    have hpw : p = w := by linear_combination hpr
    subst hpw
    exact ⟨rfl, rfl, rfl, rfl, rfl, sq_eq_sq_iff_eq_or_eq_neg.mp hs2⟩

noncomputable def discLabel (B : M3) : Bool := by classical exact decide (B 1 1 = B 2 2)

private theorem classify {B : M3} (hb : B.det ≠ 0)
    (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B *ᵥ t)).det = c * (net t).det) :
    B 2 2 ≠ 0 ∧ B = B 2 2 •
      !![1,0,0; 0,if discLabel B then (1:ℂ) else -1,0; 0,0,1] := by
  obtain ⟨k, hk, h⟩ := h
  have he (t : V3) : form ((B *ᵥ t) 0) ((B *ᵥ t) 1) ((B *ᵥ t) 2) =
      k * form (t 0) (t 1) (t 2) := by
    have e := h t
    rw [det_net, det_net] at e
    linear_combination e / 3
  obtain ⟨h20, h21, hw⟩ := bottom_row hb hk he
  have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by
    intro hz
    apply hb
    rw [Matrix.det_fin_three, h20, h21]
    linear_combination B 2 2 * hz
  have hv (a b : ℂ) : form (B 0 0*a + B 0 1*b + B 0 2) (B 1 0*a + B 1 1*b + B 1 2) (B 2 2) =
      k * form a b 1 := by
    have e := he ![a, b, 1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h20, h21] at e
    simpa using e
  obtain ⟨hq, hu, hr, hv', hp, hs⟩ := block hw hd hv
  refine ⟨hw, ?_⟩
  have hsign : B 1 1 = B 2 2 * (if discLabel B then (1:ℂ) else -1) := by
    by_cases h : B 1 1 = B 2 2
    · simp [discLabel, h]
    · simp [discLabel, hs.resolve_left h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h20, h21, hq, hu, hr, hv', hp, hsign]

theorem discLabel_eq {B B' : M3} (hB : B.det ≠ 0) (hB' : B'.det ≠ 0)
    (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B *ᵥ t)).det = c * (net t).det)
    (h' : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B' *ᵥ t)).det = c * (net t).det)
    (he : discLabel B = discLabel B') :
    ∃ u : ℂ, u ≠ 0 ∧ B = u • B' := by
  obtain ⟨ha, hm⟩ := classify hB h
  obtain ⟨hb, hn⟩ := classify hB' h'
  refine ⟨_, div_ne_zero ha hb, hm.trans ?_⟩
  rw [he]
  conv_rhs => rhs; rw [hn]
  rw [smul_smul, div_mul_cancel₀ _ hb]

end Paper60.OpusBases.X42
