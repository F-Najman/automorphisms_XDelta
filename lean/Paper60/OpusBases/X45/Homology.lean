import Paper60.OpusBases.X45.QuarticCert

/-! # Linear maps preserving the plane quartic of X₀(45)

Let `F = x⁴ − 21x²y² + 9y⁴ + 7x²z² + 3y²z² + z⁴` and let `A ∈ GL₃(ℂ)` satisfy `F ∘ A = λF`
(`Preserves A`). Since `F` is even in `z`, the map `A · diag(1, 1, −1) · A⁻¹` is a homology
preserving `F`, with centre the third column `P` of `A` and axis spanned by the first two columns
`U`, `V`. Comparing the coefficients of `z` and `z³` in `F(xU + yV + zP) = F(xU + yV − zP)` gives
`P · ∇F(w) = 0` and `w · ∇F(P) = 0` for `w` on the axis (`polar_one`, `polar_three`).

* `exists_centre`: `P` is proportional to one of the nine points `centre s i`
  (`e₁, e₂, e₃, (±s, 1, ±s), (0, 1, ±s)`, `s² = −3`); the algebra is in `QuarticCert`.
* `diag_of_fix`: if `P` is proportional to `e₃`, then `A = diag(±c, ±c, c)`.
* `diag_of_same_centre`: if the third columns of `A⁻¹` and `B⁻¹` are proportional to the same
  centre, then `A = diag(c₀, c₁, c₂) · B` with `c₀² = c₁² = c₂² ≠ 0`. -/

namespace Paper60.OpusBases.X45

open Matrix

/-- The quartic on vectors. -/
def Fv (x : Fin 3 → ℂ) : ℂ := Fq (x 0) (x 1) (x 2)

/-- `A` maps the quartic to a multiple of itself. -/
def Preserves (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ lam : ℂ, ∀ x : Fin 3 → ℂ, Fv (A *ᵥ x) = lam * Fv x

theorem mulVec_three (A : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ) (i : Fin 3) :
    (A *ᵥ x) i = A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem Preserves.scalar {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : Preserves A) :
    ∃ lam : ℂ, ∀ x y z : ℂ, Fq (A 0 0 * x + A 0 1 * y + A 0 2 * z)
      (A 1 0 * x + A 1 1 * y + A 1 2 * z) (A 2 0 * x + A 2 1 * y + A 2 2 * z) =
        lam * Fq x y z := by
  obtain ⟨lam, h⟩ := hA
  refine ⟨lam, fun x y z => ?_⟩
  have := h ![x, y, z]
  simpa [Fv, mulVec_three] using this

theorem Preserves.mul {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : Preserves A) (hB : Preserves B) :
    Preserves (A * B) := by
  obtain ⟨la, ha⟩ := hA
  obtain ⟨lb, hb⟩ := hB
  refine ⟨la * lb, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec, ha, hb, mul_assoc]

theorem Preserves.inv {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : Preserves A) (hd : A.det ≠ 0) :
    Preserves A⁻¹ := by
  obtain ⟨lam, h⟩ := hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  have hx (x : Fin 3 → ℂ) : lam * Fv (A⁻¹ *ᵥ x) = Fv x := by
    rw [← h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
  have hlam : lam ≠ 0 := by
    intro h0
    have := hx ![0, 0, 1]
    rw [h0, zero_mul] at this
    simp [Fv, Fq] at this
  exact ⟨lam⁻¹, fun x => by rw [← hx x, inv_mul_cancel_left₀ hlam]⟩

/-! ### The two polar conditions -/

theorem Fq_odd {R : Type*} [CommRing R] (w0 w1 w2 p0 p1 p2 z : R) :
    Fq (w0 + p0 * z) (w1 + p1 * z) (w2 + p2 * z) - Fq (w0 - p0 * z) (w1 - p1 * z) (w2 - p2 * z) =
      2 * z * (p0 * gF0 w0 w1 w2 + p1 * gF1 w0 w1 w2 + p2 * gF2 w0 w1 w2) +
        2 * z ^ 3 * (w0 * gF0 p0 p1 p2 + w1 * gF1 p0 p1 p2 + w2 * gF2 p0 p1 p2) := by
  simp only [Fq, gF0, gF1, gF2]
  ring

section Polar

variable {u0 u1 u2 v0 v1 v2 p0 p1 p2 lam : ℂ}
  (hP : ∀ x y z : ℂ, Fq (u0 * x + v0 * y + p0 * z) (u1 * x + v1 * y + p1 * z)
    (u2 * x + v2 * y + p2 * z) = lam * Fq x y z)
include hP

private theorem polar_aux (x y : ℂ) :
    (p0 * gF0 (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) +
        p1 * gF1 (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) +
        p2 * gF2 (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) = 0) ∧
      ((u0 * x + v0 * y) * gF0 p0 p1 p2 + (u1 * x + v1 * y) * gF1 p0 p1 p2 +
        (u2 * x + v2 * y) * gF2 p0 p1 p2 = 0) := by
  have o1 := Fq_odd (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) p0 p1 p2 1
  have o2 := Fq_odd (u0 * x + v0 * y) (u1 * x + v1 * y) (u2 * x + v2 * y) p0 p1 p2 2
  have a1 := hP x y 1
  have b1 := hP x y (-1)
  have a2 := hP x y 2
  have b2 := hP x y (-2)
  have s1 : Fq x y (-1) = Fq x y 1 := by simp only [Fq]; ring
  have s2 : Fq x y (-2) = Fq x y 2 := by simp only [Fq]; ring
  rw [s1] at b1
  rw [s2] at b2
  rw [show u0 * x + v0 * y + p0 * -1 = u0 * x + v0 * y - p0 * 1 by ring,
    show u1 * x + v1 * y + p1 * -1 = u1 * x + v1 * y - p1 * 1 by ring,
    show u2 * x + v2 * y + p2 * -1 = u2 * x + v2 * y - p2 * 1 by ring] at b1
  rw [show u0 * x + v0 * y + p0 * -2 = u0 * x + v0 * y - p0 * 2 by ring,
    show u1 * x + v1 * y + p1 * -2 = u1 * x + v1 * y - p1 * 2 by ring,
    show u2 * x + v2 * y + p2 * -2 = u2 * x + v2 * y - p2 * 2 by ring] at b2
  rw [a1, b1] at o1
  rw [a2, b2] at o2
  constructor
  · linear_combination (-(2 / 3 : ℂ)) * o1 + (1 / 12 : ℂ) * o2
  · linear_combination (1 / 6 : ℂ) * o1 - (1 / 12 : ℂ) * o2

/-- `P · ∇F(ℓ × e) = 0` for `ℓ = U × V`. -/
theorem polar_one (e0 e1 e2 : ℂ) :
    GI (u1 * v2 - u2 * v1) (u2 * v0 - u0 * v2) (u0 * v1 - u1 * v0) p0 p1 p2 e0 e1 e2 = 0 := by
  have h := (polar_aux hP (-(v0 * e0 + v1 * e1 + v2 * e2)) (u0 * e0 + u1 * e1 + u2 * e2)).1
  rw [GI,
    show (u2 * v0 - u0 * v2) * e2 - (u0 * v1 - u1 * v0) * e1 =
      u0 * -(v0 * e0 + v1 * e1 + v2 * e2) + v0 * (u0 * e0 + u1 * e1 + u2 * e2) by ring,
    show (u0 * v1 - u1 * v0) * e0 - (u1 * v2 - u2 * v1) * e2 =
      u1 * -(v0 * e0 + v1 * e1 + v2 * e2) + v1 * (u0 * e0 + u1 * e1 + u2 * e2) by ring,
    show (u1 * v2 - u2 * v1) * e1 - (u2 * v0 - u0 * v2) * e0 =
      u2 * -(v0 * e0 + v1 * e1 + v2 * e2) + v2 * (u0 * e0 + u1 * e1 + u2 * e2) by ring]
  exact h

/-- `U · ∇F(P) = 0` and `V · ∇F(P) = 0`. -/
theorem polar_three :
    u0 * gF0 p0 p1 p2 + u1 * gF1 p0 p1 p2 + u2 * gF2 p0 p1 p2 = 0 ∧
      v0 * gF0 p0 p1 p2 + v1 * gF1 p0 p1 p2 + v2 * gF2 p0 p1 p2 = 0 := by
  have h1 := (polar_aux hP 1 0).2
  have h2 := (polar_aux hP 0 1).2
  constructor
  · linear_combination h1
  · linear_combination h2

end Polar

/-! ### The nine centres -/

/-- The nine centres of homologies of `F`, for `s² = −3`. -/
def centre (s : ℂ) : Fin 9 → Fin 3 → ℂ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, 1, s], ![s, 1, -s], ![-s, 1, s], ![-s, 1, -s],
    ![0, 1, s], ![0, 1, -s]]

private theorem vec_eq {a0 a1 a2 : ℂ} {b : Fin 3 → ℂ} (h0 : a0 = b 0) (h1 : a1 = b 1)
    (h2 : a2 = b 2) : ![a0, a1, a2] = b := by
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

set_option maxHeartbeats 1000000 in
/-- The algebraic core: the two polar conditions force `P` to be a centre. -/
theorem centre_of_polar {s : ℂ} (hs : s ^ 2 = -3) (l0 l1 l2 p0 p1 p2 : ℂ)
    (hI : ∀ e0 e1 e2 : ℂ, GI l0 l1 l2 p0 p1 p2 e0 e1 e2 = 0)
    (hII0 : gF1 p0 p1 p2 * l2 - gF2 p0 p1 p2 * l1 = 0)
    (hII1 : gF2 p0 p1 p2 * l0 - gF0 p0 p1 p2 * l2 = 0)
    (hII2 : gF0 p0 p1 p2 * l1 - gF1 p0 p1 p2 * l0 = 0)
    (hlp : l0 * p0 + l1 * p1 + l2 * p2 ≠ 0) :
    ∃ i : Fin 9, ∃ t : ℂ, ![p0, p1, p2] = t • centre s i := by
  have hfac (a b : ℂ) (h : a ^ 2 + 3 * b ^ 2 = 0) : a = s * b ∨ a = -(s * b) := by
    have : (a - s * b) * (a + s * b) = 0 := by linear_combination h - b ^ 2 * hs
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  by_cases h0 : l0 = 0
  · by_cases h1 : l1 = 0
    · -- chart 3
      have h2 : l2 ≠ 0 := by
        rintro rfl
        exact hlp (by rw [h0, h1]; ring)
      obtain ⟨c0, c1⟩ := chart3 l0 l1 l2 p0 p1 p2 h0 h1 hI hII0 hII1 hII2
      have q0 : p0 = 0 := (mul_eq_zero.mp c0).resolve_left (pow_ne_zero 3 h2)
      have q1 : p1 = 0 := (mul_eq_zero.mp c1).resolve_left (pow_ne_zero 3 h2)
      exact ⟨2, p2, vec_eq (by simp [centre, q0]) (by simp [centre, q1]) (by simp [centre])⟩
    · -- chart 2
      obtain ⟨c0, c1⟩ := chart2 l0 l1 l2 p0 p1 p2 h0 hI hII0 hII1 hII2
      have q0 : p0 = 0 := (mul_eq_zero.mp c0).resolve_left (pow_ne_zero 3 h1)
      rcases mul_eq_zero.mp ((mul_eq_zero.mp c1).resolve_left (pow_ne_zero 3 h1)) with q2 | q2
      · exact ⟨1, p1, vec_eq (by simp [centre, q0]) (by simp [centre]) (by simp [centre, q2])⟩
      · rcases hfac p2 p1 q2 with q | q
        · exact ⟨7, p1, vec_eq (by simp [centre, q0]) (by simp [centre])
            (by simp [centre, q, mul_comm])⟩
        · exact ⟨8, p1, vec_eq (by simp [centre, q0]) (by simp [centre])
            (by simp [centre, q, mul_comm])⟩
  · -- chart 1
    obtain ⟨c1, c2, c3⟩ := chart1 l0 l1 l2 p0 p1 p2 hI hII0 hII1 hII2
    have t1 : p1 * (p2 ^ 2 - p0 ^ 2) = 0 :=
      (mul_eq_zero.mp c1).resolve_left (pow_ne_zero 4 h0)
    have t2 : p2 * (p2 ^ 2 - p0 ^ 2) = 0 :=
      (mul_eq_zero.mp c2).resolve_left (pow_ne_zero 4 h0)
    have t3 : 3 * p1 ^ 2 + p2 ^ 2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp c3).resolve_left (pow_ne_zero 3 h0))).resolve_left hlp
    by_cases hq : p2 ^ 2 - p0 ^ 2 = 0
    · have hpm : p0 = p2 ∨ p0 = -p2 := by
        have : (p0 - p2) * (p0 + p2) = 0 := by linear_combination -hq
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl (by linear_combination h)
        · exact Or.inr (by linear_combination h)
      rcases hfac p2 p1 (by linear_combination t3) with q | q <;> rcases hpm with e | e
      · exact ⟨3, p1, vec_eq (by simp [centre, e, q, mul_comm]) (by simp [centre])
          (by simp [centre, q, mul_comm])⟩
      · exact ⟨5, p1, vec_eq (by simp [centre, e, q, mul_comm]) (by simp [centre])
          (by simp [centre, q, mul_comm])⟩
      · exact ⟨6, p1, vec_eq (by simp [centre, e, q, mul_comm]) (by simp [centre])
          (by simp [centre, q, mul_comm])⟩
      · exact ⟨4, p1, vec_eq (by simp [centre, e, q, mul_comm]) (by simp [centre])
          (by simp [centre, q, mul_comm])⟩
    · have q1 : p1 = 0 := (mul_eq_zero.mp t1).resolve_right hq
      have q2 : p2 = 0 := (mul_eq_zero.mp t2).resolve_right hq
      exact ⟨0, p0, vec_eq (by simp [centre]) (by simp [centre, q1]) (by simp [centre, q2])⟩

/-- The third column of a matrix. -/
def col2 (A : Matrix (Fin 3) (Fin 3) ℂ) : Fin 3 → ℂ := ![A 0 2, A 1 2, A 2 2]

theorem mulVec_e3 (A : Matrix (Fin 3) (Fin 3) ℂ) : A *ᵥ ![0, 0, 1] = col2 A := by
  funext j
  rw [mulVec_three]
  fin_cases j <;> simp [col2]

/-- **The centre of the homology attached to a map preserving `F`** is one of nine points. -/
theorem exists_centre {s : ℂ} (hs : s ^ 2 = -3) {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : Preserves A) (hd : A.det ≠ 0) : ∃ i : Fin 9, ∃ t : ℂ, col2 A = t • centre s i := by
  obtain ⟨lam, hP⟩ := hA.scalar
  obtain ⟨hU, hV⟩ := polar_three hP
  refine centre_of_polar hs _ _ _ _ _ _ (polar_one hP) ?_ ?_ ?_ ?_
  · linear_combination A 0 0 * hV - A 0 1 * hU
  · linear_combination A 1 0 * hV - A 1 1 * hU
  · linear_combination A 2 0 * hV - A 2 1 * hU
  · intro h
    apply hd
    rw [Matrix.det_fin_three]
    linear_combination h

/-! ### The stabilizer of the centre `e₃` -/

set_option maxHeartbeats 1000000 in
/-- A map preserving `F` whose third column is proportional to `e₃` is `diag(±c, ±c, c)`. -/
theorem diag_of_fix {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : Preserves M) (hd : M.det ≠ 0)
    (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 0 0 ^ 2 = M 2 2 ^ 2 ∧
      M 1 1 ^ 2 = M 2 2 ^ 2 ∧ M 2 2 ≠ 0 := by
  obtain ⟨lam, hP⟩ := hM.scalar
  have hc : M 2 2 ≠ 0 := by
    intro hc
    apply hd
    rw [Matrix.det_fin_three, h02, h12, hc]
    ring
  have hc3 : (4 : ℂ) * M 2 2 ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hc)
  obtain ⟨hU, hV⟩ := polar_three hP
  rw [h02, h12] at hU hV
  have h20 : M 2 0 = 0 := by
    have : M 2 0 * (4 * M 2 2 ^ 3) = 0 := by
      simp only [gF0, gF1, gF2] at hU
      linear_combination hU
    exact (mul_eq_zero.mp this).resolve_right hc3
  have h21 : M 2 1 = 0 := by
    have : M 2 1 * (4 * M 2 2 ^ 3) = 0 := by
      simp only [gF0, gF1, gF2] at hV
      linear_combination hV
    exact (mul_eq_zero.mp this).resolve_right hc3
  have hlam : lam = M 2 2 ^ 4 := by
    have := hP 0 0 1
    rw [h02, h12] at this
    simp only [Fq] at this
    linear_combination -this
  have hB (x y z : ℂ) : Fq (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) (M 2 2 * z) =
      M 2 2 ^ 4 * Fq x y z := by
    have := hP x y z
    rw [h02, h12, h20, h21, hlam] at this
    rw [← this]
    congr 1 <;> ring
  obtain ⟨hb, hg⟩ := block _ _ _ _ _ hB
  have hb : M 0 1 = 0 := (mul_eq_zero.mp hb).resolve_left (pow_ne_zero 6 hc)
  have hg : M 1 0 = 0 := (mul_eq_zero.mp hg).resolve_left (pow_ne_zero 6 hc)
  have hc2 : M 2 2 ^ 2 ≠ 0 := pow_ne_zero 2 hc
  refine ⟨hb, hg, h20, h21, ?_, ?_, hc⟩
  · have ea := hB 1 0 0
    have eb := hB 1 0 1
    rw [hb, hg] at ea eb
    simp only [Fq] at ea eb
    have : M 2 2 ^ 2 * (M 0 0 ^ 2 - M 2 2 ^ 2) = 0 := by
      linear_combination (1 / 7 : ℂ) * eb - (1 / 7 : ℂ) * ea
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc2)
  · have ea := hB 0 1 0
    have eb := hB 0 1 1
    rw [hb, hg] at ea eb
    simp only [Fq] at ea eb
    have : M 2 2 ^ 2 * (M 1 1 ^ 2 - M 2 2 ^ 2) = 0 := by
      linear_combination (1 / 3 : ℂ) * eb - (1 / 3 : ℂ) * ea
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc2)

theorem centre_ne_zero (s : ℂ) (i : Fin 9) : centre s i ≠ 0 := by
  intro h
  fin_cases i
  · simpa [centre] using congrFun h 0
  · simpa [centre] using congrFun h 1
  · simpa [centre] using congrFun h 2
  all_goals simpa [centre] using congrFun h 1

/-- **Two maps preserving `F` with the same centre differ by `diag(±c, ±c, c)`.** -/
theorem diag_of_same_centre {s : ℂ} {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : Preserves A)
    (hB : Preserves B) (hdA : A.det ≠ 0) (hdB : B.det ≠ 0) {i : Fin 9} {t t' : ℂ}
    (hcA : col2 A⁻¹ = t • centre s i) (hcB : col2 B⁻¹ = t' • centre s i) :
    ∃ c : Fin 3 → ℂ, c 2 ≠ 0 ∧ c 0 ^ 2 = c 2 ^ 2 ∧ c 1 ^ 2 = c 2 ^ 2 ∧
      A = Matrix.diagonal c * B := by
  have huA : IsUnit A.det := isUnit_iff_ne_zero.mpr hdA
  have huB : IsUnit B.det := isUnit_iff_ne_zero.mpr hdB
  have ht : t ≠ 0 := by
    rintro rfl
    have h1 : A *ᵥ (A⁻¹ *ᵥ ![0, 0, 1]) = ![0, 0, 1] := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A huA, Matrix.one_mulVec]
    rw [mulVec_e3, hcA, zero_smul, Matrix.mulVec_zero] at h1
    simpa using congrFun h1 2
  -- `A` maps the centre to a multiple of `e₃`
  have hAc : A *ᵥ centre s i = t⁻¹ • ![0, 0, 1] := by
    have h1 : A *ᵥ (A⁻¹ *ᵥ ![0, 0, 1]) = ![0, 0, 1] := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A huA, Matrix.one_mulVec]
    rw [mulVec_e3, hcA, Matrix.mulVec_smul] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ ht, one_smul]
  set M := A * B⁻¹ with hMdef
  have hM : Preserves M := hA.mul (hB.inv hdB)
  have hMd : M.det ≠ 0 := by
    rw [hMdef, Matrix.det_mul]
    refine mul_ne_zero hdA ?_
    intro h0
    have := congrArg Matrix.det (Matrix.nonsing_inv_mul B huB)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hcol : col2 M = (t' * t⁻¹) • ![0, 0, 1] := by
    rw [← mulVec_e3, hMdef, ← Matrix.mulVec_mulVec, mulVec_e3, hcB, Matrix.mulVec_smul, hAc,
      smul_smul]
  have h02 : M 0 2 = 0 := by simpa [col2] using congrFun hcol 0
  have h12 : M 1 2 = 0 := by simpa [col2] using congrFun hcol 1
  obtain ⟨h01, h10, h20, h21, h0, h1, h2⟩ := diag_of_fix hM hMd h02 h12
  refine ⟨![M 0 0, M 1 1, M 2 2], by simpa using h2, by simpa using h0, by simpa using h1, ?_⟩
  have hMdiag : M = Matrix.diagonal ![M 0 0, M 1 1, M 2 2] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h01, h10, h20, h21, h02, h12]
  rw [← hMdiag, hMdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul B huB, Matrix.mul_one]

end Paper60.OpusBases.X45
