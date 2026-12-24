import Mathlib

/-! # Lemma 10.3 (`lem:conj`)

Manuscript `main.tex` (fd7834f), lines 733–738:

"Let h and n be positive integers, let Q ∥ n, and let W = [[QA, B], [nC, QE]] be an integral
matrix with det W = Q. Let x = [[a, hβ], [hnγ, d]] ∈ SL₂(ℤ) with β, γ ∈ ℤ and a ≡ d (mod h), and
let y_ij be the entries of y = W x W⁻¹. Then
  y₁₂ = AB(d−a) + h(QA²β − (n/Q)B²γ),
  y₂₁ = nCE(a−d) + hn(QE²γ − (n/Q)C²β),
  y₂₂ = d + (n/Q)BC(d−a) + hn(ACβ − BEγ).
In particular y ∈ SL₂(ℤ), h ∣ y₁₂ and hn ∣ y₂₁. For every prime p we have
y₂₂ ≡ d (mod p^{v_p(hn)}) if p ∤ Q, and y₂₂ ≡ a (mod p^{v_p(hn)}) if p ∣ Q."

`Q ∥ n` is `Q ∣ n ∧ Nat.Coprime Q (n / Q)`. The product `y = W x W⁻¹` is computed in `M₂(ℚ)`;
indices are 0-based (`y 0 1 = y₁₂`, `y 1 0 = y₂₁`, `y 1 1 = y₂₂`). `n / Q` is the exact quotient.
-/

set_option autoImplicit false

namespace Paper60.RMLemma103

open Matrix

/-- **Lemma 10.3** (`lem:conj`). -/
theorem lemma_10_3 (h n Q : ℕ) (_hh : 0 < h) (hn : 0 < n) (hQn : Q ∣ n)
    (hcop : Nat.Coprime Q (n / Q)) (A B C E : ℤ)
    (hdet : (!![(Q : ℤ) * A, B; (n : ℤ) * C, (Q : ℤ) * E] : Matrix (Fin 2) (Fin 2) ℤ).det = Q)
    (a d β γ : ℤ) (x : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hx : (x : Matrix (Fin 2) (Fin 2) ℤ) = !![a, (h : ℤ) * β; (h : ℤ) * n * γ, d])
    (had : a ≡ d [ZMOD h]) :
    let W : Matrix (Fin 2) (Fin 2) ℚ := !![(Q : ℚ) * A, B; (n : ℚ) * C, (Q : ℚ) * E]
    let y : Matrix (Fin 2) (Fin 2) ℚ :=
      W * (x : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) * W⁻¹
    let k : ℤ := ((n / Q : ℕ) : ℤ)
    y 0 1 = ((A * B * (d - a) + h * (Q * A ^ 2 * β - k * B ^ 2 * γ) : ℤ) : ℚ) ∧
    y 1 0 = ((n * C * E * (a - d) + h * n * (Q * E ^ 2 * γ - k * C ^ 2 * β) : ℤ) : ℚ) ∧
    y 1 1 = ((d + k * B * C * (d - a) + h * n * (A * C * β - B * E * γ) : ℤ) : ℚ) ∧
    ∃ Y : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (Y : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) = y ∧
      (h : ℤ) ∣ Y 0 1 ∧ ((h * n : ℕ) : ℤ) ∣ Y 1 0 ∧
      ∀ p : ℕ, p.Prime →
        (¬ p ∣ Q → Y 1 1 ≡ d [ZMOD (p ^ (h * n).factorization p : ℕ)]) ∧
        (p ∣ Q → Y 1 1 ≡ a [ZMOD (p ^ (h * n).factorization p : ℕ)]) := by
  intro W y k
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (by rintro rfl; simp at hQn; omega)
  have hnk : (n : ℤ) = Q * k := by
    simp only [k]; exact_mod_cast (Nat.mul_div_cancel' hQn).symm
  -- the relation `Q A E - (n/Q) B C = 1`
  have hr : (Q : ℤ) * A * E - k * B * C = 1 := by
    rw [Matrix.det_fin_two_of, hnk] at hdet
    have hQ' : (Q : ℤ) ≠ 0 := by exact_mod_cast hQpos.ne'
    apply mul_left_cancel₀ hQ'
    linear_combination hdet
  obtain ⟨t, ht⟩ : (h : ℤ) ∣ d - a := (Int.ModEq.dvd had)
  -- the integral entries of `y`
  set y12 : ℤ := A * B * (d - a) + h * (Q * A ^ 2 * β - k * B ^ 2 * γ) with hy12
  set y21 : ℤ := n * C * E * (a - d) + h * n * (Q * E ^ 2 * γ - k * C ^ 2 * β) with hy21
  set y22 : ℤ := d + k * B * C * (d - a) + h * n * (A * C * β - B * E * γ) with hy22
  set y11 : ℤ := a + d - y22 with hy11
  set WZ : Matrix (Fin 2) (Fin 2) ℤ := !![(Q : ℤ) * A, B; (n : ℤ) * C, (Q : ℤ) * E] with hWZ
  set YM : Matrix (Fin 2) (Fin 2) ℤ := !![y11, y12; y21, y22] with hYM
  -- `W x = Y W` over ℤ
  have hcomm : WZ * (x : Matrix (Fin 2) (Fin 2) ℤ) = YM * WZ := by
    rw [hx]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hWZ, hYM, hy11, hy12, hy21, hy22, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      rw [hnk] <;>
      first
      | linear_combination (-(B * Q * γ * h * k)) * hr
      | linear_combination (-(A * Q * β * h) + B * a - B * d) * hr
      | linear_combination (-(Q * k * (C * a - C * d + E * Q * γ * h))) * hr
      | linear_combination (-(C * Q * β * h * k)) * hr
  have hdetW : WZ.det = Q := hdet
  have hdetY : YM.det = 1 := by
    have h1 := congrArg Matrix.det hcomm
    rw [Matrix.det_mul, Matrix.det_mul, x.2, hdetW, mul_one] at h1
    have hQ' : (Q : ℤ) ≠ 0 := by exact_mod_cast hQpos.ne'
    exact (mul_left_eq_self₀.mp h1.symm).resolve_right hQ'
  let Y : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨YM, hdetY⟩
  -- `y = Y` over ℚ
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hWmap : W = WZ.map f := by
    simp only [W, hWZ, f]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hWdet : W.det = Q := by
    rw [hWmap]
    change (f.mapMatrix WZ).det = Q
    rw [← RingHom.map_det, hdetW]
    simp [f]
  have hWunit : IsUnit W.det := by
    rw [hWdet]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hQpos.ne')
  have hcommQ : W * (x : Matrix (Fin 2) (Fin 2) ℤ).map f = YM.map f * W := by
    have := congrArg f.mapMatrix hcomm
    rw [map_mul, map_mul] at this
    rw [hWmap]
    exact this
  have hy : y = YM.map f := by
    change W * (x : Matrix (Fin 2) (Fin 2) ℤ).map f * W⁻¹ = _
    rw [hcommQ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hWunit, Matrix.mul_one]
  have hyij : ∀ i j, y i j = ((YM i j : ℤ) : ℚ) := by
    intro i j; rw [hy]; rfl
  refine ⟨?_, ?_, ?_, Y, hy.symm, ?_, ?_, fun p hp => ⟨fun hpQ => ?_, fun hpQ => ?_⟩⟩
  · rw [hyij]; rfl
  · rw [hyij]; rfl
  · rw [hyij]; rfl
  · change (h : ℤ) ∣ y12
    rw [hy12, ht]
    exact ⟨A * B * t + (Q * A ^ 2 * β - k * B ^ 2 * γ), by ring⟩
  · change ((h * n : ℕ) : ℤ) ∣ y21
    rw [hy21, show (a - d) = -(d - a) by ring, ht]
    exact ⟨-(C * E * t) + (Q * E ^ 2 * γ - k * C ^ 2 * β), by push_cast; ring⟩
  · -- `p ∤ Q`: `p^{v_p(hn)}` divides `h (n/Q)`
    have hP : p ^ (h * n).factorization p ∣ h * (n / Q) * Q := by
      rw [mul_assoc, Nat.div_mul_cancel hQn]; exact Nat.ordProj_dvd (h * n) p
    have hcP : Nat.Coprime (p ^ (h * n).factorization p) Q :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpQ)
    have hPk : ((p ^ (h * n).factorization p : ℕ) : ℤ) ∣ (h : ℤ) * k := by
      have := hcP.dvd_of_dvd_mul_right hP
      simp only [k]; exact_mod_cast this
    have hPn : ((p ^ (h * n).factorization p : ℕ) : ℤ) ∣ (h : ℤ) * n := by
      exact_mod_cast Nat.ordProj_dvd (h * n) p
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    change _ ∣ y22 - d
    have he : y22 - d = (h * k) * (B * C * t) + (h * n) * (A * C * β - B * E * γ) := by
      rw [hy22, ht]; ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left hPk _) (dvd_mul_of_dvd_left hPn _)
  · -- `p ∣ Q`: `p^{v_p(hn)}` divides `h Q`
    have hP : p ^ (h * n).factorization p ∣ h * Q * (n / Q) := by
      rw [mul_assoc, Nat.mul_div_cancel' hQn]; exact Nat.ordProj_dvd (h * n) p
    have hcP : Nat.Coprime (p ^ (h * n).factorization p) (n / Q) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_left hpQ hcop)
    have hPQ : ((p ^ (h * n).factorization p : ℕ) : ℤ) ∣ (h : ℤ) * Q := by
      have := hcP.dvd_of_dvd_mul_right hP
      exact_mod_cast this
    have hPn : ((p ^ (h * n).factorization p : ℕ) : ℤ) ∣ (h : ℤ) * n := by
      exact_mod_cast Nat.ordProj_dvd (h * n) p
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    change _ ∣ y22 - a
    have he : y22 - a = (h * Q) * (A * E * t) + (h * n) * (A * C * β - B * E * γ) := by
      rw [hy22]; linear_combination (-(d - a)) * hr + ((Q : ℤ) * A * E) * ht
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left hPQ _) (dvd_mul_of_dvd_left hPn _)

end Paper60.RMLemma103

#print axioms Paper60.RMLemma103.lemma_10_3
