import Paper60.Row45.Starter
import Paper60.Row30.Net

/-! # The discriminant action of the level-45 net has at most six projective classes

In the coordinates `(Z₀, Z₁, Z₂, u, v)` the net is `net ω t` and its discriminant is
`t₀ t₁ t₂ Q(t)` with the nonsingular conic `Q` (`det_net`, `conic_nonsingular`).

Let `B` be invertible and preserve the discriminant up to a scalar. On each coordinate plane
`t_k = 0` the product of the three linear forms `(B t)_m` and of `Q(B t)` vanishes. The conic
cannot vanish there: its Gram matrix `Bᵀ S B` would have a vanishing two-by-two block and hence
determinant zero, while `det (Bᵀ S B) = -1350 (det B)²`. So some row of `B` is a multiple of
`e_k`. Invertibility makes this a permutation, and comparing mixed coefficients of `Q` shows
that the three nonzero entries agree. Hence `B` is a scalar times a permutation matrix. -/

namespace Paper60.Row45
open Matrix Polynomial
set_option autoImplicit false

abbrev M5 := Row30.M5
abbrev M3 := Row30.M3
abbrev V3 := Row30.V3

noncomputable section

/-- A primitive cube root of unity. -/
def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem ω_sq : ω ^ 2 + ω + 1 = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;> simp [ω, sq] <;> nlinarith [h]

theorem ω_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_sq

/-- The net in the coordinates `(Z₀, Z₁, Z₂, u, v)`. -/
abbrev znet (t : V3) : M5 := net ω t

def PreservesDiscriminant (B : M3) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (znet (B *ᵥ t)).det = c * (znet t).det

/-- The polarization of the conic. -/
def pol (a b c a' b' c' : ℂ) : ℂ :=
  8 * (a * a' + b * b' + c * c') - 7 * (a * b' + a' * b + b * c' + b' * c + c * a' + c' * a)

private theorem conic_add (a b c a' b' c' x : ℂ) :
    conic (a + a' * x) (b + b' * x) (c + c' * x) =
      conic a b c / 1 + pol a b c a' b' c' * x + conic a' b' c' * x ^ 2 := by
  unfold conic pol
  ring

private theorem poly_factor {a₀ b₀ a₁ b₁ a₂ b₂ α β γ : ℂ}
    (h : ∀ x : ℂ, (a₀ + b₀ * x) * (a₁ + b₁ * x) * (a₂ + b₂ * x) *
      (α + β * x + γ * x ^ 2) = 0) :
    (a₀ = 0 ∧ b₀ = 0) ∨ (a₁ = 0 ∧ b₁ = 0) ∨ (a₂ = 0 ∧ b₂ = 0) ∨
      (α = 0 ∧ β = 0 ∧ γ = 0) := by
  let P : ℂ[X] := (C a₀ + C b₀ * X) * (C a₁ + C b₁ * X) * (C a₂ + C b₂ * X) *
    (C α + C β * X + C γ * X ^ 2)
  have hP : P = 0 := Polynomial.funext fun x => by simpa [P] using h x
  have lin (a b : ℂ) (hl : C a + C b * X = 0) : a = 0 ∧ b = 0 := by
    have h0 := congrArg (fun q : ℂ[X] => q.coeff 0) hl
    have h1 := congrArg (fun q : ℂ[X] => q.coeff 1) hl
    simp only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero] at h0 h1
    norm_num at h0 h1
    exact ⟨h0, h1⟩
  have quad (hq : C α + C β * X + C γ * X ^ 2 = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
    have h0 := congrArg (fun q : ℂ[X] => q.coeff 0) hq
    have h1 := congrArg (fun q : ℂ[X] => q.coeff 1) hq
    have h2 := congrArg (fun q : ℂ[X] => q.coeff 2) hq
    simp only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero,
      coeff_C_mul_X_pow] at h0 h1 h2
    norm_num at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  rcases mul_eq_zero.mp hP with h3 | h3
  · rcases mul_eq_zero.mp h3 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h1 | h1
      · exact Or.inl (lin _ _ h1)
      · exact Or.inr (Or.inl (lin _ _ h1))
    · exact Or.inr (Or.inr (Or.inl (lin _ _ h2)))
  · exact Or.inr (Or.inr (Or.inr (quad h3)))

/-- The Gram matrix of the conic. -/
def S3 : M3 := !![8, -7, -7; -7, 8, -7; -7, -7, 8]

private theorem gram_apply (B : M3) (a b : Fin 3) :
    (Bᵀ * S3 * B) a b = pol (B 0 a) (B 1 a) (B 2 a) (B 0 b) (B 1 b) (B 2 b) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, S3, pol]
  simp
  ring

private theorem det_eq_zero_of_block (M : M3) {i j : Fin 3} (hij : i ≠ j)
    (h₁ : M i i = 0) (h₂ : M i j = 0) (h₃ : M j i = 0) (h₄ : M j j = 0) : M.det = 0 := by
  rw [det_fin_three]
  fin_cases i <;> fin_cases j <;> simp_all

private theorem mulVec_pair (B : M3) (i j : Fin 3) (x : ℂ) (m : Fin 3) :
    (B *ᵥ (Pi.single i 1 + x • Pi.single j 1)) m = B m i + B m j * x := by
  rw [mulVec_add, mulVec_smul, mulVec_single_one, mulVec_single_one]
  simp [mul_comm]

private theorem prod_three_eq_zero (t : V3) {k : Fin 3} (hk : t k = 0) :
    t 0 * t 1 * t 2 = 0 := by
  fin_cases k <;> simp_all

/-- On the coordinate plane `t_k = 0` some row of `B` is supported on column `k`. -/
private theorem row_of_plane {B : M3} (hd : B.det ≠ 0) {c : ℂ}
    (hP : ∀ t : V3, (B *ᵥ t) 0 * (B *ᵥ t) 1 * (B *ᵥ t) 2 *
      conic ((B *ᵥ t) 0) ((B *ᵥ t) 1) ((B *ᵥ t) 2) =
        c * (t 0 * t 1 * t 2 * conic (t 0) (t 1) (t 2)))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ m, B m i = 0 ∧ B m j = 0 := by
  have hx (x : ℂ) := hP (Pi.single i 1 + x • Pi.single j 1)
  have htk (x : ℂ) : (Pi.single i 1 + x • Pi.single j 1 : V3) k = 0 := by
    simp [hik.symm, hjk.symm]
  have h (x : ℂ) : (B 0 i + B 0 j * x) * (B 1 i + B 1 j * x) * (B 2 i + B 2 j * x) *
      (conic (B 0 i) (B 1 i) (B 2 i) + pol (B 0 i) (B 1 i) (B 2 i) (B 0 j) (B 1 j) (B 2 j) * x +
        conic (B 0 j) (B 1 j) (B 2 j) * x ^ 2) = 0 := by
    have e := hx x
    simp only [mulVec_pair] at e
    rw [prod_three_eq_zero _ (htk x), zero_mul, mul_zero, conic_add, div_one] at e
    exact e
  rcases poly_factor h with h0 | h1 | h2 | ⟨hα, hβ, hγ⟩
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩
  exfalso
  have hG : (Bᵀ * S3 * B).det = 0 := by
    apply det_eq_zero_of_block _ hij
    · rw [gram_apply]
      have : pol (B 0 i) (B 1 i) (B 2 i) (B 0 i) (B 1 i) (B 2 i) =
          2 * conic (B 0 i) (B 1 i) (B 2 i) := by unfold pol conic; ring
      rw [this, hα, mul_zero]
    · rw [gram_apply, hβ]
    · rw [gram_apply]
      have : pol (B 0 j) (B 1 j) (B 2 j) (B 0 i) (B 1 i) (B 2 i) =
          pol (B 0 i) (B 1 i) (B 2 i) (B 0 j) (B 1 j) (B 2 j) := by unfold pol; ring
      rw [this, hβ]
    · rw [gram_apply]
      have : pol (B 0 j) (B 1 j) (B 2 j) (B 0 j) (B 1 j) (B 2 j) =
          2 * conic (B 0 j) (B 1 j) (B 2 j) := by unfold pol conic; ring
      rw [this, hγ, mul_zero]
  rw [det_mul, det_mul, det_transpose, show S3.det = -1350 from conic_nonsingular] at hG
  have : B.det * B.det = 0 := by linear_combination -hG / 1350
  exact hd (mul_self_eq_zero.mp this)

private theorem row_ne_zero {B : M3} (hd : B.det ≠ 0) (m : Fin 3) : ∃ j, B m j ≠ 0 := by
  by_contra! h
  exact hd (det_eq_zero_of_row_eq_zero m h)

/-- The symmetric form of the conic. -/
private theorem conic_sum (v : V3) :
    conic (v 0) (v 1) (v 2) = 15 / 2 * ∑ m, v m ^ 2 - 7 / 2 * (∑ m, v m) ^ 2 := by
  simp only [Fin.sum_univ_three, conic]
  ring

/-- **The discriminant action.** An invertible `B` preserving the discriminant up to a scalar
is a nonzero scalar times a permutation matrix. -/
theorem disc_monomial {B : M3} (hd : B.det ≠ 0) (h : PreservesDiscriminant B) :
    ∃ (π : Equiv.Perm (Fin 3)) (l : ℂ), l ≠ 0 ∧ ∀ m j, B m j = if j = π m then l else 0 := by
  obtain ⟨c, hc, hB⟩ := h
  have hP (t : V3) : (B *ᵥ t) 0 * (B *ᵥ t) 1 * (B *ᵥ t) 2 *
      conic ((B *ᵥ t) 0) ((B *ᵥ t) 1) ((B *ᵥ t) 2) =
        c * (t 0 * t 1 * t 2 * conic (t 0) (t 1) (t 2)) := by
    have e := hB t
    rwa [det_net ω ω_sq, det_net ω ω_sq] at e
  -- each coordinate plane gives a row supported on one column
  have hrow (k : Fin 3) : ∃ m, ∀ j, j ≠ k → B m j = 0 := by
    fin_cases k
    · obtain ⟨m, h1, h2⟩ := row_of_plane hd hP (i := 1) (j := 2) (k := 0)
        (by decide) (by decide) (by decide)
      refine ⟨m, fun j hj => ?_⟩
      fin_cases j <;> simp_all
    · obtain ⟨m, h1, h2⟩ := row_of_plane hd hP (i := 0) (j := 2) (k := 1)
        (by decide) (by decide) (by decide)
      refine ⟨m, fun j hj => ?_⟩
      fin_cases j <;> simp_all
    · obtain ⟨m, h1, h2⟩ := row_of_plane hd hP (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide)
      refine ⟨m, fun j hj => ?_⟩
      fin_cases j <;> simp_all
  choose p hp using hrow
  have hinj : Function.Injective p := by
    intro k k' hkk
    by_contra hne
    obtain ⟨j, hj⟩ := row_ne_zero hd (p k)
    by_cases hjk : j = k
    · subst hjk
      exact hj (hkk ▸ hp k' j hne)
    · exact hj (hp k j hjk)
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
  let π := e.symm
  have hpπ (m : Fin 3) : p (π m) = m := e.apply_symm_apply m
  have hzero (m j : Fin 3) (hj : j ≠ π m) : B m j = 0 := by
    have := hp (π m) j hj
    rwa [hpπ] at this
  let μ (m : Fin 3) := B m (π m)
  have hμ (m : Fin 3) : μ m ≠ 0 := by
    obtain ⟨j, hj⟩ := row_ne_zero hd m
    by_cases hjm : j = π m
    · rwa [hjm] at hj
    · exact absurd (hzero m j hjm) hj
  have hy (t : V3) (m : Fin 3) : (B *ᵥ t) m = μ m * t (π m) := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single (π m) (fun j _ hj => by rw [hzero m j hj, zero_mul])
      (by simp)]
  -- evaluate at the four sign vectors
  let ν (k : Fin 3) := μ (π.symm k)
  have hsum (t : V3) : ∑ m, μ m * t (π m) = ∑ k, ν k * t k := by
    rw [← Equiv.sum_comp π (fun k => ν k * t k)]
    simp [ν]
  have hprod (t : V3) : (B *ᵥ t) 0 * (B *ᵥ t) 1 * (B *ᵥ t) 2 =
      (μ 0 * μ 1 * μ 2) * (t 0 * t 1 * t 2) := by
    have e := Equiv.prod_comp π t
    simp only [Fin.prod_univ_three] at e
    rw [hy, hy, hy, ← e]
    ring
  have hconic (t : V3) (ht : ∀ l, t l ^ 2 = 1) :
      conic ((B *ᵥ t) 0) ((B *ᵥ t) 1) ((B *ᵥ t) 2) =
        15 / 2 * ∑ m, μ m ^ 2 - 7 / 2 * (∑ k, ν k * t k) ^ 2 := by
    rw [conic_sum, ← hsum]
    simp only [hy, mul_pow, ht, mul_one]
  have hE (t : V3) (ht : ∀ l, t l ^ 2 = 1) :
      (μ 0 * μ 1 * μ 2) * (t 0 * t 1 * t 2) *
        (15 / 2 * ∑ m, μ m ^ 2 - 7 / 2 * (∑ k, ν k * t k) ^ 2) =
          c * (t 0 * t 1 * t 2 * conic (t 0) (t 1) (t 2)) := by
    rw [← hprod, ← hconic t ht]
    exact hP t
  have e₀ := hE ![1, 1, 1] (by intro l; fin_cases l <;> norm_num)
  have e₁ := hE ![-1, 1, 1] (by intro l; fin_cases l <;> norm_num)
  have e₂ := hE ![1, -1, 1] (by intro l; fin_cases l <;> norm_num)
  have e₃ := hE ![1, 1, -1] (by intro l; fin_cases l <;> norm_num)
  simp only [Fin.sum_univ_three, conic] at e₀ e₁ e₂ e₃
  norm_num at e₀ e₁ e₂ e₃
  have hμμ : μ 0 * μ 1 * μ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (hμ 0) (hμ 1)) (hμ 2)
  have hν (k : Fin 3) : ν k ≠ 0 := hμ _
  have h01 : (μ 0 * μ 1 * μ 2) * ν 2 * (ν 0 - ν 1) = 0 := by
    linear_combination (e₁ - e₂) / 14
  have h12 : (μ 0 * μ 1 * μ 2) * ν 0 * (ν 1 - ν 2) = 0 := by
    linear_combination (e₂ - e₃) / 14
  have hν01 : ν 0 = ν 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left (mul_ne_zero hμμ (hν 2)))
  have hν12 : ν 1 = ν 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left (mul_ne_zero hμμ (hν 0)))
  have hall (k : Fin 3) : ν k = ν 0 := by
    fin_cases k
    · rfl
    · exact hν01.symm
    · exact (hν01.trans hν12).symm
  refine ⟨π, ν 0, hν 0, fun m j => ?_⟩
  split_ifs with hj
  · subst hj
    have : ν (π m) = μ m := by simp [ν]
    rw [← hall (π m), this]
  · exact hzero m j hj

open Classical in
/-- The permutation of a monomial matrix, the label of the discriminant action. -/
def discLabel (B : M3) : Equiv.Perm (Fin 3) :=
  if h : ∃ π : Equiv.Perm (Fin 3), ∀ m j, j ≠ π m → B m j = 0 then h.choose else 1

private theorem discLabel_of_monomial {B : M3} {π : Equiv.Perm (Fin 3)} {l : ℂ} (hl : l ≠ 0)
    (hB : ∀ m j, B m j = if j = π m then l else 0) : discLabel B = π := by
  have hex : ∃ σ : Equiv.Perm (Fin 3), ∀ m j, j ≠ σ m → B m j = 0 :=
    ⟨π, fun m j hj => by rw [hB]; simp [hj]⟩
  rw [discLabel, dite_eq_left_of_eq_true (eq_true hex)]
  ext m
  by_contra hne
  have h0 := hex.choose_spec m (π m) (fun h => hne (congrArg Fin.val h.symm))
  rw [hB] at h0
  simp only [ite_true] at h0
  exact hl h0

/-- Two invertible matrices preserving the discriminant with the same label are proportional. -/
theorem discLabel_eq {B C : M3} (hb : B.det ≠ 0) (hc : C.det ≠ 0)
    (hB : PreservesDiscriminant B) (hC : PreservesDiscriminant C)
    (hl : discLabel B = discLabel C) : ∃ u : ℂ, u ≠ 0 ∧ B = u • C := by
  obtain ⟨π, l, hl0, hBm⟩ := disc_monomial hb hB
  obtain ⟨π', l', hl0', hCm⟩ := disc_monomial hc hC
  rw [discLabel_of_monomial hl0 hBm, discLabel_of_monomial hl0' hCm] at hl
  subst hl
  refine ⟨l / l', div_ne_zero hl0 hl0', ?_⟩
  ext m j
  rw [hBm, Matrix.smul_apply, hCm, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

end
end Paper60.Row45
