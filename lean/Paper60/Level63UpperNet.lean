import Mathlib

/-!
The net of quadrics in Özman–Siksek, *Quadratic points on modular curves*,
Table 8.11. The matrix is twice the Gram matrix of the three quadrics.
-/

namespace Paper60.Level63.UpperNet

open Matrix

/-- Twice the Gram matrix of the combination of the three published quadrics. -/
def net {K : Type*} [CommRing K] (a b c : K) : Matrix (Fin 5) (Fin 5) K :=
  !![0, 0, a, b, c;
    0, -2*a, -b, -c, a;
    a, -b, -2*c, -a, -b;
    b, -c, -a, 0, 0;
    c, a, -b, 0, -2*a]

/-- The discriminant of the net over the rational coordinates. -/
theorem det_net {K : Type*} [CommRing K] (a b c : K) :
    (net a b c).det =
      -2 * (3*a*b + c^2) * (a+b+c) * (a^2-a*b-a*c+b^2-b*c+c^2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero,
    Matrix.submatrix_apply, net]
  norm_num [Fin.succAbove, Fin.predAbove]
  ring

/-- Columns for the three line factors and the remaining two-dimensional block.
The scalar `r` is a primitive cube root of unity. -/
def blockBasis (r : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![-1, r+1, -r, 1, 0;
    1, 1, 1, 0, -1;
    1, r, -r-1, 0, 0;
    1, -r-1, r, 1, 0;
    1, 1, 1, 0, 1]

/-- Block form of the net after the change of coordinates. -/
def blockNet (r a b c : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![-6*(a+b+c), 0, 0, 0, 0;
    0, -6*(a+r*b+(-r-1)*c), 0, 0, 0;
    0, 0, -6*(a+(-r-1)*b+r*c), 0, 0;
    0, 0, 0, 2*b, 2*c;
    0, 0, 0, 2*c, -6*a]

theorem net_to_blocks (r a b c : ℂ) (hr : r^2 = -r-1) :
    (blockBasis r).transpose * net a b c * blockBasis r = blockNet r a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockBasis, net, blockNet, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals
    ring_nf
    all_goals simp only [hr]
    all_goals ring

private def weights (r : ℂ) : Fin 5 → ℂ :=
  ![-12, -6*(1+r), 6*r, 2, -6]

private noncomputable def eigenvalues (r : ℂ) : Fin 5 → ℂ :=
  ![1/2, -r, r+1, 0, 1]

theorem det_blockBasis (r : ℂ) : (blockBasis r).det = 12 * (2*r + 1) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero,
    Matrix.submatrix_apply, blockBasis]
  norm_num [Fin.succAbove, Fin.predAbove]
  ring

private theorem root_ne_zero {r : ℂ} (hr : r^2 = -r-1) : r ≠ 0 := by
  intro h
  norm_num [h] at hr

private theorem root_ne_neg_one {r : ℂ} (hr : r^2 = -r-1) : r ≠ -1 := by
  intro h
  norm_num [h] at hr

private theorem root_ne_neg_half {r : ℂ} (hr : r^2 = -r-1) : r ≠ -(1/2 : ℂ) := by
  intro h
  norm_num [h] at hr

theorem isUnit_blockBasis {r : ℂ} (hr : r^2 = -r-1) : IsUnit (blockBasis r) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_blockBasis, isUnit_iff_ne_zero]
  refine mul_ne_zero (by norm_num) ?_
  intro h
  exact root_ne_neg_half hr (by linear_combination (1/2 : ℂ) * h)

private theorem weights_ne_zero {r : ℂ} (hr : r^2 = -r-1) (i : Fin 5) :
    weights r i ≠ 0 := by
  fin_cases i <;> simp [weights, root_ne_zero hr, add_eq_zero_iff_eq_neg]
  intro he
  exact root_ne_neg_one hr (by linear_combination he)

private theorem eigenvalues_injective {r : ℂ} (hr : r^2 = -r-1) :
    Function.Injective (eigenvalues r) := by
  intro i j h
  by_contra hn
  have h0 := root_ne_zero hr
  have h1 := root_ne_neg_one hr
  have h2 := root_ne_neg_half hr
  fin_cases i <;> fin_cases j <;> norm_num [eigenvalues] at h
  all_goals
    first
    | exact hn rfl
    | (apply h0; linear_combination h)
    | (apply h0; linear_combination -h)
    | (apply h1; linear_combination h)
    | (apply h1; linear_combination -h)
    | (apply h2; linear_combination h)
    | (apply h2; linear_combination -h)
    | (apply h2; linear_combination (1/2 : ℂ) * h)
    | (apply h2; linear_combination (-1/2 : ℂ) * h)

private theorem blockNet_base (r : ℂ) : blockNet r 1 1 0 = diagonal (weights r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [blockNet, weights, diagonal]

private theorem blockNet_second (r : ℂ) (hr : r^2 = -r-1) :
    blockNet r 1 0 0 = diagonal (weights r) * diagonal (eigenvalues r) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [blockNet, weights, eigenvalues, diagonal]
  all_goals
    ring_nf
    all_goals simp only [hr]
    all_goals ring

/-- With the common scalar normalized to fix the first axis, the isometries of the
three quadrics represent the kernel of the projective action on this net. -/
def BasedNetIsometry (r : ℂ) :=
  {U : (Matrix (Fin 5) (Fin 5) ℂ)ˣ // (U : Matrix (Fin 5) (Fin 5) ℂ) 0 0 = 1 ∧
    ∀ a b c : ℂ,
      (U : Matrix (Fin 5) (Fin 5) ℂ).transpose * blockNet r a b c * U = blockNet r a b c}

private theorem off_diagonal_zero {r : ℂ} (hr : r^2 = -r-1)
    (U : BasedNetIsometry r) (i j : Fin 5) (hij : i ≠ j) :
    (U.val : Matrix (Fin 5) (Fin 5) ℂ) i j = 0 := by
  let A : Matrix (Fin 5) (Fin 5) ℂ := U.val
  let D := diagonal (weights r)
  let E := diagonal (eigenvalues r)
  have hD : A.transpose * D * A = D := by
    simpa only [blockNet_base] using U.property.2 1 1 0
  have hE : A.transpose * (D * E) * A = D * E := by
    simpa only [blockNet_second r hr] using U.property.2 1 0 0
  have hWeighted : D * (A * E) = D * (E * A) := by
    have hu : IsUnit A.transpose := (Matrix.isUnit_transpose A).mpr U.val.isUnit
    apply hu.mul_left_cancel
    calc
      A.transpose * (D * (A * E)) = D * E := by rw [← mul_assoc, ← mul_assoc, hD]
      _ = A.transpose * (D * (E * A)) := by rw [← mul_assoc D E A, ← mul_assoc, hE]
  have hentry := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ => M i j) hWeighted
  simp only [D, E, Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
  have h := mul_left_cancel₀ (weights_ne_zero hr i) hentry
  by_contra hA
  have he : eigenvalues r j = eigenvalues r i := by
    apply mul_right_cancel₀ (show A i j ≠ 0 from hA)
    simpa only [mul_comm (eigenvalues r j) (A i j)] using h
  exact hij ((eigenvalues_injective hr he).symm)

theorem isometry_diagonal {r : ℂ} (hr : r^2 = -r-1) (U : BasedNetIsometry r) :
    (U.val : Matrix (Fin 5) (Fin 5) ℂ) =
      diagonal (fun i => (U.val : Matrix (Fin 5) (Fin 5) ℂ) i i) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h, off_diagonal_zero hr U i j h]

theorem diag_sign {r : ℂ} (hr : r^2 = -r-1)
    (U : BasedNetIsometry r) (i : Fin 5) :
    (U.val : Matrix (Fin 5) (Fin 5) ℂ) i i = 1 ∨
      (U.val : Matrix (Fin 5) (Fin 5) ℂ) i i = -1 := by
  let d (j : Fin 5) := (U.val : Matrix (Fin 5) (Fin 5) ℂ) j j
  have h : (diagonal d).transpose * diagonal (weights r) * diagonal d =
      diagonal (weights r) := by
    have hi := U.property.2 1 1 0
    rw [blockNet_base, isometry_diagonal hr U] at hi
    exact hi
  have e := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ => M i i) h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.transpose_apply] at e
  apply sq_eq_one_iff.mp
  apply mul_left_cancel₀ (weights_ne_zero hr i)
  linear_combination e

private theorem last_signs_eq {r : ℂ} (hr : r^2 = -r-1) (U : BasedNetIsometry r) :
    (U.val : Matrix (Fin 5) (Fin 5) ℂ) 3 3 =
      (U.val : Matrix (Fin 5) (Fin 5) ℂ) 4 4 := by
  let d (j : Fin 5) := (U.val : Matrix (Fin 5) (Fin 5) ℂ) j j
  have h : (diagonal d).transpose * blockNet r 0 0 1 * diagonal d = blockNet r 0 0 1 := by
    have hi := U.property.2 0 0 1
    rw [isometry_diagonal hr U] at hi
    exact hi
  have ht : (diagonal d).transpose = diagonal d := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, eq_comm, h]
  rw [ht] at h
  have e := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ => M 3 4) h
  have e' : d 3 * 2 * d 4 = 2 := by
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, blockNet] using e
  rcases diag_sign hr U 3 with h3 | h3 <;> rcases diag_sign hr U 4 with h4 | h4
  all_goals
    change d 3 = _ at h3
    change d 4 = _ at h4
    first | exact h3.trans h4.symm | norm_num [h3, h4] at e'

private def signIndex (i : Fin 3) : Fin 5 := ⟨i.val + 1, by omega⟩

private theorem exists_basedNetIsometry_injection {r : ℂ} (hr : r^2 = -r-1) :
    ∃ f : BasedNetIsometry r → (Fin 3 → Bool), Function.Injective f := by
  classical
  let code (U : BasedNetIsometry r) (i : Fin 3) : Bool :=
    decide ((U.val : Matrix (Fin 5) (Fin 5) ℂ) (signIndex i) (signIndex i) = 1)
  have hInj : Function.Injective code := by
    intro U V he
    apply Subtype.ext
    apply Units.ext
    rw [isometry_diagonal hr U, isometry_diagonal hr V]
    congr 1
    funext j
    have hd (i : Fin 3) :
        (U.val : Matrix (Fin 5) (Fin 5) ℂ) (signIndex i) (signIndex i) =
          (V.val : Matrix (Fin 5) (Fin 5) ℂ) (signIndex i) (signIndex i) := by
      have h := congrFun he i
      unfold code at h
      rcases diag_sign hr U (signIndex i) with hu | hu <;>
        rcases diag_sign hr V (signIndex i) with hv | hv
      all_goals first | exact hu.trans hv.symm | norm_num [hu, hv] at h
    fin_cases j
    · exact U.property.1.trans V.property.1.symm
    · exact hd 0
    · exact hd 1
    · exact hd 2
    · change (U.val : Matrix (Fin 5) (Fin 5) ℂ) 4 4 =
        (V.val : Matrix (Fin 5) (Fin 5) ℂ) 4 4
      exact (last_signs_eq hr U).symm.trans ((hd 2).trans (last_signs_eq hr V))
  exact ⟨code, hInj⟩

/-- The normalized kernel has at most eight elements, one choice of sign per
unfixed one-dimensional block and one joint sign for the two-dimensional block. -/
theorem basedNetIsometry_card_le {r : ℂ} (hr : r^2 = -r-1) :
    Nat.card (BasedNetIsometry r) ≤ 8 := by
  obtain ⟨f, hf⟩ := exists_basedNetIsometry_injection hr
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hf

private def sign (b : Bool) : ℂ := if b then 1 else -1

private theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

private theorem sign_injective : Function.Injective sign := by
  intro b c h
  cases b <;> cases c <;> first | rfl | norm_num [sign] at h

private def signVector (b : Fin 3 → Bool) : Fin 5 → ℂ :=
  ![1, sign (b 0), sign (b 1), sign (b 2), sign (b 2)]

private theorem signVector_sq (b : Fin 3 → Bool) (i : Fin 5) : signVector b i ^ 2 = 1 := by
  fin_cases i <;> simp [signVector, sign_sq]

private def isometryOfSigns (r : ℂ) (b : Fin 3 → Bool) : BasedNetIsometry r := by
  let d := signVector b
  let A := diagonal d
  have ha : A * A = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact (pow_two (d i)).symm.trans (signVector_sq b i)
  refine ⟨⟨A, A, ha, ha⟩, ?_, ?_⟩
  · simp [A, d, signVector]
  · intro a b' c
    change A.transpose * blockNet r a b' c * A = blockNet r a b' c
    have ht : A.transpose = A := by
      ext i j
      by_cases h : i = j <;> simp [A, Matrix.diagonal, eq_comm, h]
    rw [ht]
    ext i j
    simp only [A, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : i = j
    · subst j
      calc
        d i * blockNet r a b' c i i * d i = d i ^ 2 * blockNet r a b' c i i := by ring
        _ = _ := by rw [signVector_sq b i, one_mul]
    · have hblock (x : ℂ) : sign (b 2) * x * sign (b 2) = x := by
        calc
          _ = sign (b 2)^2 * x := by ring
          _ = x := by rw [sign_sq, one_mul]
      fin_cases i <;> fin_cases j <;>
        first | exact (h rfl).elim | norm_num [d, signVector, blockNet, hblock]

/-- All eight normalized sign choices occur. -/
theorem basedNetIsometry_card {r : ℂ} (hr : r^2 = -r-1) :
    Nat.card (BasedNetIsometry r) = 8 := by
  apply le_antisymm (basedNetIsometry_card_le hr)
  have hI : Function.Injective (isometryOfSigns r) := by
    intro b c h
    funext i
    have he := congrArg (fun U : BasedNetIsometry r =>
      (U.val : Matrix (Fin 5) (Fin 5) ℂ) (signIndex i) (signIndex i)) h
    change diagonal (signVector b) (signIndex i) (signIndex i) =
      diagonal (signVector c) (signIndex i) (signIndex i) at he
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at he
    fin_cases i <;> apply sign_injective <;> exact he
  obtain ⟨f, hf⟩ := exists_basedNetIsometry_injection hr
  let _ : Finite (BasedNetIsometry r) := Finite.of_injective f hf
  have hl := Nat.card_le_card_of_injective (isometryOfSigns r) hI
  simpa [Nat.card_eq_fintype_card] using hl

/-- The nonsingular conic factor of the discriminant in the three line coordinates. -/
def lineConic (r a b c : ℂ) : ℂ :=
  4*a^2 - r*a*b + (r+1)*a*c - 4*(r+1)*b^2 - b*c + 4*r*c^2

theorem conic_change_coordinates (r a b c : ℂ) (hr : r^2 = -r-1) :
    3*(a+b+c)*(a+(-r-1)*b+r*c) + (a+r*b+(-r-1)*c)^2 = lineConic r a b c := by
  unfold lineConic
  ring_nf
  simp only [hr]
  ring

/-- A projective transformation fixing each discriminant line and preserving
the conic acts by a scalar in the independent line coordinates. -/
theorem conic_diagonal_scalar {r d e f m : ℂ} (hr : r^2 = -r-1)
    (hd : d ≠ 0) (hf : f ≠ 0)
    (h : ∀ a b c, lineConic r (d*a) (e*b) (f*c) = m * lineConic r a b c) :
    d = e ∧ e = f := by
  have ha := h 1 0 0
  have hb := h 0 1 0
  have hc := h 0 0 1
  have hab := h 1 1 0
  have hac := h 1 0 1
  have hbc := h 0 1 1
  simp [lineConic] at ha hb hc hab hac hbc
  have hde : d*e = m := by
    apply mul_left_cancel₀ (root_ne_zero hr)
    linear_combination ha - hb - hab
  have hdf : d*f = m := by
    have hr1 : r+1 ≠ 0 := by
      intro heq
      exact root_ne_neg_one hr (by linear_combination heq)
    apply mul_left_cancel₀ hr1
    linear_combination hac - ha - hc
  have hef : e*f = m := by
    linear_combination -hb + hc - hbc
  exact ⟨mul_right_cancel₀ hf (hdf.trans hef.symm), mul_left_cancel₀ hd (hde.trans hdf.symm)⟩

/-- The block net after rescaling the second and third axes to symmetric line coordinates. -/
def symmetricNet (r a b c : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![-6*(a+b+c), 0, 0, 0, 0;
    0, -6*(r*a+(-r-1)*b+c), 0, 0, 0;
    0, 0, -6*((-r-1)*a+r*b+c), 0, 0;
    0, 0, 0, 2*b, 2*c;
    0, 0, 0, 2*c, -6*a]

/-- The basis with the second and third columns rescaled by the two cube roots. -/
def symmetricBasis (r : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  blockBasis r * diagonal (![1,-r-1,r,1,1] : Fin 5 → ℂ)

theorem net_to_symmetric_blocks (r a b c : ℂ) (hr : r^2 = -r-1) :
    (symmetricBasis r).transpose * net a b c * symmetricBasis r = symmetricNet r a b c := by
  have hr3 : r ^ 3 = 1 := by rw [pow_succ, hr]; linear_combination -hr
  let d : Fin 5 → ℂ := ![1,-r-1,r,1,1]
  have ht : (diagonal d).transpose = diagonal d := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, eq_comm, h]
  change (blockBasis r * diagonal d).transpose * net a b c * (blockBasis r * diagonal d) =
    symmetricNet r a b c
  rw [Matrix.transpose_mul, ht,
    ← mul_assoc (diagonal d * (blockBasis r).transpose * net a b c) (blockBasis r) (diagonal d)]
  simp only [mul_assoc]
  have h : (blockBasis r).transpose * (net a b c * blockBasis r) = blockNet r a b c := by
    rw [← mul_assoc, net_to_blocks r a b c hr]
  rw [← mul_assoc (net a b c) (blockBasis r) (diagonal d),
    ← mul_assoc (blockBasis r).transpose (net a b c * blockBasis r) (diagonal d), h]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [d, blockNet, symmetricNet]
  all_goals ring_nf <;> simp only [hr3, hr] <;> ring

/-- An explicit lift of the cycle of the three discriminant lines. -/
def lineCycle (r : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0,0,1,0,0;
    1,0,0,0,0;
    0,1,0,0,0;
    0,0,0,r,0;
    0,0,0,0,-r-1]

/-- An explicit lift of the transposition of the last two discriminant lines. -/
noncomputable def lineSwap (r : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1,0,0,0,0;
    0,0,1,0,0;
    0,1,0,0,0;
    0,0,0,0,2*r+1;
    0,0,0,-(2*r+1)/3,0]

private theorem root_cube {r : ℂ} (hr : r^2 = -r-1) : r^3 = 1 := by
  rw [pow_succ, hr]
  linear_combination -hr

theorem lineCycle_acts (r a b c : ℂ) (hr : r^2 = -r-1) :
    (lineCycle r).transpose * symmetricNet r a b c * lineCycle r =
      symmetricNet r (r*a) ((-r-1)*b) c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lineCycle, symmetricNet, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring_nf <;> simp only [root_cube hr, hr] <;> ring

theorem lineSwap_acts (r a b c : ℂ) (hr : r^2 = -r-1) :
    (lineSwap r).transpose * symmetricNet r a b c * lineSwap r = symmetricNet r b a c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lineSwap, symmetricNet, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring_nf <;> simp only [hr] <;> ring

theorem lineCycle_cube (r : ℂ) (hr : r^2 = -r-1) : lineCycle r ^ 3 = 1 := by
  simp only [pow_succ, pow_zero, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lineCycle, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring_nf <;> simp only [root_cube hr, hr] <;> ring

theorem lineSwap_sq (r : ℂ) (hr : r^2 = -r-1) : lineSwap r ^ 2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lineSwap, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring_nf <;> simp only [hr] <;> ring

theorem lineSwap_cycle_swap (r : ℂ) (hr : r^2 = -r-1) :
    lineSwap r * lineCycle r * lineSwap r = lineCycle r ^ 2 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lineSwap, lineCycle, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring_nf <;> simp only [root_cube hr, hr] <;> ring

end Paper60.Level63.UpperNet
