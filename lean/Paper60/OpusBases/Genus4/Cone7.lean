import Paper60.OpusBases.X81.Conic
import Paper60.OpusBases.X54.Dichotomy

/-! # The cone curve `y³ + 5t²y = t(7t⁴ − 1)` (Table 1, row 7)

Let `F` be a field over `ℂ`, `t ∈ F` transcendental and `y³ + 5t²y − t(7t⁴ − 1) = 0`.

* `X³ + 5t²X + t − 7t⁵` has no root in `ℂ(t)` (`no_root`): a root is a polynomial vanishing at
  `0`, and then `X | t − 7t⁵` forces `1 = 0` at `t = 0`. So `1, y, y²` are independent over
  `ℂ(t)` (`coeffs_eq_zero`).
* An automorphism acting on the coordinates `r₀ (1, t, t², y)` of the cone `r₀ r₂ = r₁²` fixes the
  vertex and acts on `t` by `t ↦ ct` with `c⁴ = 1` or by `t ↦ c/t` with `49 c⁴ = 1`
  (`action`); if it fixes `t` it fixes `y`. -/

namespace Paper60.OpusBases.Genus4

open Polynomial Paper60.OpusBases.X81 Paper60.OpusBases.X54
open scoped IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

local notation "ι" => algebraMap ℂ F

/-- `X³ + 5t²X + t − 7t⁵` has no root in `ℂ(t)`. -/
theorem no_root7 {t z : F} (ht : Transcendental ℂ t) (hz : z ∈ ℂ⟮t⟯) :
    z ^ 3 + 5 * t ^ 2 * z + (t - 7 * t ^ 5) ≠ 0 := by
  intro hy
  set e := RatFunc.algEquivOfTranscendental t ht
  obtain ⟨r, hr⟩ := e.surjective ⟨z, hz⟩
  have hzr : z = aeval t r.num / aeval t r.denom := by
    have := RatFunc.algEquivOfTranscendental_apply t ht r
    rw [hr] at this
    exact this
  have hD : aeval t r.denom ≠ 0 := by
    intro h0
    exact r.denom_ne_zero ((transcendental_iff.mp ht) _ h0)
  set n := r.num
  set d := r.denom
  have hpoly : n ^ 3 + C 5 * X ^ 2 * n * d ^ 2 + (X - C 7 * X ^ 5) * d ^ 3 = 0 := by
    apply (transcendental_iff.mp ht)
    rw [hzr] at hy
    field_simp at hy
    simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_ofNat]
    linear_combination hy
  -- the denominator is a unit
  have hcop : IsCoprime n d := RatFunc.isCoprime_num_denom r
  have hdvd : d ∣ n ^ 3 :=
    ⟨-(C 5 * X ^ 2 * n * d + (X - C 7 * X ^ 5) * d ^ 2), by linear_combination hpoly⟩
  have hdu : IsUnit d := (hcop.symm.pow_right (n := 3)).isUnit_of_dvd' dvd_rfl hdvd
  -- `n(0) = 0`
  have hn0 : n.eval 0 = 0 := by
    have := congrArg (Polynomial.eval 0) hpoly
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_sub, eval_zero] at this
    have h3 : n.eval 0 ^ 3 = 0 := by linear_combination this
    exact pow_eq_zero_iff (by norm_num) |>.mp h3
  obtain ⟨n₁, hn₁⟩ : X ∣ n := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact hn0)
  have hpoly' : X * (X ^ 2 * n₁ ^ 3 + C 5 * X ^ 2 * n₁ * d ^ 2 + (1 - C 7 * X ^ 4) * d ^ 3) = 0 := by
    rw [hn₁] at hpoly
    linear_combination hpoly
  have h2 := (mul_eq_zero.mp hpoly').resolve_left X_ne_zero
  have := congrArg (Polynomial.eval 0) h2
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_sub, eval_one, eval_zero] at this
  have hd0 : d.eval 0 ^ 3 = 0 := by linear_combination this
  obtain ⟨u, hu⟩ := Polynomial.isUnit_iff.mp hdu
  rw [← hu.2, eval_C] at hd0
  exact hu.1.ne_zero (pow_eq_zero_iff (by norm_num) |>.mp hd0)

variable {t y : F} (ht : Transcendental ℂ t) (hy : y ^ 3 + 5 * t ^ 2 * y - t * (7 * t ^ 4 - 1) = 0)
include ht hy

omit ht hy in
theorem mem5 (t : F) : 5 * t ^ 2 ∈ ℂ⟮t⟯ := by
  have := X81.aeval_mem (t := t) (C 5 * X ^ 2)
  simp only [map_mul, map_pow, aeval_C, aeval_X] at this
  rwa [map_ofNat] at this

omit ht hy in
theorem mem7 (t : F) : t - 7 * t ^ 5 ∈ ℂ⟮t⟯ := by
  have := X81.aeval_mem (t := t) (X - C 7 * X ^ 5)
  simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X] at this
  rwa [map_ofNat] at this

/-- The cubic over `ℂ(t)`. -/
private def cubic7 (t : F) : ℂ⟮t⟯[X] :=
  X ^ 3 + C ⟨5 * t ^ 2, mem5 t⟩ * X + C ⟨t - 7 * t ^ 5, mem7 t⟩

omit ht hy in
private theorem cubic7_monic (t : F) : (cubic7 t).Monic := by
  unfold cubic7
  monicity!

omit ht hy in
private theorem cubic7_natDegree (t : F) : (cubic7 t).natDegree = 3 := by
  unfold cubic7
  compute_degree!

omit hy in
private theorem cubic7_irreducible : Irreducible (cubic7 t) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubic7_natDegree]; decide
  · intro ρ hρ
    simp only [cubic7, IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hρ
    apply no_root7 ht ρ.2
    have := congrArg (fun w : ℂ⟮t⟯ ↦ (w : F)) hρ
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_pow,
      IntermediateField.coe_zero] at this
    linear_combination this

private theorem minpoly7 : minpoly ℂ⟮t⟯ y = cubic7 t := by
  refine (minpoly.eq_of_irreducible_of_monic (cubic7_irreducible ht) ?_ (cubic7_monic t)).symm
  simp only [cubic7, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change y ^ 3 + 5 * t ^ 2 * y + (t - 7 * t ^ 5) = 0
  linear_combination hy

/-- **`1, y, y²` are independent over `ℂ(t)`.** -/
theorem coeffs7 (P₀ P₁ P₂ : ℂ[X]) (h : aeval t P₀ + aeval t P₁ * y + aeval t P₂ * y ^ 2 = 0) :
    P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0 := by
  let p (P : ℂ[X]) : ℂ⟮t⟯ := ⟨aeval t P, X81.aeval_mem P⟩
  let q : ℂ⟮t⟯[X] := C (p P₂) * X ^ 2 + C (p P₁) * X + C (p P₀)
  have hq : aeval y q = 0 := by
    simp only [q, map_add, map_mul, map_pow, aeval_X, aeval_C]
    change ((aeval t P₂ : F) * y ^ 2 + aeval t P₁ * y + aeval t P₀) = 0
    linear_combination h
  have hq0 : q = 0 := by
    by_contra hne
    have hdvd := minpoly.dvd ℂ⟮t⟯ y hq
    rw [minpoly7 ht hy] at hdvd
    have hle := natDegree_le_of_dvd hdvd hne
    rw [cubic7_natDegree] at hle
    have : q.natDegree ≤ 2 := by
      simp only [q]
      compute_degree
    omega
  have hc (i : ℕ) := congrArg (fun r : ℂ⟮t⟯[X] ↦ r.coeff i) hq0
  have e0 := hc 0
  have e1 := hc 1
  have e2 := hc 2
  simp [q, coeff_X, coeff_X_pow, coeff_C] at e0 e1 e2
  have z (P : ℂ[X]) (hP : p P = 0) : P = 0 :=
    (transcendental_iff.mp ht) P (congrArg (fun w : ℂ⟮t⟯ ↦ (w : F)) hP)
  exact ⟨z _ e0, z _ e1, z _ e2⟩

theorem finrank7 (hgen : ℂ⟮t, y⟯ = ⊤) : Module.finrank ℂ⟮t⟯ F = 3 := by
  have hint : IsIntegral ℂ⟮t⟯ y := by
    refine ⟨cubic7 t, cubic7_monic t, ?_⟩
    rw [← aeval_def]
    simp only [cubic7, map_add, map_mul, map_pow, aeval_X, aeval_C]
    change y ^ 3 + 5 * t ^ 2 * y + (t - 7 * t ^ 5) = 0
    linear_combination hy
  have htop : ℂ⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℂ
    rw [IntermediateField.restrictScalars_top, IntermediateField.adjoin_adjoin_left]
    rw [show ({t} : Set F) ∪ {y} = {t, y} by ext; simp [or_comm]]
    exact hgen
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint,
    minpoly7 ht hy, cubic7_natDegree]


/-- Row `i` of `A` without its last entry, as a quadratic polynomial. -/
def rowPoly7 (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) : ℂ[X] := quadPoly ![A i 0, A i 1, A i 2]

omit ht hy in
theorem rowPoly7_coeff (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    (rowPoly7 A i).coeff 0 = A i 0 ∧ (rowPoly7 A i).coeff 1 = A i 1 ∧
      (rowPoly7 A i).coeff 2 = A i 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rowPoly7, quadPoly_coeff_zero]; rfl
  · rw [rowPoly7, quadPoly_coeff_one]; rfl
  · rw [rowPoly7, quadPoly_coeff_two]; rfl

/-- `λᵢ = aᵢ(t) + Aᵢ₃ y` with `aᵢ = Aᵢ₀ + Aᵢ₁ X + Aᵢ₂ X²`. -/
def lam7 (A : Matrix (Fin 4) (Fin 4) ℂ) (t y : F) (i : Fin 4) : F :=
  aeval t (rowPoly7 A i) + ι (A i 3) * y

/-- **The vertex is fixed**: `A₀₃ = A₁₃ = A₂₃ = 0`. -/
theorem vertex7 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.det ≠ 0)
    (hq : lam7 A t y 0 * lam7 A t y 2 = lam7 A t y 1 ^ 2) :
    A 0 3 = 0 ∧ A 1 3 = 0 ∧ A 2 3 = 0 ∧
      rowPoly7 A 0 * rowPoly7 A 2 = rowPoly7 A 1 ^ 2 := by
  set P₀ := rowPoly7 A 0 * rowPoly7 A 2 - rowPoly7 A 1 ^ 2
  set P₁ := C (A 2 3) * rowPoly7 A 0 + C (A 0 3) * rowPoly7 A 2 - C (2 * A 1 3) * rowPoly7 A 1
  set P₂ : ℂ[X] := C (A 0 3 * A 2 3 - A 1 3 ^ 2)
  have hexp : aeval t P₀ + aeval t P₁ * y + aeval t P₂ * y ^ 2 = 0 := by
    have e : lam7 A t y 0 * lam7 A t y 2 - lam7 A t y 1 ^ 2 =
        aeval t P₀ + aeval t P₁ * y + aeval t P₂ * y ^ 2 := by
      simp only [lam7, P₀, P₁, P₂, map_sub, map_mul, map_add, map_pow, aeval_C]
      simp only [map_ofNat]
      ring
    rw [← e, hq, sub_self]
  obtain ⟨h0, h1, h2⟩ := coeffs7 ht hy P₀ P₁ P₂ hexp
  have h2' : A 0 3 * A 2 3 - A 1 3 ^ 2 = 0 := C_eq_zero.mp h2
  have hc (j : ℕ) := congrArg (fun P : ℂ[X] ↦ P.coeff j) h1
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  simp only [P₁, coeff_sub, coeff_add, coeff_C_mul, (rowPoly7_coeff A _).1, (rowPoly7_coeff A _).2.1,
    (rowPoly7_coeff A _).2.2, coeff_zero] at c0 c1 c2
  set w : Fin 4 → ℂ := ![A 2 3, -(2 * A 1 3), A 0 3, 0]
  have hw : Matrix.vecMul w A = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply, zero_mul, add_zero]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]; linear_combination c0
    · simp only [Fin.mk_one, Fin.isValue]; linear_combination c1
    · simp only [Fin.reduceFinMk, Fin.isValue]; linear_combination c2
    · simp only [Fin.reduceFinMk, Fin.isValue]; linear_combination 2 * h2'
  have hw0 : w = 0 := by
    by_contra hne
    exact hA (Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hne, hw⟩)
  have e0 := congrFun hw0 0
  have e1 := congrFun hw0 1
  have e2 := congrFun hw0 2
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or] at e0 e1 e2
  exact ⟨e2, e1, e0, sub_eq_zero.mp h0⟩


set_option maxHeartbeats 2000000 in
/-- **The action on `t`.** An automorphism acting projectively on `(1, t, t², y)` acts on `t` by
`t ↦ ct` (`c⁴ = 1`) or `t ↦ c/t` (`49c⁴ = 1`), and fixes `y` if it fixes `t`. -/
theorem action7 (σ : F ≃ₐ[ℂ] F) (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.det ≠ 0)
    (h0 : lam7 A t y 0 ≠ 0)
    (hσt : σ t * lam7 A t y 0 = lam7 A t y 1) (hσy : σ y * lam7 A t y 0 = lam7 A t y 3)
    (hq : lam7 A t y 0 * lam7 A t y 2 = lam7 A t y 1 ^ 2)
    (hc : lam7 A t y 3 ^ 3 + 5 * lam7 A t y 1 ^ 2 * lam7 A t y 3 -
      lam7 A t y 1 * (7 * lam7 A t y 2 ^ 2 - lam7 A t y 0 ^ 2) = 0) :
    ((∃ c : ℂ, c ^ 4 = 1 ∧ σ t = ι c * t) ∨ (∃ c : ℂ, 49 * c ^ 4 = 1 ∧ σ t * t = ι c)) ∧
      (σ t = t → σ y = y) := by
  obtain ⟨a03, a13, a23, hconic⟩ := vertex7 ht hy A hA hq
  have hα : A 3 3 ≠ 0 := by
    intro h33
    apply hA
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨![0, 0, 0, 1], fun h ↦ by simpa using congrFun h 3, ?_⟩
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, mul_one, Pi.zero_apply]
    fin_cases i
    · exact a03
    · exact a13
    · exact a23
    · exact h33
  set N : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦ A (Fin.castSucc i) (Fin.castSucc j) with hNdef
  have hN : N.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hvN⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
    apply hA
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨![v 0, v 1, v 2, 0], ?_, ?_⟩
    · intro h
      apply hv
      funext i
      have := congrFun h (Fin.castSucc i)
      fin_cases i <;> simpa using this
    · funext j
      have e := congrFun hvN
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, hNdef,
        Pi.zero_apply] at e ⊢
      fin_cases j
      · simpa using e 0
      · simpa using e 1
      · simpa using e 2
      · simp [a03, a13, a23]
  have hrow0 : rowPoly7 A 0 = quadPoly (N 0) := by
    simp only [rowPoly7, hNdef]; congr 1; funext j; fin_cases j <;> rfl
  have hrow1 : rowPoly7 A 1 = quadPoly (N 1) := by
    simp only [rowPoly7, hNdef]; congr 1; funext j; fin_cases j <;> rfl
  have hrow2 : rowPoly7 A 2 = quadPoly (N 2) := by
    simp only [rowPoly7, hNdef]; congr 1; funext j; fin_cases j <;> rfl
  obtain ⟨κ, p₀, p₁, q₀, q₁, hκ, hδ, hp, hpq, hqq⟩ := conic_factor N hN (by
    rw [← hrow0, ← hrow1, ← hrow2]; exact hconic)
  set P : ℂ[X] := C p₀ + C p₁ * X with hPdef
  set Q : ℂ[X] := C q₀ + C q₁ * X with hQdef
  set α := A 3 3 with hαdef
  set R3 := rowPoly7 A 3 with hR3
  have hl0 : lam7 A t y 0 = ι κ * aeval t P ^ 2 := by
    simp only [lam7, a03, map_zero, zero_mul, add_zero, hrow0, hp]; simp
  have hl1 : lam7 A t y 1 = ι κ * (aeval t P * aeval t Q) := by
    simp only [lam7, a13, map_zero, zero_mul, add_zero, hrow1, hpq]; simp
  have hl2 : lam7 A t y 2 = ι κ * aeval t Q ^ 2 := by
    simp only [lam7, a23, map_zero, zero_mul, add_zero, hrow2, hqq]; simp
  have hl3 : lam7 A t y 3 = aeval t R3 + ι α * y := rfl
  -- the cubic splits
  set Q₂ := C (3 * α ^ 2) * R3
  set Q₁ := C (3 * α) * R3 ^ 2 - C (5 * α ^ 3) * X ^ 2 + C (5 * α * κ ^ 2) * P ^ 2 * Q ^ 2
  set Q₀ := R3 ^ 3 + C (α ^ 3) * (C 7 * X ^ 5 - X) + C (5 * κ ^ 2) * P ^ 2 * Q ^ 2 * R3 -
    C (κ ^ 3) * P * Q * (C 7 * Q ^ 4 - P ^ 4)
  have hexp : aeval t Q₀ + aeval t Q₁ * y + aeval t Q₂ * y ^ 2 = 0 := by
    rw [hl0, hl1, hl2, hl3] at hc
    simp only [Q₀, Q₁, Q₂, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_ofNat]
    linear_combination hc - (ι α) ^ 3 * hy
  obtain ⟨hQ0, hQ1, hQ2⟩ := coeffs7 ht hy Q₀ Q₁ Q₂ hexp
  have hR30 : R3 = 0 := by
    have h3α : (C (3 * α ^ 2) : ℂ[X]) ≠ 0 := C_ne_zero.mpr (by simp [hα])
    exact (mul_eq_zero.mp hQ2).resolve_left h3α
  have hsq : (C κ * P * Q - C α * X) * (C κ * P * Q + C α * X) = 0 := by
    have h5 : (C (5 * α) : ℂ[X]) * ((C κ * P * Q - C α * X) * (C κ * P * Q + C α * X)) = 0 := by
      have := hQ1
      simp only [Q₁, hR30] at this
      simp only [C_mul, C_pow, C_ofNat] at this ⊢
      linear_combination this
    exact (mul_eq_zero.mp h5).resolve_left (C_ne_zero.mpr (by simp [hα]))
  have hid : C (α ^ 3) * (C 7 * X ^ 5 - X) = C (κ ^ 3) * P * Q * (C 7 * Q ^ 4 - P ^ 4) := by
    have := hQ0
    simp only [Q₀, hR30] at this
    linear_combination this
  obtain ⟨e, he, hPQ⟩ : ∃ e : ℂ, (e = α ∨ e = -α) ∧ C κ * (P * Q) = C e * X := by
    rcases mul_eq_zero.mp hsq with h | h
    · exact ⟨α, Or.inl rfl, by linear_combination h⟩
    · exact ⟨-α, Or.inr rfl, by rw [C_neg]; linear_combination h⟩
  have cPQ := coeff_prodLin κ p₀ p₁ q₀ q₁
  have cX (n : ℕ) : (C κ * (P * Q)).coeff n = (C e * X).coeff n := by rw [hPQ]
  have c0 : κ * (p₀ * q₀) = 0 := by
    have := (cX 0).symm.trans cPQ.1
    simpa [coeff_C_mul_X] using this.symm
  have c1 : κ * (p₀ * q₁ + p₁ * q₀) = e := by
    have := (cX 1).symm.trans cPQ.2.1
    simpa [coeff_C_mul_X] using this.symm
  have c2 : κ * (p₁ * q₁) = 0 := by
    have := (cX 2).symm.trans cPQ.2.2
    simpa [coeff_C_mul_X] using this.symm
  have hpq0 : p₀ * q₀ = 0 := (mul_eq_zero.mp c0).resolve_left hκ
  have hpq1 : p₁ * q₁ = 0 := (mul_eq_zero.mp c2).resolve_left hκ
  have hP0 : aeval t P ≠ 0 := by
    intro h
    apply h0
    rw [hl0, h]; ring
  have htt : t ∉ Set.range (algebraMap ℂ F) := fun ⟨c, hc⟩ ↦ ht (hc ▸ isAlgebraic_algebraMap c)
  have ht0 : t ≠ 0 := fun h ↦ htt ⟨0, by rw [h, map_zero]⟩
  -- `σ t = Q(t)/P(t)`
  have hσtPQ : σ t * aeval t P = aeval t Q := by
    have hκ' : ι κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
    apply mul_left_cancel₀ (mul_ne_zero hκ' hP0)
    have := hσt
    rw [hl0, hl1] at this
    linear_combination this
  rcases mul_eq_zero.mp hpq0 with hp0 | hq0 <;> rcases mul_eq_zero.mp hpq1 with hp1 | hq1
  · exact absurd (by rw [hp0, hp1]; ring) hδ
  · -- `σ t = c/t`
    have hq0' : q₀ ≠ 0 := fun h ↦ hδ (by rw [hp0, h]; ring)
    have hp1' : p₁ ≠ 0 := fun h ↦ hδ (by rw [hp0, h]; ring)
    have hid' : C (α ^ 3 * 7 + κ ^ 3 * p₁ ^ 5 * q₀) * X ^ 5 +
        C (-α ^ 3 - 7 * κ ^ 3 * p₁ * q₀ ^ 5) * X = 0 := by
      rw [hPdef, hQdef, hp0, hq1] at hid
      simp only [C_0, zero_mul, zero_add, add_zero, C_mul, C_add, C_neg, C_pow, C_sub, C_ofNat]
        at hid ⊢
      linear_combination hid
    have k5 := congrArg (fun P : ℂ[X] ↦ P.coeff 5) hid'
    have k1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hid'
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_zero] at k5 k1
    norm_num at k5 k1
    refine ⟨Or.inr ⟨q₀ / p₁, ?_, ?_⟩, ?_⟩
    · have hk : κ ^ 3 * p₁ * q₀ * (p₁ ^ 4 - 49 * q₀ ^ 4) = 0 := by
        linear_combination k5 + 7 * k1
      have h4 := sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hκ) hp1') hq0'))
      field_simp
      linear_combination -h4
    · rw [map_div₀]
      have := hσtPQ
      rw [hPdef, hQdef, hp0, hq1] at this
      simp only [map_add, map_mul, aeval_C, map_zero, zero_add, zero_mul, add_zero,
        aeval_X] at this
      rw [eq_div_iff ((_root_.map_ne_zero _).mpr hp1')]
      linear_combination this
    · intro hs
      exfalso
      have := hσtPQ
      rw [hPdef, hQdef, hp0, hq1, hs] at this
      simp only [map_add, map_mul, aeval_C, map_zero, zero_add, zero_mul, add_zero,
        aeval_X] at this
      apply ht
      refine ⟨X ^ 2 - C (q₀ / p₁), X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
      simp only [map_sub, map_pow, aeval_X, aeval_C, map_div₀]
      rw [sub_eq_zero, eq_div_iff ((_root_.map_ne_zero _).mpr hp1')]
      linear_combination this
  · -- `σ t = c t`
    have hq1' : q₁ ≠ 0 := fun h ↦ hδ (by rw [hq0, h]; ring)
    have hp0' : p₀ ≠ 0 := fun h ↦ hδ (by rw [h, hq0]; ring)
    have hid' : C (α ^ 3 * 7 - 7 * κ ^ 3 * p₀ * q₁ ^ 5) * X ^ 5 +
        C (κ ^ 3 * p₀ ^ 5 * q₁ - α ^ 3) * X = 0 := by
      rw [hPdef, hQdef, hp1, hq0] at hid
      simp only [C_0, zero_mul, zero_add, add_zero, C_mul, C_add, C_neg, C_pow, C_sub, C_ofNat]
        at hid ⊢
      linear_combination hid
    have k5 := congrArg (fun P : ℂ[X] ↦ P.coeff 5) hid'
    have k1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hid'
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_zero] at k5 k1
    norm_num at k5 k1
    have hσct : σ t = ι (q₁ / p₀) * t := by
      have := hσtPQ
      rw [hPdef, hQdef, hp1, hq0] at this
      simp only [map_add, map_mul, aeval_C, map_zero, zero_add, zero_mul, add_zero,
        aeval_X] at this
      rw [map_div₀, div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero _).mpr hp0')]
      linear_combination this
    refine ⟨Or.inl ⟨q₁ / p₀, ?_, hσct⟩, ?_⟩
    · have hk : κ ^ 3 * p₀ * q₁ * (q₁ ^ 4 - p₀ ^ 4) = 0 := by
        linear_combination -k5 / 7 - k1
      have h4 := sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hκ) hp0') hq1'))
      field_simp
      linear_combination h4
    · intro hs
      -- `c = 1`
      have hc1 : q₁ = p₀ := by
        have h1 : (ι (q₁ / p₀) - 1) * t = 0 := by rw [sub_mul, ← hσct, hs]; ring
        have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right ht0)
        rw [← map_one (algebraMap ℂ F)] at h2
        have h3 := (algebraMap ℂ F).injective h2
        field_simp at h3
        exact h3
      rw [hc1] at c1 k1
      -- `κ p₀² = α`
      have he' : e = α := by
        rcases he with h | h
        · exact h
        · exfalso
          have h3 : (κ * p₀ ^ 2) ^ 3 = α ^ 3 := by linear_combination k1
          rw [show κ * p₀ ^ 2 = e by rw [hp1, hq0] at c1; linear_combination c1, h] at h3
          have : α ^ 3 = 0 := by linear_combination -h3 / 2
          exact hα (pow_eq_zero_iff (by norm_num) |>.mp this)
      have hkp : ι κ * ι p₀ ^ 2 = ι α := by
        rw [← map_pow, ← map_mul]
        congr 1
        rw [hp1, hq0] at c1
        linear_combination c1 + he'
      have hl0' : lam7 A t y 0 = ι α := by
        rw [hl0, ← hkp, hPdef, hp1]
        simp
      have := hσy
      rw [hl0', show lam7 A t y 3 = ι α * y by rw [hl3, hR30, map_zero, zero_add]] at this
      have hα' : ι α ≠ 0 := (_root_.map_ne_zero _).mpr hα
      exact mul_left_cancel₀ hα' (by linear_combination this)
  · exact absurd (by rw [hq0, hq1]; ring) hδ


omit ht hy in
/-- **At most eight automorphisms.** -/
theorem card_le_eight [Finite (F ≃ₐ[ℂ] F)] (ht : Transcendental ℂ t) (hgen : ℂ⟮t, y⟯ = ⊤)
    (hall : ∀ σ : F ≃ₐ[ℂ] F,
      ((∃ c : ℂ, c ^ 4 = 1 ∧ σ t = ι c * t) ∨ (∃ c : ℂ, 49 * c ^ 4 = 1 ∧ σ t * t = ι c)) ∧
        (σ t = t → σ y = y)) :
    Nat.card (F ≃ₐ[ℂ] F) ≤ 8 := by
  classical
  have ht0 : t ≠ 0 := fun h ↦ ht (by rw [h]; exact isAlgebraic_zero)
  set P₁ : ℂ[X] := X ^ 4 - 1
  set P₂ : ℂ[X] := C 49 * X ^ 4 - 1
  have hP₁ : P₁ ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [P₁] at this
  have hP₂ : P₂ ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [P₂] at this
  let S : Finset F := (P₁.roots.toFinset.image fun c ↦ ι c * t) ∪
    (P₂.roots.toFinset.image fun c ↦ ι c / t)
  have hmem (σ : F ≃ₐ[ℂ] F) : σ t ∈ S := by
    rcases (hall σ).1 with ⟨c, hc, hσ⟩ | ⟨c, hc, hσ⟩
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨c, ?_, hσ.symm⟩
      rw [Multiset.mem_toFinset, mem_roots hP₁]
      simp [P₁, hc]
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨c, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, mem_roots hP₂]
        simp [P₂, hc]
      · rw [div_eq_iff ht0, hσ]
  have hinj : Function.Injective fun σ : F ≃ₐ[ℂ] F ↦ σ t := by
    intro σ τ h
    simp only at h
    have hρt : (τ⁻¹ * σ) t = t := by
      rw [AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have hρy := (hall (τ⁻¹ * σ)).2 hρt
    have hρ : τ⁻¹ * σ = 1 := by
      let E : IntermediateField ℂ F :=
        (AlgHom.equalizer ((τ⁻¹ * σ : F ≃ₐ[ℂ] F) : F →ₐ[ℂ] F) (AlgHom.id ℂ F)).toIntermediateField
          fun x hx => by
            simp only [AlgHom.mem_equalizer, map_inv₀, AlgHom.id_apply] at hx ⊢
            rw [hx]
      have hE : ℂ⟮t, y⟯ ≤ E := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rcases hx with rfl | rfl
        · exact hρt
        · exact hρy
      rw [hgen] at hE
      apply AlgEquiv.ext
      intro x
      exact hE IntermediateField.mem_top
    calc σ = τ * (τ⁻¹ * σ) := by group
      _ = τ := by rw [hρ, mul_one]
  have : Fintype (F ≃ₐ[ℂ] F) := Fintype.ofFinite _
  calc Nat.card (F ≃ₐ[ℂ] F) = Fintype.card (F ≃ₐ[ℂ] F) := Nat.card_eq_fintype_card
    _ ≤ S.card := Fintype.card_le_of_injective (fun σ ↦ (⟨σ t, hmem σ⟩ : S))
        (fun σ τ h ↦ hinj (congrArg Subtype.val h)) |>.trans (by simp)
    _ ≤ (P₁.roots.toFinset.image fun c ↦ ι c * t).card +
        (P₂.roots.toFinset.image fun c ↦ ι c / t).card := Finset.card_union_le _ _
    _ ≤ P₁.roots.toFinset.card + P₂.roots.toFinset.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ P₁.natDegree + P₂.natDegree :=
        Nat.add_le_add ((Multiset.toFinset_card_le _).trans (card_roots' _))
          ((Multiset.toFinset_card_le _).trans (card_roots' _))
    _ ≤ 4 + 4 := by
        apply Nat.add_le_add
        · simp only [P₁]; compute_degree
        · simp only [P₂]; compute_degree
    _ = 8 := rfl

end

end Paper60.OpusBases.Genus4

#print axioms Paper60.OpusBases.Genus4.no_root7
#print axioms Paper60.OpusBases.Genus4.coeffs7
#print axioms Paper60.OpusBases.Genus4.vertex7
#print axioms Paper60.OpusBases.Genus4.action7
#print axioms Paper60.OpusBases.Genus4.card_le_eight
