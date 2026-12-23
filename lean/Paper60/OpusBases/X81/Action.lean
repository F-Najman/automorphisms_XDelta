import Paper60.OpusBases.X81.Model
import Paper60.OpusBases.X81.Conic
import Paper60.OpusBases.X81.Count
import Paper60.Row30.Canonical

/-! # Every automorphism of X₀(81) acts on `t` by a Möbius map permuting the branch points

An automorphism `σ` acts on the canonical coordinates by an invertible matrix `A`:
`∑ⱼ Aᵢⱼ rⱼ = k σ(rᵢ)` (`Row30.canonical_action_of_card_eq_genus`). Writing `r = r₀ (1, t, t², y)`,
put `λᵢ = aᵢ(t) + Aᵢ₃ y` with `aᵢ = Aᵢ₀ + Aᵢ₁ X + Aᵢ₂ X²`, so `σ(rᵢ) = λᵢ r₀ / k`.

* The cone gives `λ₀ λ₂ = λ₁²`. Since `1, y, y²` are independent over `ℂ(t)` (`coeffs_eq_zero`),
  this splits into `a₀ a₂ = a₁²` and two conditions which say that `A` fixes the vertex:
  `A₀₃ = A₁₃ = A₂₃ = 0` (`vertex`).
* The conic lemma gives `(a₀, a₁, a₂) = κ (p², p q, q²)` with `p, q` linear and independent, so
  `σ(t) = λ₁/λ₀ = q(t)/p(t)` is a Möbius transformation.
* The cubic gives `λ₃³ = λ₂³ + 9λ₁³ + 27λ₀³`, which splits into `a₃ = 0` and
  `α³ g = κ³ (q⁶ + 9 p³ q³ + 27 p⁶)`: the Möbius map pulls `g` back to a multiple of itself, so it
  permutes the roots of `g` (`exists_mobius`). -/

namespace Paper60.OpusBases.X81

open TauCeti TauCeti.RiemannSurface Polynomial Paper60.OpusFour.Mobius
open X13ModelWork.SexticExtension (ratFuncEmb ratFuncEmb_algebraMap)
open scoped IntermediateField

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- Row `i` of `A` without its `Y` entry, as a quadratic polynomial. -/
def rowPoly (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) : ℂ[X] := quadPoly ![A i 0, A i 1, A i 2]

/-- `λᵢ = aᵢ(t) + Aᵢ₃ y`. -/
def lam (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) : L81 :=
  aeval t (rowPoly A i) + algebraMap ℂ L81 (A i 3) * yy

theorem aeval_rowPoly (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    aeval t (rowPoly A i) = algebraMap ℂ L81 (A i 0) + algebraMap ℂ L81 (A i 1) * t +
      algebraMap ℂ L81 (A i 2) * t ^ 2 := by
  simp [rowPoly, quadPoly]

theorem sum_eq_lam (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    ∑ j, A i j • r j = lam A i * r 0 := by
  rw [Fin.sum_univ_four, r_eq_one, r_eq_two, r_eq_three, lam, aeval_rowPoly]
  simp only [Algebra.smul_def, Fin.isValue]
  ring

theorem rowPoly_coeff (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    (rowPoly A i).coeff 0 = A i 0 ∧ (rowPoly A i).coeff 1 = A i 1 ∧
      (rowPoly A i).coeff 2 = A i 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rowPoly, quadPoly_coeff_zero]; rfl
  · rw [rowPoly, quadPoly_coeff_one]; rfl
  · rw [rowPoly, quadPoly_coeff_two]; rfl

/-- **The vertex is fixed**: `A₀₃ = A₁₃ = A₂₃ = 0`. -/
theorem vertex (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.det ≠ 0)
    (hq : lam A 0 * lam A 2 = lam A 1 ^ 2) :
    A 0 3 = 0 ∧ A 1 3 = 0 ∧ A 2 3 = 0 ∧
      rowPoly A 0 * rowPoly A 2 = rowPoly A 1 ^ 2 := by
  set P₀ := rowPoly A 0 * rowPoly A 2 - rowPoly A 1 ^ 2
  set P₁ := C (A 2 3) * rowPoly A 0 + C (A 0 3) * rowPoly A 2 - C (2 * A 1 3) * rowPoly A 1
  set P₂ : ℂ[X] := C (A 0 3 * A 2 3 - A 1 3 ^ 2)
  have hexp : aeval t P₀ + aeval t P₁ * yy + aeval t P₂ * yy ^ 2 = 0 := by
    have e : lam A 0 * lam A 2 - lam A 1 ^ 2 = aeval t P₀ + aeval t P₁ * yy + aeval t P₂ * yy ^ 2 := by
      simp only [lam, P₀, P₁, P₂, map_sub, map_mul, map_add, map_pow, aeval_C]
      simp only [map_ofNat]
      ring
    rw [← e, hq, sub_self]
  obtain ⟨h0, h1, h2⟩ := coeffs_eq_zero transcendental_t model_y P₀ P₁ P₂ hexp
  have h2' : A 0 3 * A 2 3 - A 1 3 ^ 2 = 0 := C_eq_zero.mp h2
  have hc (j : ℕ) := congrArg (fun P : ℂ[X] ↦ P.coeff j) h1
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  simp only [P₁, coeff_sub, coeff_add, coeff_C_mul, (rowPoly_coeff A _).1, (rowPoly_coeff A _).2.1,
    (rowPoly_coeff A _).2.2, coeff_zero] at c0 c1 c2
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


theorem eval_gC (z : ℂ) : gC.eval z = z ^ 6 + 9 * z ^ 3 + 27 := by
  simp [gC, sexZ]

set_option maxHeartbeats 1000000 in
/-- **Every automorphism acts on `t` by a Möbius map permuting the roots of `g`.** -/
theorem exists_mobius (σ : L81 ≃ₐ[ℂ] L81) (R : List ℂ) (hR : ∀ z, gC.IsRoot z ↔ z ∈ R) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      σ t = ratFuncEmb t transcendental_t (RatFunc.mobiusOf a b c d) ∧
      (∀ z ∈ R, c * z + d ≠ 0) ∧ (∀ z ∈ R, mob a b c d z ∈ R) := by
  obtain ⟨A, k, hA, hk, hact⟩ := Row30.canonical_action_of_card_eq_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by simp [genus_field]) poles (by rw [poles_degree, genus_field]; norm_num) r r_mem
    r_independent σ
  have hσr (i : Fin 4) : k * σ (r i) = lam A i * r 0 := by rw [← hact i, sum_eq_lam]
  have h0 := r_zero_ne
  -- the cone
  have hq : lam A 0 * lam A 2 = lam A 1 ^ 2 := by
    have h := congrArg σ r_quad
    rw [map_mul, map_pow] at h
    have h2 : (k * σ (r 0)) * (k * σ (r 2)) = (k * σ (r 1)) ^ 2 := by
      linear_combination k ^ 2 * h
    rw [hσr, hσr, hσr] at h2
    have h3 : (lam A 0 * lam A 2 - lam A 1 ^ 2) * r 0 ^ 2 = 0 := by linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 h0))
  obtain ⟨a03, a13, a23, hconic⟩ := vertex A hA hq
  -- the cubic
  have hc : lam A 3 ^ 3 = lam A 2 ^ 3 + 9 * lam A 1 ^ 3 + 27 * lam A 0 ^ 3 := by
    have h := congrArg σ r_cubic
    simp only [map_add, map_mul, map_pow, map_ofNat] at h
    have h2 : (k * σ (r 3)) ^ 3 =
        (k * σ (r 2)) ^ 3 + 9 * (k * σ (r 1)) ^ 3 + 27 * (k * σ (r 0)) ^ 3 := by
      linear_combination k ^ 3 * h
    rw [hσr, hσr, hσr, hσr] at h2
    have h3 : (lam A 3 ^ 3 - (lam A 2 ^ 3 + 9 * lam A 1 ^ 3 + 27 * lam A 0 ^ 3)) * r 0 ^ 3 = 0 := by
      linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (pow_ne_zero 3 h0))
  -- the corner entry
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
  -- the 3 × 3 block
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
  have hrow0 : rowPoly A 0 = quadPoly (N 0) := by
    simp only [rowPoly, hNdef]; congr 1; funext j; fin_cases j <;> rfl
  have hrow1 : rowPoly A 1 = quadPoly (N 1) := by
    simp only [rowPoly, hNdef]; congr 1; funext j; fin_cases j <;> rfl
  have hrow2 : rowPoly A 2 = quadPoly (N 2) := by
    simp only [rowPoly, hNdef]; congr 1; funext j; fin_cases j <;> rfl
  obtain ⟨κ, p₀, p₁, q₀, q₁, hκ, hδ, hp, hpq, hqq⟩ := conic_factor N hN (by
    rw [← hrow0, ← hrow1, ← hrow2]; exact hconic)
  set p : ℂ[X] := C p₀ + C p₁ * X with hpdef
  set q : ℂ[X] := C q₀ + C q₁ * X with hqdef
  -- the cubic splits
  set α := A 3 3
  have hl0 : lam A 0 = aeval t (rowPoly A 0) := by simp [lam, a03]
  have hl1 : lam A 1 = aeval t (rowPoly A 1) := by simp [lam, a13]
  have hl2 : lam A 2 = aeval t (rowPoly A 2) := by simp [lam, a23]
  set Q₀ := rowPoly A 3 ^ 3 + C (α ^ 3) * gC -
    (rowPoly A 2 ^ 3 + 9 * rowPoly A 1 ^ 3 + 27 * rowPoly A 0 ^ 3)
  set Q₁ := C (3 * α) * rowPoly A 3 ^ 2
  set Q₂ := C (3 * α ^ 2) * rowPoly A 3
  have hexp : aeval t Q₀ + aeval t Q₁ * yy + aeval t Q₂ * yy ^ 2 = 0 := by
    have e : lam A 3 ^ 3 - (lam A 2 ^ 3 + 9 * lam A 1 ^ 3 + 27 * lam A 0 ^ 3) =
        aeval t Q₀ + aeval t Q₁ * yy + aeval t Q₂ * yy ^ 2 := by
      rw [hl0, hl1, hl2]
      simp only [lam, Q₀, Q₁, Q₂, map_sub, map_mul, map_add, map_pow, aeval_C, map_ofNat]
      linear_combination (algebraMap ℂ L81 α) ^ 3 * model_y
    rw [← e, hc, sub_self]
  obtain ⟨hQ0, -, hQ2⟩ := coeffs_eq_zero transcendental_t model_y Q₀ Q₁ Q₂ hexp
  have h3row : rowPoly A 3 = 0 := by
    have h3α : (C (3 * α ^ 2) : ℂ[X]) ≠ 0 := C_ne_zero.mpr (by simp [hα])
    exact (mul_eq_zero.mp hQ2).resolve_left h3α
  have hg : C (α ^ 3) * gC = C κ ^ 3 * (q ^ 6 + 9 * p ^ 3 * q ^ 3 + 27 * p ^ 6) := by
    have e : C (α ^ 3) * gC = rowPoly A 2 ^ 3 + 9 * rowPoly A 1 ^ 3 + 27 * rowPoly A 0 ^ 3 := by
      have := hQ0
      simp only [Q₀, h3row, zero_pow (by norm_num : 3 ≠ 0), zero_add] at this
      exact sub_eq_zero.mp this
    rw [e, hrow0, hrow1, hrow2, hp, hpq, hqq]
    ring
  -- `σ t = q(t)/p(t)`
  have hp0 : p ≠ 0 := by
    intro e
    have c0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) e
    have c1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) e
    simp [hpdef] at c0 c1
    exact hδ (by rw [c0, c1]; ring)
  have hpt : aeval t p ≠ 0 := fun e ↦ hp0 ((transcendental_iff.mp transcendental_t) p e)
  have hσt : σ t = aeval t q / aeval t p := by
    have hl0' : lam A 0 = algebraMap ℂ L81 κ * aeval t p ^ 2 := by
      rw [hl0, hrow0, hp]; simp
    have hl1' : lam A 1 = algebraMap ℂ L81 κ * (aeval t p * aeval t q) := by
      rw [hl1, hrow1, hpq]; simp
    have hκ' : algebraMap ℂ L81 κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
    have e0 := hσr 0
    have e1 := hσr 1
    rw [show σ t = σ (r 1) / σ (r 0) from by rw [t, map_div₀]]
    have hs0 : σ (r 0) = lam A 0 * r 0 / k := by rw [← e0]; field_simp
    have hs1 : σ (r 1) = lam A 1 * r 0 / k := by rw [← e1]; field_simp
    rw [hs0, hs1, hl0', hl1']
    field_simp
  refine ⟨q₁, q₀, p₁, p₀, fun h ↦ hδ (by linear_combination h), ?_, ?_, ?_⟩
  · rw [hσt, Branch.mobiusOf_eq_div, map_div₀, ratFuncEmb_algebraMap, ratFuncEmb_algebraMap]
    rw [show C q₁ * X + C q₀ = q by rw [hqdef]; ring, show C p₁ * X + C p₀ = p by rw [hpdef]; ring]
  · intro z hz
    have hroot := (hR z).mpr hz
    have hev := congrArg (Polynomial.eval z) hg
    simp only [eval_mul, eval_C, hroot.eq_zero, mul_zero, eval_add, eval_pow, hpdef, hqdef,
      eval_X, eval_ofNat] at hev
    intro hP
    have hP' : p₀ + p₁ * z = 0 := by linear_combination hP
    have hQ6 : (q₀ + q₁ * z) ^ 6 = 0 := by
      have h6 : κ ^ 3 * ((q₀ + q₁ * z) ^ 6 + 9 * (p₀ + p₁ * z) ^ 3 * (q₀ + q₁ * z) ^ 3 +
          27 * (p₀ + p₁ * z) ^ 6) = 0 := by linear_combination -hev
      rw [hP'] at h6
      simpa [hκ] using h6
    have hQ : q₀ + q₁ * z = 0 := pow_eq_zero_iff (by norm_num) |>.mp hQ6
    exact hδ (by linear_combination q₁ * hP' - p₁ * hQ)
  · intro z hz
    have hroot := (hR z).mpr hz
    have hev := congrArg (Polynomial.eval z) hg
    simp only [eval_mul, eval_C, hroot.eq_zero, mul_zero, eval_add, eval_pow, hpdef, hqdef,
      eval_X, eval_ofNat] at hev
    have hP : p₁ * z + p₀ ≠ 0 := by
      intro hP
      have hP' : p₀ + p₁ * z = 0 := by linear_combination hP
      have h6 : κ ^ 3 * ((q₀ + q₁ * z) ^ 6 + 9 * (p₀ + p₁ * z) ^ 3 * (q₀ + q₁ * z) ^ 3 +
          27 * (p₀ + p₁ * z) ^ 6) = 0 := by linear_combination -hev
      rw [hP'] at h6
      have hQ : q₀ + q₁ * z = 0 :=
        pow_eq_zero_iff (n := 6) (by norm_num) |>.mp (by simpa [hκ] using h6)
      exact hδ (by linear_combination q₁ * hP' - p₁ * hQ)
    apply (hR _).mp
    rw [IsRoot, eval_gC, mob]
    have hsum : (q₀ + q₁ * z) ^ 6 + 9 * (p₀ + p₁ * z) ^ 3 * (q₀ + q₁ * z) ^ 3 +
        27 * (p₀ + p₁ * z) ^ 6 = 0 := by
      have h6 : κ ^ 3 * ((q₀ + q₁ * z) ^ 6 + 9 * (p₀ + p₁ * z) ^ 3 * (q₀ + q₁ * z) ^ 3 +
          27 * (p₀ + p₁ * z) ^ 6) = 0 := by linear_combination -hev
      simpa [hκ] using h6
    set m := (q₁ * z + q₀) / (p₁ * z + p₀) with hmdef
    have hm : q₀ + q₁ * z = m * (p₁ * z + p₀) := by rw [hmdef, div_mul_cancel₀ _ hP]; ring
    have hw : p₀ + p₁ * z = p₁ * z + p₀ := by ring
    rw [hm, hw] at hsum
    have h6 : (p₁ * z + p₀) ^ 6 * (m ^ 6 + 9 * m ^ 3 + 27) = 0 := by linear_combination hsum
    exact (mul_eq_zero.mp h6).resolve_left (pow_ne_zero 6 hP)

end

end Paper60.OpusBases.X81

#print axioms Paper60.OpusBases.X81.vertex
#print axioms Paper60.OpusBases.X81.exists_mobius
