import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.List.ProdSigma
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-!
# Certified shell counts for positive definite quaternary integral forms

`boxCounts G B T` enumerates the box `∏ᵢ [-B i, B i]` and returns the numbers of vectors with
`vᵀ G v = 2n`, `n = 0..T`.  `card_shell_eq` identifies these numbers with the true
representation numbers once the box is known to contain every vector of norm `≤ 2T`;
`box_of_cert` and `psd_of_ldl` produce such a box from exact certificates.
-/

namespace Paper60.SectionSeven.Brandt

open Matrix

/-- The quadratic form `v ↦ vᵀ G v`. -/
def qf (G : Matrix (Fin 4) (Fin 4) ℤ) (v : Fin 4 → ℤ) : ℤ := v ⬝ᵥ (G *ᵥ v)

/-- The integers in `[-b, b]`, as a list. -/
def ints (b : ℕ) : List ℤ := (List.range (2 * b + 1)).map (fun k : ℕ => (k : ℤ) - b)

/-- The box `∏ᵢ [-B i, B i]` as a list of nested tuples `(((x₁, x₂), x₃), x₀)`; the
coordinate `x₀` runs fastest. -/
def boxTuples (B : Fin 4 → ℕ) : List (((ℤ × ℤ) × ℤ) × ℤ) :=
  ((ints (B 1) ×ˢ ints (B 2)) ×ˢ ints (B 3)) ×ˢ ints (B 0)

/-- Nested tuple to vector. -/
def toVec (p : ((ℤ × ℤ) × ℤ) × ℤ) : Fin 4 → ℤ := ![p.2, p.1.1.1, p.1.1.2, p.1.2]

/-- The quadratic form written out as an explicit polynomial. -/
def qpoly (G : Matrix (Fin 4) (Fin 4) ℤ) (a b c d : ℤ) : ℤ :=
  a * (G 0 0 * a + G 0 1 * b + G 0 2 * c + G 0 3 * d)
  + b * (G 1 0 * a + G 1 1 * b + G 1 2 * c + G 1 3 * d)
  + c * (G 2 0 * a + G 2 1 * b + G 2 2 * c + G 2 3 * d)
  + d * (G 3 0 * a + G 3 1 * b + G 3 2 * c + G 3 3 * d)

/-- Values of a quadratic polynomial along an arithmetic progression by finite differences:
`run A2 k q Δ = [q, q + Δ, q + 2Δ + A2, …]` (`k` terms, second difference `A2`). -/
def run (A2 : ℤ) : ℕ → ℤ → ℤ → List ℤ
  | 0, _, _ => []
  | k + 1, q, Δ => q :: run A2 k (q + Δ) (Δ + A2)

/-- The values of the form on the row `x₀ ∈ [-B₀, B₀]`, `(x₁, x₂, x₃) = (b, c, d)` fixed. -/
def qrow (G : Matrix (Fin 4) (Fin 4) ℤ) (B0 : ℕ) (b c d : ℤ) : List ℤ :=
  run (2 * G 0 0) (2 * B0 + 1) (qpoly G (-(B0 : ℤ)) b c d)
    (G 0 0 * (2 * (-(B0 : ℤ)) + 1) + (G 0 1 + G 1 0) * b + (G 0 2 + G 2 0) * c
      + (G 0 3 + G 3 0) * d)

/-- The values of the form on the box (as a list, one entry per lattice point). -/
def boxVals (G : Matrix (Fin 4) (Fin 4) ℤ) (B : Fin 4 → ℕ) : List ℤ :=
  ((ints (B 1) ×ˢ ints (B 2)) ×ˢ ints (B 3)).flatMap
    (fun p => qrow G (B 0) p.1.1 p.1.2 p.2)

/-- Keep the values `q ∈ {0, 2, …, 2T}` and halve them. -/
def halfOf (T : ℕ) (q : ℤ) : Option ℕ :=
  if 0 ≤ q ∧ q ≤ 2 * (T : ℤ) ∧ q % 2 = 0 then some (q / 2).toNat else none

/-- Histogram by binary splitting: for `l ⊆ [lo, lo + 2^k)`, the `i`-th entry is the number of
occurrences of `lo + i`. -/
def hist : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, l => [l.length]
  | k + 1, lo, l =>
      hist k lo (l.filter (fun x => decide (x < lo + 2 ^ k))) ++
        hist k (lo + 2 ^ k) (l.filter (fun x => !decide (x < lo + 2 ^ k)))

/-- Computable: the list whose `n`-th entry (n = 0..T) is the number of `v` in the box
`∏ᵢ [-B i, B i]` with `qf G v = 2 * n`.  The form is evaluated on the box by finite differences
along rows, the even values in `[0, 2T]` are halved, and the histogram is built by binary
splitting. -/
def boxCounts (G : Matrix (Fin 4) (Fin 4) ℤ) (B : Fin 4 → ℕ) (T : ℕ) : List ℕ :=
  (hist (Nat.log2 T + 1) 0 ((boxVals G B).filterMap (halfOf T))).take (T + 1)

/-! ### Correctness of `boxCounts` -/

lemma qpoly_eq (G : Matrix (Fin 4) (Fin 4) ℤ) (a b c d : ℤ) :
    qpoly G a b c d = qf G ![a, b, c, d] := by
  simp only [qpoly, qf, dotProduct, mulVec, Fin.sum_univ_four]
  simp

lemma run_eq (A2 : ℤ) (f : ℤ → ℤ) (hf : ∀ x, f (x + 2) - 2 * f (x + 1) + f x = A2) :
    ∀ (k : ℕ) (x : ℤ), run A2 k (f x) (f (x + 1) - f x) = (List.range k).map (fun j : ℕ => f (x + j))
  | 0, x => rfl
  | k + 1, x => by
    have h1 : f x + (f (x + 1) - f x) = f (x + 1) := by ring
    have h2 : f (x + 1) - f x + A2 = f (x + 1 + 1) - f (x + 1) := by
      rw [← hf x, show x + 1 + 1 = x + 2 by ring]; ring
    rw [run, h1, h2, run_eq A2 f hf k (x + 1), List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · simp
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      congr 1; push_cast; ring

lemma qrow_eq (G : Matrix (Fin 4) (Fin 4) ℤ) (B0 : ℕ) (b c d : ℤ) :
    qrow G B0 b c d = (ints B0).map (fun a => qpoly G a b c d) := by
  have hf : ∀ x, qpoly G (x + 2) b c d - 2 * qpoly G (x + 1) b c d + qpoly G x b c d
      = 2 * G 0 0 := by
    intro x; simp only [qpoly]; ring
  have hΔ : G 0 0 * (2 * (-(B0 : ℤ)) + 1) + (G 0 1 + G 1 0) * b + (G 0 2 + G 2 0) * c
      + (G 0 3 + G 3 0) * d
      = qpoly G (-(B0 : ℤ) + 1) b c d - qpoly G (-(B0 : ℤ)) b c d := by
    simp only [qpoly]; ring
  rw [qrow, hΔ, run_eq _ (fun x => qpoly G x b c d) hf, ints, List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  congr 1; ring

lemma boxVals_eq (G : Matrix (Fin 4) (Fin 4) ℤ) (B : Fin 4 → ℕ) :
    boxVals G B = ((boxTuples B).map toVec).map (qf G) := by
  rw [boxVals, boxTuples, List.map_map]
  change _ = List.map _ (List.flatMap _ _)
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  rw [qrow_eq, List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, toVec, qpoly_eq]

lemma length_hist : ∀ (k lo : ℕ) (l : List ℕ), (hist k lo l).length = 2 ^ k
  | 0, _, _ => rfl
  | k + 1, lo, l => by
    rw [hist, List.length_append, length_hist k, length_hist k, pow_succ]; ring

lemma getElem?_hist : ∀ (k lo : ℕ) (l : List ℕ), (∀ x ∈ l, lo ≤ x ∧ x < lo + 2 ^ k) →
    ∀ i < 2 ^ k, (hist k lo l)[i]? = some (l.count (lo + i))
  | 0, lo, l, hl, i, hi => by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp only [hist, List.getElem?_cons_zero, Nat.add_zero, Option.some.injEq]
    symm
    rw [List.count_eq_length]
    intro b hb
    have := hl b hb
    simp at this
    omega
  | k + 1, lo, l, hl, i, hi => by
    rw [hist]
    by_cases hik : i < 2 ^ k
    · rw [List.getElem?_append_left (by rw [length_hist]; exact hik),
        getElem?_hist k lo _ ?_ i hik, List.count_filter (by simp; omega)]
      intro x hx
      rw [List.mem_filter] at hx
      have := hl x hx.1
      simp at hx
      omega
    · rw [List.getElem?_append_right (by rw [length_hist]; omega), length_hist,
        getElem?_hist k (lo + 2 ^ k) _ ?_ (i - 2 ^ k) (by rw [pow_succ] at hi; omega),
        show lo + 2 ^ k + (i - 2 ^ k) = lo + i by omega, List.count_filter (by simp; omega)]
      intro x hx
      rw [List.mem_filter] at hx
      have := hl x hx.1
      simp at hx
      rw [pow_succ] at this
      omega

lemma toVec_injective : Function.Injective toVec := by
  rintro ⟨⟨⟨a, b⟩, c⟩, d⟩ ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  simp [toVec] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

lemma ints_nodup (b : ℕ) : (ints b).Nodup := by
  refine List.nodup_range.map ?_
  intro x y h
  simpa using h

lemma mem_ints {b : ℕ} {x : ℤ} (hx : |x| ≤ b) : x ∈ ints b := by
  rw [abs_le] at hx
  simp only [ints, List.mem_map, List.mem_range]
  refine ⟨(x + b).toNat, ?_, ?_⟩
  · omega
  · omega

lemma boxTuples_nodup (B : Fin 4 → ℕ) : (boxTuples B).Nodup :=
  (((ints_nodup _).product (ints_nodup _)).product (ints_nodup _)).product (ints_nodup _)

lemma mem_boxVecs {B : Fin 4 → ℕ} {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ B i) :
    v ∈ (boxTuples B).map toVec := by
  refine List.mem_map.2 ⟨(((v 1, v 2), v 3), v 0), ?_, ?_⟩
  · simp only [boxTuples, List.mem_product]
    exact ⟨⟨⟨mem_ints (hv 1), mem_ints (hv 2)⟩, mem_ints (hv 3)⟩, mem_ints (hv 0)⟩
  · ext i; fin_cases i <;> rfl

lemma getD_boxCounts (G : Matrix (Fin 4) (Fin 4) ℤ) (B : Fin 4 → ℕ) (T : ℕ) {n : ℕ}
    (hn : n ≤ T) : (boxCounts G B T).getD n 0 = (boxVals G B).count (2 * (n : ℤ)) := by
  have hT : T < 2 ^ (Nat.log2 T + 1) := Nat.lt_log2_self
  rw [boxCounts, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
    getElem?_hist _ 0 _ ?_ n (by omega), Option.getD_some, List.count_filterMap,
    List.count, Nat.zero_add]
  · apply List.countP_congr
    intro q _
    simp only [halfOf, beq_iff_eq]
    constructor
    · intro h
      split_ifs at h with hq
      · simp only [Option.some.injEq] at h
        omega
    · intro h
      split_ifs with hq
      · simp only [Option.some.injEq]
        omega
      · exact absurd ⟨by omega, by omega, by omega⟩ hq
  · intro x hx
    rw [List.mem_filterMap] at hx
    obtain ⟨q, _, hq⟩ := hx
    simp only [halfOf] at hq
    split_ifs at hq with h
    simp only [Option.some.injEq] at hq
    omega

theorem card_shell_eq (G : Matrix (Fin 4) (Fin 4) ℤ) (B : Fin 4 → ℕ) (T : ℕ)
    (hbox : ∀ v : Fin 4 → ℤ, qf G v ≤ 2 * T → ∀ i, |v i| ≤ B i) {n : ℕ} (hn : n ≤ T) :
    Nat.card {v : Fin 4 → ℤ // qf G v = 2 * n} = (boxCounts G B T).getD n 0 := by
  classical
  set V := (boxTuples B).map toVec with hV
  have hVnd : V.Nodup := (boxTuples_nodup B).map toVec_injective
  have hR : (boxCounts G B T).getD n 0 =
      (V.filter (fun v => decide (qf G v = 2 * n))).length := by
    rw [getD_boxCounts G B T hn, boxVals_eq, ← hV, List.count, List.countP_map,
      List.countP_eq_length_filter]
    congr 1
  rw [hR, ← List.toFinset_card_of_nodup (hVnd.filter _)]
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight ?_
  intro v
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨mem_boxVecs (hbox v (by rw [h]; omega)), h⟩
  · exact fun h => h.2

/-! ### Certificates -/

/-- Positive semidefiniteness from an `LDLᵀ`-type certificate over ℚ. -/
theorem psd_of_ldl (G : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 4) (Fin 4) ℚ) (D : Fin 4 → ℚ)
    (hD : ∀ i, 0 ≤ D i) (h : G.map (Int.cast : ℤ → ℚ) = U.transpose * Matrix.diagonal D * U) :
    ∀ v : Fin 4 → ℚ, 0 ≤ v ⬝ᵥ ((G.map (Int.cast : ℤ → ℚ)) *ᵥ v) := by
  intro v
  rw [h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ => by nlinarith [hD i, sq_nonneg ((U *ᵥ v) i)]

/-- Box bound from an adjugate-type certificate `G * H = d • 1` and positive semidefiniteness:
Cauchy–Schwarz for the form gives `d * (v i)^2 ≤ H i i * qf G v`. -/
theorem box_of_cert (G H : Matrix (Fin 4) (Fin 4) ℤ) (d : ℕ) (hd : 0 < d)
    (hsymm : G.transpose = G) (hGH : G * H = (d : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hpsd : ∀ v : Fin 4 → ℚ, 0 ≤ v ⬝ᵥ ((G.map (Int.cast : ℤ → ℚ)) *ᵥ v))
    (B : Fin 4 → ℕ) (T : ℕ) (hB : ∀ i, H i i * (2 * T) < (d : ℤ) * ((B i : ℤ) + 1) ^ 2) :
    ∀ v : Fin 4 → ℤ, qf G v ≤ 2 * T → ∀ i, |v i| ≤ B i := by
  intro v hv i
  set Gq := G.map (Int.cast : ℤ → ℚ) with hGq
  set u : Fin 4 → ℚ := fun j => (H j i : ℚ) with hu
  set w : Fin 4 → ℚ := fun j => (v j : ℚ) with hw
  have hGqT : Gqᵀ = Gq := by rw [hGq, ← transpose_map, hsymm]
  -- `G u = d eᵢ`
  have hGu : Gq *ᵥ u = fun j => if j = i then (d : ℚ) else 0 := by
    funext j
    have : (G * H) j i = ((d : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) j i := by rw [hGH]
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    simp only [mulVec, dotProduct, hGq, hu, map_apply]
    have h2 := congrArg (Int.cast : ℤ → ℚ) this
    push_cast at h2
    rw [h2]
    split_ifs <;> simp
  have hdot : ∀ x : Fin 4 → ℚ, (fun j => if j = i then (d : ℚ) else 0) ⬝ᵥ x = d * x i := by
    intro x; simp [dotProduct]
  have huv : u ⬝ᵥ (Gq *ᵥ w) = d * w i := by
    rw [dotProduct_mulVec, ← hGqT, vecMul_transpose, hGu, hdot]
  have hwu : w ⬝ᵥ (Gq *ᵥ u) = d * w i := by
    rw [hGu, dotProduct_comm, hdot]
  have huu : u ⬝ᵥ (Gq *ᵥ u) = d * H i i := by
    rw [hGu, dotProduct_comm, hdot]
  have hww : w ⬝ᵥ (Gq *ᵥ w) = (qf G v : ℚ) := by
    simp only [qf, dotProduct, mulVec, hGq, hw, map_apply]; push_cast; rfl
  -- nonnegativity of `t ↦ Q(u + t w)`
  have hquad : ∀ t : ℚ, 0 ≤ (qf G v : ℚ) * (t * t) + (2 * d * w i) * t + d * H i i := by
    intro t
    have := hpsd (u + t • w)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, huv, hwu, huu, hww] at this
    linarith
  have hdisc := discrim_le_zero hquad
  simp only [discrim] at hdisc
  have hH : (0 : ℚ) ≤ H i i := by
    have := hpsd u
    rw [huu] at this
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    by_contra hc
    push Not at hc
    nlinarith
  -- `d vᵢ² ≤ Hᵢᵢ Q(v) ≤ Hᵢᵢ · 2T < d (Bᵢ+1)²`
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hwi : w i = (v i : ℚ) := rfl
  have key : (d : ℚ) * (v i : ℚ) ^ 2 ≤ H i i * (qf G v : ℚ) := by
    rw [hwi] at hdisc
    nlinarith
  have hvq : (qf G v : ℚ) ≤ 2 * T := by exact_mod_cast hv
  have hBq : (H i i : ℚ) * (2 * T) < d * ((B i : ℚ) + 1) ^ 2 := by exact_mod_cast hB i
  have hsq : (v i : ℚ) ^ 2 < ((B i : ℚ) + 1) ^ 2 := by
    have : (d : ℚ) * (v i : ℚ) ^ 2 < d * ((B i : ℚ) + 1) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hvq hH]
    exact lt_of_mul_lt_mul_left this hd'.le
  have hsqZ : (v i) ^ 2 < ((B i : ℤ) + 1) ^ 2 := by exact_mod_cast hsq
  have := abs_lt_of_sq_lt_sq' hsqZ (by positivity)
  rw [abs_le]; constructor <;> omega

/-! ### Acceptance test: the form of determinant `41²` -/

section Example

/-- Test Gram matrix, `det = 41²`. -/
def G41 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 1, 1, 1; 1, 2, 0, 1; 1, 0, 28, 14; 1, 1, 14, 28]

/-- `41 • G41⁻¹`. -/
def H41 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![28, -14, -1, 0; -14, 28, 1, -1; -1, 1, 2, -1; 0, -1, -1, 2]

/-- Unit upper triangular factor of `G41 = Uᵀ D U`. -/
def U41 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 1/2, 1/2, 1/2; 0, 1, -1/3, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]

/-- Diagonal factor of `G41 = Uᵀ D U`. -/
def D41 : Fin 4 → ℚ := ![2, 3/2, 82/3, 41/2]

lemma G41_symm : G41.transpose = G41 := by decide

lemma G41_H41 : G41 * H41 = ((41 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide

lemma G41_ldl : G41.map (Int.cast : ℤ → ℚ) = U41.transpose * Matrix.diagonal D41 * U41 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G41, U41, D41, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;> norm_num

lemma G41_psd : ∀ v : Fin 4 → ℚ, 0 ≤ v ⬝ᵥ ((G41.map (Int.cast : ℤ → ℚ)) *ᵥ v) :=
  psd_of_ldl G41 U41 D41 (by intro i; fin_cases i <;> simp [D41] <;> norm_num) G41_ldl

/-- Box for `T = 14`. -/
def B14 : Fin 4 → ℕ := ![4, 4, 1, 1]

lemma box14 : ∀ v : Fin 4 → ℤ, qf G41 v ≤ 2 * (14 : ℕ) → ∀ i, |v i| ≤ B14 i :=
  box_of_cert G41 H41 41 (by norm_num) G41_symm G41_H41 G41_psd B14 14 (by decide)

lemma boxCounts14 : boxCounts G41 B14 14 = [1, 6, 0, 6, 6, 0, 0, 12, 0, 6, 0, 0, 6, 12, 18] := by
  decide +kernel

example : Nat.card {v : Fin 4 → ℤ // qf G41 v = 2 * 7} = 12 := by
  have := card_shell_eq G41 B14 14 box14 (n := 7) (by norm_num)
  rw [boxCounts14] at this
  exact this

/-- The full list `r(2n)`, `n ≤ 14`. -/
example : ∀ n : ℕ, n ≤ 14 → Nat.card {v : Fin 4 → ℤ // qf G41 v = 2 * n} =
    [1, 6, 0, 6, 6, 0, 0, 12, 0, 6, 0, 0, 6, 12, 18].getD n 0 := by
  intro n hn
  rw [← boxCounts14]
  exact card_shell_eq G41 B14 14 box14 hn

end Example

end Paper60.SectionSeven.Brandt
