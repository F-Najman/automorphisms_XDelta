import Paper60.Level63CanonicalGeneratorsData
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic


/-! Quadratic equation certificate for the two level-63 projective generators. -/

namespace Paper60.Level63.CanonicalGenerators

open scoped BigOperators Matrix

/-- Evaluation of an integral coefficient vector in ascending degree. -/
def eval {R : Type*} [CommRing R] (z : R) (a : Fin 8 → ℤ) : R :=
  ∑ r : Fin 8, (a r : R) * z ^ r.val

def gen₁ {R : Type*} [CommRing R] (z : R) : Matrix (Fin 9) (Fin 9) R :=
  fun i j => eval z (coefficients₁ i j)

def gen₂ {R : Type*} [CommRing R] (z : R) : Matrix (Fin 9) (Fin 9) R :=
  fun i j => eval z (coefficients₂ i j)

/-- The equation of the degree-eight number field used by the certificate. -/
def rootEquation {R : Type*} [CommRing R] (z : R) : Prop :=
  z ^ 8 - 3 * z ^ 7 + 4 * z ^ 6 - 3 * z ^ 5 + 3 * z ^ 4 -
    3 * z ^ 3 + 4 * z ^ 2 - 3 * z + 1 = 0

theorem eval_powerRemainder (z : ℂ) (hz : rootEquation z) (n : Fin 15) :
    eval z (powerRemainder n) = z ^ n.val := by
  unfold rootEquation at hz
  fin_cases n <;> simp [eval, powerRemainder, Fin.sum_univ_succ]
  · linear_combination -(1) * hz
  · linear_combination -(z + 3) * hz
  · linear_combination -(z^2 + 3*z + 5) * hz
  · linear_combination -(z^3 + 3*z^2 + 5*z + 6) * hz
  · linear_combination -(z^4 + 3*z^3 + 5*z^2 + 6*z + 4) * hz
  · linear_combination -(z^5 + 3*z^4 + 5*z^3 + 6*z^2 + 4*z - 3) * hz
  · linear_combination -(z^6 + 3*z^5 + 5*z^4 + 6*z^3 + 4*z^2 - 3*z - 17) * hz

def integralMul
    (a : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 9 → Fin 9 → ℤ)
    (i j : Fin 9) (l : Fin 8) : ℤ :=
  ∑ k : Fin 9, a i k l * q k j

def reduceMul (a b : Fin 8 → ℤ) (r : Fin 8) : ℤ :=
  ∑ l : Fin 8, ∑ m : Fin 8,
    (a l * b m) * powerRemainder ⟨l.val + m.val, by omega⟩ r

def transported
    (a : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 9 → Fin 9 → ℤ)
    (i j : Fin 9) (r : Fin 8) : ℤ :=
  ∑ k : Fin 9, reduceMul (integralMul a q i k) (a j k) r

def inSpan
    (a : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 21)
    (c : Fin 21 → Fin 8 → ℤ) (i j : Fin 9) : Prop :=
  ∀ r : Fin 8, denominator * transported a (quadrics q) i j r =
    ∑ k : Fin 21, c k r * quadrics k i j

instance decInSpan
    (a : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 21)
    (c : Fin 21 → Fin 8 → ℤ) (i j : Fin 9) :
    Decidable (inSpan a q c i j) :=
  inferInstanceAs (Decidable (∀ r : Fin 8, denominator * transported a (quadrics q) i j r =
    ∑ k : Fin 21, c k r * quadrics k i j))

theorem eval_sum {ι : Type*} [Fintype ι] (z : ℂ)
    (a : ι → Fin 8 → ℤ) :
    eval z (fun r => ∑ i, a i r) = ∑ i, eval z (a i) := by
  simp only [eval, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem eval_smul (z : ℂ) (c : ℤ) (a : Fin 8 → ℤ) :
    eval z (fun r => c * a r) = (c : ℂ) * eval z a := by
  simp only [eval, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem eval_reduceMul (z : ℂ) (hz : rootEquation z) (a b : Fin 8 → ℤ) :
    eval z (reduceMul a b) = eval z a * eval z b := by
  unfold reduceMul
  rewrite [eval_sum]
  simp_rw [eval_sum, eval_smul, eval_powerRemainder z hz]
  simp only [eval, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  push_cast
  rw [pow_add]
  ring

theorem eval_integralMul (z : ℂ)
    (a : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 9 → Fin 9 → ℤ) (i j : Fin 9) :
    eval z (integralMul a q i j) = ∑ k, eval z (a i k) * (q k j : ℂ) := by
  unfold integralMul
  rewrite [eval_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_comm (a i k _) (q k j), eval_smul, mul_comm (q k j : ℂ)]

theorem eval_transported (z : ℂ) (hz : rootEquation z)
    (a : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 9 → Fin 9 → ℤ) (i j : Fin 9) :
    eval z (transported a q i j) =
      ∑ k, (∑ l, eval z (a i l) * (q l k : ℂ)) * eval z (a j k) := by
  unfold transported
  rewrite [eval_sum]
  simp_rw [eval_reduceMul z hz, eval_integralMul]

theorem inSpan_eval (z : ℂ) (hz : rootEquation z)
    (a : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 21)
    (c : Fin 21 → Fin 8 → ℤ) (i j : Fin 9) (h : inSpan a q c i j) :
    (denominator : ℂ) *
        (∑ k, (∑ l, eval z (a i l) * (quadrics q l k : ℂ)) * eval z (a j k)) =
      ∑ k, eval z (c k) * (quadrics k i j : ℂ) := by
  rw [← eval_transported z hz a (quadrics q), ← eval_smul]
  unfold inSpan at h
  simp_rw [h]
  rewrite [eval_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_comm (c k _) (quadrics k i j), eval_smul, mul_comm (quadrics k i j : ℂ)]

/-- The symmetric integral matrix of a released quadric, interpreted over ℂ.
The associated quadratic form is twice the triangular coefficient convention. -/
def quadric (q : Fin 21) : Matrix (Fin 9) (Fin 9) ℂ :=
  fun i j => quadrics q i j

/-- The value of the released quadric, in the symmetric matrix convention. -/
def quadricValue (q : Fin 21) (x : Fin 9 → ℂ) : ℂ :=
  (x ᵥ* quadric q) ⬝ᵥ x

/-- The common affine cone over the released projective model. -/
def onCone (x : Fin 9 → ℂ) : Prop :=
  ∀ q, quadricValue q x = 0

def evalMatrix (z : ℂ) (a : Fin 9 → Fin 9 → Fin 8 → ℤ) :
    Matrix (Fin 9) (Fin 9) ℂ :=
  fun i j => eval z (a i j)

theorem transport_eq (z : ℂ) (hz : rootEquation z)
    (a : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 21)
    (c : Fin 21 → Fin 8 → ℤ) (h : ∀ i j, inSpan a q c i j) :
    (denominator : ℂ) • (evalMatrix z a * quadric q * (evalMatrix z a)ᵀ) =
      ∑ k, eval z (c k) • quadric k := by
  ext i j
  simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, evalMatrix, quadric] using inSpan_eval z hz a q c i j (h i j)

theorem quadric_preserved (z : ℂ) (hz : rootEquation z)
    (a : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 21)
    (c : Fin 21 → Fin 8 → ℤ) (h : ∀ i j, inSpan a q c i j)
    (x : Fin 9 → ℂ) (hx : onCone x) :
    quadricValue q (x ᵥ* evalMatrix z a) = 0 := by
  have he := transport_eq z hz a q c h
  have hD : (denominator : ℂ) ≠ 0 := by norm_num [denominator]
  apply (mul_eq_zero.mp ?_).resolve_left hD
  unfold quadricValue
  nth_rw 2 [← Matrix.mulVec_transpose (evalMatrix z a) x]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
  rw [← Matrix.mul_assoc (evalMatrix z a) (quadric q)]
  rw [← smul_eq_mul, ← smul_dotProduct, ← Matrix.vecMul_smul, he,
    Matrix.vecMul_sum, sum_dotProduct]
  simp only [Matrix.vecMul_smul, smul_dotProduct]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← quadricValue, hx k, smul_zero]

end Paper60.Level63.CanonicalGenerators
