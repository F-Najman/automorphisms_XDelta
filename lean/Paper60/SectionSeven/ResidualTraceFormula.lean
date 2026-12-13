import Paper60.Levels
import Mathlib.Data.Nat.Totient
import Paper60.IndependentWork.HeckeInclusion.Result
import TauCeti.NumberTheory.HurwitzClassNumber

/-! # Arithmetic trace calculation at the residual full-diamond levels

The expressions below are the weight-two, trivial-character specialization of
Popa's trace formula (Theorem 3 and Remark 3.8, arXiv:1706.02691) at indices
coprime to the level. All terms are scaled by 12. The comparison to the
trace of the analytic Hecke operator is a separate theorem to supply.

The Sage/PARI check in `certificates/extra/verify_trace_formula.py` compares
the same entries with matrices computed independently on cusp forms.
-/

namespace Paper60.SectionSeven.ResidualTraceFormula

private def divisors (n : ℕ) : List ℕ :=
  (List.range' 1 n).filter (fun d => n % d == 0)

private def psiPrimePower (p a : ℕ) : ℕ :=
  if a == 0 then 1 else p ^ (a - 1) * (p + 1)

/-- The prime-power factor in the sum of roots in Popa (2.18). -/
private def localRoots (p a i : ℕ) (t : ℤ) (n : ℕ) : ℤ :=
  (psiPrimePower p a / psiPrimePower p (a - i) : ℕ) *
    ((List.range (p ^ a)).filter fun x =>
      x % p != 0 && ((x : ℤ)^2 - t * x + n) % (p ^ (a + i) : ℕ) == 0).length

private def ellipticFactor (N u : ℕ) (t : ℤ) (n : ℕ) : ℤ :=
  ∏ p ∈ N.primeFactors,
    let a := N.factorization p
    let i := u.factorization p
    localRoots p a i t n - if i == 0 then 0 else localRoots p a (i - 1) t n

private def ellipticSix (N n : ℕ) : ℚ :=
  let bound := Nat.sqrt (4 * n)
  ((List.range (2 * bound + 1)).map fun i =>
    let t : ℤ := (i : ℤ) - bound
    let m := 4 * n - t.natAbs ^ 2
    if m == 0 then 0
    else
      ((divisors N).map fun u =>
        if m % (u ^ 2) == 0 then
          6 * TauCeti.hurwitzClassNumber (m / (u ^ 2)) * (ellipticFactor N u t n : ℚ)
        else 0).sum).sum

private def cuspTerm (N a d : ℕ) : ℕ :=
  ((divisors N).map fun r =>
    let g := Nat.gcd r (N / r)
    if a % g == d % g then g.totient else 0).sum

/-- Twelve times the arithmetic trace expression for the Hecke index `n`. -/
def scaledTrace (N n : ℕ) : ℚ :=
  let scalar : ℚ := if (Nat.sqrt n) ^ 2 == n then Levels.psi N else 0
  let cusps := ((divisors n).map fun a => min a (n / a) * cuspTerm N a (n / a)).sum
  scalar - ellipticSix N n - 6 * (cusps : ℚ) + 12 * ((divisors n).sum : ℕ)

/-- The arithmetic expression for twelve times the trace of `T_p^2`,
using the weight-two identity `T_p^2 = T_(p²) + p · 1` at a good prime. -/
def scaledSquareTrace (N p : ℕ) : ℚ :=
  scaledTrace N (p ^ 2) + (p : ℚ) * scaledTrace N 1

/-- The arithmetic check data record the level, the predicted dimension of the
cusp space and the predicted trace of the square of the least good Hecke
operator. -/
def traceRows : List (ℕ × ℤ × ℤ) :=
  [
    (201, 21, 61), (202, 24, 94), (205, 19, 55), (211, 17, 46),
    (217, 19, 53), (218, 26, 102), (219, 23, 67), (221, 19, 55),
    (223, 18, 55), (226, 27, 100), (229, 18, 50), (233, 19, 53),
    (237, 25, 69), (241, 19, 53), (244, 29, 116), (247, 21, 59),
    (250, 28, 98), (257, 21, 61), (259, 23, 63), (265, 25, 69),
    (269, 22, 68), (271, 22, 63), (274, 33, 124), (277, 22, 64),
    (281, 23, 69), (283, 23, 70), (289, 17, 41), (292, 35, 128),
    (293, 24, 70), (298, 36, 142), (301, 27, 75), (307, 25, 76),
    (313, 25, 75), (314, 38, 154), (317, 26, 74), (331, 27, 76),
    (337, 27, 79), (349, 28, 80), (353, 29, 85), (438, 71, 404)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Each row gives the evaluated expression, and its good prime satisfies
the strict trace inequality with the denominator cleared. -/
theorem traceRows_checked :
    (traceRows.all fun (N, dimension, squareTrace) =>
      let p := Levels.leastMissingPrime N
      decide (p.Prime ∧ ¬ p ∣ N ∧
        scaledTrace N 1 = 12 * (dimension : ℚ) ∧
        scaledSquareTrace N p = 12 * (squareTrace : ℚ) ∧
        ((p : ℚ) + 1) ^ 2 < (squareTrace : ℚ))) = true := by
  decide +kernel

/-- The arithmetic square trace strictly exceeds the required threshold at
every level appearing in the table. -/
theorem strict_scaledSquareTrace {N : ℕ} (hN : N ∈ traceRows.map Prod.fst) :
    let p := Levels.leastMissingPrime N
    p.Prime ∧ ¬ p ∣ N ∧ 12 * ((p : ℚ) + 1) ^ 2 < scaledSquareTrace N p := by
  obtain ⟨⟨N', dimension, squareTrace⟩, hrow, rfl⟩ := List.mem_map.mp hN
  dsimp only
  obtain ⟨hp, hgood, _, htrace, hlt⟩ :=
    of_decide_eq_true (List.all_eq_true.mp traceRows_checked _ hrow)
  exact ⟨hp, hgood, htrace ▸ mul_lt_mul_of_pos_left hlt (by decide : (0 : ℚ) < 12)⟩

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion

/-- The arithmetic check supplies the strict trace test on the actual space
once the trace-formula comparison for this level and prime has been proved. -/
theorem strictTrace_of_comparison {N p : ℕ} [NeZero N] [NeZero p]
    (hN : N ∈ traceRows.map Prod.fst) (hp : p = Levels.leastMissingPrime N)
    (hcomparison : 12 * (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re =
      (scaledSquareTrace N p : ℝ)) :
    p.Prime ∧ ¬ p ∣ N ∧
      ((p : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re := by
  have h := strict_scaledSquareTrace hN
  dsimp only at h
  rw [← hp] at h
  obtain ⟨hprime, hgood, hbound⟩ := h
  have hr : 12 * ((p : ℝ) + 1) ^ 2 < (scaledSquareTrace N p : ℝ) := by
    exact_mod_cast hbound
  rw [← hcomparison] at hr
  exact ⟨hprime, hgood, (mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 12)).mp hr⟩

#print axioms traceRows_checked
#print axioms strict_scaledSquareTrace
#print axioms strictTrace_of_comparison

end Paper60.SectionSeven.ResidualTraceFormula
