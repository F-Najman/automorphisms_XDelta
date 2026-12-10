import Paper60.FullScanWork.Fac69
import Paper60.FullScanWork.DefsSpec
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Crude certified membership in the real candidate set

`G n ≥ (24/π)(log n + 2) ∏ uMax(p,e)/ψ(p^e)`, where `uMax` is the largest rational part of
the pairs `(u, v)` describing `lam p e = max (u + √· v)`.  For `n ≥ 201`, `log n ≥ 5` and
`π < 3.15`, so `∏ ψ ≤ 50 ∏ uMax` implies `G n ≥ 1` (`cand_of`). -/

namespace Paper60.FullScanWork.Cand69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Fac69 Real

def uMax (p e : ℕ) : ℕ := (lamPairs p e).foldr (fun uv m => max uv.1 m) 0

theorem uMax_le_aux (r : ℝ) (hr : 0 ≤ r) : ∀ l : List (ℕ × ℕ),
    (((l.foldr (fun uv m => max uv.1 m) 0 : ℕ)) : ℝ) ≤
      (l.map fun uv => (uv.1 : ℝ) + r * uv.2).foldr max 0
  | [] => by simp
  | uv :: l => by
    simp only [List.foldr_cons, List.map_cons, Nat.cast_max]
    exact max_le_max (by nlinarith [(Nat.cast_nonneg uv.2 : (0:ℝ) ≤ uv.2)]) (uMax_le_aux r hr l)

theorem uMax_le_lam (p e : ℕ) : (uMax p e : ℝ) ≤ lam p e := by
  by_cases hp : p = 2
  · subst hp
    rw [DefsSpec.lam_two_eq]
    exact uMax_le_aux _ (Real.sqrt_nonneg _) _
  · rw [DefsSpec.lam_odd_eq p e hp]
    exact uMax_le_aux _ (Real.sqrt_nonneg _) _

theorem list_prod_div (l : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℕ) :
    (l.map fun pe => (f pe : ℝ) / g pe).prod =
      ((l.map f).prod : ℕ) / ((l.map g).prod : ℕ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, Nat.cast_mul]
    rw [mul_div_mul_comm]

theorem G_ge {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) :
    24 / π * (Real.log n + 2) *
      ((((fs.map fun pe => uMax pe.1 pe.2).prod : ℕ) : ℝ) /
        ((fs.map fun pe => psiF pe.1 pe.2).prod : ℕ)) ≤ G n := by
  unfold G
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.pos
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn
  have hc : 0 ≤ 24 / π * (Real.log n + 2) := by positivity
  have hk : ∏ p ∈ n.primeFactors, (uMax p (n.factorization p) : ℝ) / psiF p (n.factorization p)
      ≤ ∏ p ∈ n.primeFactors, kappa p (n.factorization p) :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun p _ => div_le_div_of_nonneg_right (uMax_le_lam _ _) (Nat.cast_nonneg _))
  rw [fac_prod h (fun p e => (uMax p e : ℝ) / psiF p e),
    list_prod_div fs (fun pe => uMax pe.1 pe.2) (fun pe => psiF pe.1 pe.2)] at hk
  have hB : 0 ≤ 7 * ∏ p ∈ n.primeFactors, (2:ℝ) / psiPP p (n.factorization p) :=
    mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => by positivity)
  have hC : 0 ≤ 6 * ∏ p ∈ n.primeFactors,
      (cuspsPP p (n.factorization p) : ℝ) / psiPP p (n.factorization p) :=
    mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => by positivity)
  have := mul_le_mul_of_nonneg_left hk hc
  linarith

theorem log_ge_five {n : ℕ} (hn : 201 ≤ n) : 5 ≤ Real.log n := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.le_log_iff_exp_le hpos]
  have h1 := Real.exp_one_lt_d9
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
  have h201 : (201:ℝ) ≤ n := by exact_mod_cast hn
  rw [h5]
  have : Real.exp 1 ^ 5 ≤ (2.7182818286:ℝ) ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 5
  nlinarith

theorem cand_of {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (h201 : 201 ≤ n)
    (hc : (fs.map fun pe => psiF pe.1 pe.2).prod ≤ 50 * (fs.map fun pe => uMax pe.1 pe.2).prod) :
    n ∈ candidates := by
  refine ⟨by omega, le_trans ?_ (G_ge h)⟩
  set U := (fs.map fun pe => uMax pe.1 pe.2).prod
  set P := (fs.map fun pe => psiF pe.1 pe.2).prod
  have hP : 0 < P := by
    apply List.prod_pos
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨pe, hpe, rfl⟩ := hx
    have := (h.prime pe hpe).pos
    unfold psiF; positivity
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  have hcr : (P:ℝ) ≤ 50 * U := by exact_mod_cast hc
  have hQ : (1:ℝ) / 50 ≤ (U:ℝ) / P := by
    rw [div_le_div_iff₀ (by norm_num) hPr]; linarith
  have hlog := log_ge_five h201
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h24 : (24:ℝ) / 3.15 ≤ 24 / π := div_le_div_of_nonneg_left (by norm_num) hpi0 hpi.le
  have hQ0 : (0:ℝ) ≤ (U:ℝ) / P := by positivity
  calc (1:ℝ) ≤ 24 / 3.15 * (5 + 2) * (1 / 50) := by norm_num
    _ ≤ 24 / π * (Real.log n + 2) * ((U:ℝ) / P) := by
      apply mul_le_mul (mul_le_mul h24 (by linarith) (by norm_num) (by positivity)) hQ
        (by norm_num) (by positivity)

end Paper60.FullScanWork.Cand69
