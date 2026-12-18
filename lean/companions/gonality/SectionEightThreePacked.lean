import SectionEightMixedArithmetic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Exact coefficient tests by evaluation at an integer base

For a fixed truncation length k we can check a whole product with one
integer multiplication modulo R^k. A bound on the absolute coefficient
differences makes the congruence imply coefficientwise equality.
-/

set_option autoImplicit false
namespace Paper60.OggPort.Scan.Three.Packed
open Mixed

def pack (R : ℤ) (k : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range k, f i * R^i

def mulCoeff (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), f i * g (n-i)

private theorem step (R : ℤ) (k : ℕ) (f : ℕ → ℤ) :
    pack R (k+1) f = f 0 + R * pack R k (fun i => f (i+1)) := by
  unfold pack
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private theorem product (R : ℤ) (k : ℕ) (f g : ℕ → ℤ) :
    R^k ∣ pack R k f * pack R k g - pack R k (mulCoeff f g) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    let F (i : ℕ) := f (i+1)
    have h : pack R (k+1) (mulCoeff f g) =
        f 0 * pack R (k+1) g + R * pack R k (mulCoeff F g) := by
      rw [step, step R k g]
      have h0 : mulCoeff f g 0 = f 0 * g 0 := by simp [mulCoeff]
      have h1 (i : ℕ) : mulCoeff f g (i+1) = mulCoeff F g i + f 0 * g (i+1) := by
        unfold mulCoeff
        rw [Finset.sum_range_succ']
        simp [F]
      simp only [h1, h0, pack, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum]
      ring
    obtain ⟨z, hz⟩ := ih F
    refine ⟨z + pack R k F * g k, ?_⟩
    rw [h, step R k f]
    change (f 0 + R * pack R k F) * _ - _ = _
    have hg : pack R (k+1) g = pack R k g + g k * R^k := Finset.sum_range_succ _ _
    rw [hg, pow_succ]
    linear_combination R * hz

private theorem unique {R : ℤ} (hR : 0 < R) (k : ℕ) (f g : ℕ → ℤ)
    (bound : ∀ i < k, |f i - g i| < R)
    (eq : R^k ∣ pack R k f - pack R k g) : ∀ i < k, f i = g i := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    rw [step, step, pow_succ'] at eq
    have hd : R ∣ f 0 - g 0 := by
      have hh := dvd_trans (dvd_mul_right R (R ^ k)) eq
      rw [add_sub_add_comm, ← mul_sub] at hh
      exact (dvd_add_left (dvd_mul_right _ _)).mp hh
    have he : f 0 = g 0 := by
      by_contra hn
      have ha : R ∣ |f 0 - g 0| := by
        rcases le_total 0 (f 0 - g 0) with h | h
        · rwa [abs_of_nonneg h]
        · rwa [abs_of_nonpos h, dvd_neg]
      have hle := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) ha
      exact (bound 0 (by omega)).not_ge hle
    rw [he, add_sub_add_left_eq_sub, ← mul_sub] at eq
    intro i hi
    cases i with
    | zero => exact he
    | succ i =>
      exact ih (fun n => f (n+1)) (fun n => g (n+1))
        (fun n hn => bound (n+1) (by omega))
        ((mul_dvd_mul_iff_left hR.ne').mp eq) i (by omega)

variable {N s k : ℕ} {R B W Q : ℤ}

private theorem bound_product (hB : 0 ≤ B)
    (hf : ∀ (i : ZMod N) (n : Fin k), |fourier i n| ≤ B)
    (a : Pair N) (n : ℕ) (hn : n < k) : |productCoeff a n| ≤ k * (B * B) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), B * B := by
      refine Finset.sum_le_sum fun r hr => ?_
      have := Finset.mem_range.mp hr
      rw [abs_mul]
      exact mul_le_mul (hf _ ⟨r, by omega⟩) (hf _ ⟨n-r, by omega⟩) (abs_nonneg _) hB
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      gcongr
      omega

theorem verify (e : Fin s → Pair N) (w : Fin s → ℤ) (q : ℕ → ℤ)
    (v : ZMod N → ℤ) (hR : 0 < R) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hf : ∀ (i : ZMod N) (n : Fin k), |fourier i n| ≤ B)
    (hw : ∀ t, |w t| ≤ W) (hq : ∀ n : Fin k, |q n| ≤ Q)
    (size : (s : ℤ) * (W * (k * (B * B))) + Q < R)
    (hv : ∀ i, v i = pack R k (fourier i))
    (h : R^k ∣ (∑ t, w t * (v (e t).1 * v (e t).2)) - pack R k q) :
    ∀ n : Fin k, jet e w n = q n := by
  have bound (n : ℕ) (hn : n < k) : |jet e w n - q n| < R := by
    refine lt_of_le_of_lt (abs_sub _ _) (lt_of_le_of_lt (add_le_add ?_ (hq ⟨n,hn⟩)) size)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin s, W * ((k : ℤ) * (B * B)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hw t) (bound_product hB hf (e t) n hn) (abs_nonneg _) hW
      _ = _ := by simp
  have he : pack R k (jet e w) = ∑ t, w t * pack R k (mulCoeff (fourier (e t).1)
      (fourier (e t).2)) := by
    simp only [pack, jet, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    rfl
  have hc : R^k ∣ (∑ t, w t * (v (e t).1 * v (e t).2)) - pack R k (jet e w) := by
    rw [he, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro t _
    rw [← mul_sub, hv, hv]
    exact dvd_mul_of_dvd_right (product R k _ _) _
  have hd := dvd_sub h hc
  rw [sub_sub_sub_cancel_left] at hd
  exact fun n => unique hR k _ _ bound hd n n.isLt

#print axioms verify

end Paper60.OggPort.Scan.Three.Packed
