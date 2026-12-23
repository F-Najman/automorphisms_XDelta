import SectionEightThreePacked
import SectionEightThreeFiber
import Mathlib.Data.Int.ModEq

/-! # Exact cyclic convolution at the zero cusp

The relation X^N = 1 becomes an integer congruence modulo R^N - 1.
The triangle inequality excludes wraparound for the weighted sum of
convolutions. Successively reducing modulo R recovers its coefficients.
-/

set_option autoImplicit false
namespace Paper60.OggPort.Scan.Three.Circular
open Mixed

variable {N s : ℕ} [NeZero N] {R B W : ℤ}

def encode (R : ℤ) (f : ZMod N → ℤ) := ∑ x, f x * R^x.val

private theorem sum_congr {ι : Type} [Fintype ι] {m : ℤ} {f g : ι → ℤ}
    (h : ∀ i, f i ≡ g i [ZMOD m]) : ∑ i, f i ≡ ∑ i, g i [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => Int.modEq_iff_dvd.mp (h i)

private theorem add_pow (R : ℤ) (x y : ZMod N) :
    R^(x+y).val ≡ R^x.val * R^y.val [ZMOD R^N-1] := by
  rw [← pow_add]
  by_cases h : x.val + y.val < N
  · rw [ZMod.val_add_of_lt h]
  · have he := ZMod.val_add_of_le (le_of_not_gt h)
    have h' : R^(x.val+y.val) = R^(x+y).val * R^N := by
      rw [← pow_add, he, Nat.sub_add_cancel (by omega)]
    rw [h', Int.modEq_iff_dvd]
    exact ⟨R^(x+y).val, by ring⟩

private theorem product (R : ℤ) (f g : ZMod N → ℤ) :
    encode R (conv f g) ≡ encode R f * encode R g [ZMOD R^N-1] := by
  unfold encode conv
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr
  intro x
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft x) (fun y => f x * g (y-x) * R^y.val)]
  apply sum_congr
  intro y
  change f x * g (x+y-x) * R^(x+y).val ≡ _ [ZMOD _]
  rw [add_sub_cancel_left, show f x * R^x.val * (g y * R^y.val) =
    f x * g y * (R^x.val * R^y.val) by ring]
  exact (add_pow R x y).mul_left _

private theorem zero_of_dvd {a m : ℤ} (h : m ∣ a) (hlt : |a| < m) : a = 0 := by
  by_contra hn
  have ha : m ∣ |a| := by
    rcases le_total 0 a with ha | ha
    · rwa [abs_of_nonneg ha]
    · rwa [abs_of_nonpos ha, dvd_neg]
  exact hlt.not_ge (Int.le_of_dvd (abs_pos.mpr hn) ha)

private theorem unique (hR : 1 < R) (hB : 0 ≤ B) (hsmall : (N : ℤ)*B + 1 < R)
    (f : ZMod N → ℤ) (hf : ∀ x, |f x| ≤ B)
    (hd : R^N - 1 ∣ encode R f) : ∀ x, f x = 0 := by
  have hn := NeZero.pos N
  have hb : B < R := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ N by omega) hB
    omega
  have he : encode R f = 0 := by
    apply zero_of_dvd hd
    apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _ : ZMod N, B * R^(N-1) := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul, abs_of_nonneg (show 0 ≤ R^x.val by positivity)]
        exact mul_le_mul (hf x) (pow_le_pow_right₀ hR.le (by have := x.val_lt; omega))
          (by positivity) hB
      _ < _ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc]
        have h1 := one_le_pow₀ hR.le (n := N-1)
        have h2 := mul_lt_mul_of_pos_right hsmall (show 0 < R^(N-1) by positivity)
        rw [add_mul, one_mul, ← pow_succ', Nat.sub_add_cancel hn] at h2
        omega
  intro x
  induction hx : x.val using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    have hh : R^(k+1) ∣ encode R f - f x * R^x.val := by
      unfold encode
      have hs : f x * R^x.val = ∑ y : ZMod N, if y = x then f y * R^y.val else 0 := by simp
      rw [hs]
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro y _
      by_cases hy : y = x
      · simp [hy]
      rw [if_neg hy, sub_zero]
      by_cases hlt : y.val < k
      · rw [ih _ hlt y rfl, zero_mul]
        exact dvd_zero _
      have hne : y.val ≠ x.val := fun h => hy (ZMod.val_injective N h)
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    rw [he, zero_sub, dvd_neg, hx, pow_succ, mul_comm (f x)] at hh
    exact zero_of_dvd ((mul_dvd_mul_iff_left (by positivity : R^k ≠ 0)).mp hh)
      ((hf x).trans_lt hb)

theorem verify (e : Fin s → Pair N) (w : Fin s → ℤ)
    (hR : 1 < R) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (small : (N : ℤ) * (s * (W * (N * (B * B)))) + 1 < R)
    (hw : ∀ t, |w t| ≤ W)
    (hp : ∀ i k : ZMod N, |poly i k| ≤ B)
    (hf : ∀ j k : ZMod N, |fiber j k| ≤ B)
    (h : R^N - 1 ∣ ∑ t, w t * (encode R (poly (e t).1) * encode R (fiber (e t).2))) :
    ∀ x, ∑ t, w t * conv (poly (e t).1) (fiber (e t).2) x = 0 := by
  let c (t : Fin s) := conv (poly (e t).1) (fiber (e t).2)
  have hc (t : Fin s) (x : ZMod N) : |c t x| ≤ (N : ℤ) * (B * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : ZMod N, B * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hp _ _) (hf _ _) (abs_nonneg _) hB
      _ = _ := by simp [ZMod.card]
  apply unique hR (by positivity) small (fun x => ∑ t, w t * c t x)
  · intro x
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin s, W * ((N : ℤ) * (B * B)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hw t) (hc t x) (abs_nonneg _) hW
      _ = _ := by simp
  · have he : encode R (fun x => ∑ t, w t * c t x) = ∑ t, w t * encode R (c t) := by
      simp only [encode, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [he, ← Int.modEq_zero_iff_dvd]
    exact (sum_congr fun t => (product R (poly (e t).1) (fiber (e t).2)).mul_left (w t)).trans
      (Int.modEq_zero_iff_dvd.mpr h)

#print axioms verify
end Paper60.OggPort.Scan.Three.Circular
