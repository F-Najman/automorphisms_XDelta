import SectionEightFiveSeries
import Mathlib.Algebra.Ring.GeomSum

/-! # Long Eisenstein expansions for the trace at 23

Sum over the two residue classes of contributing divisors. For each divisor
the contribution from its multiples is one finite geometric progression.
-/

set_option autoImplicit false
namespace Paper60.OggPort.Scan.Inert
open Mixed Three.Packed Finset

private def geom (R : ℤ) (K d : ℕ) : ℤ :=
  if d = 0 then 0 else
    let x := R^d
    x * ((x^(K/d) - 1) / (x-1))

private theorem geom_eq (R : ℤ) (K d : ℕ) (h : 1 < R) :
    geom R K d = Five.multiples R K d := by
  by_cases hd : d = 0
  · simp [geom, hd, Five.multiples]
  unfold geom Five.multiples
  rw [ite_eq_right hd]
  dsimp only
  have hn := sub_ne_zero.mpr (one_lt_pow₀ h hd).ne'
  rw [← geom_sum_mul, Int.mul_ediv_cancel _ hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_succ', ← pow_mul, Nat.mul_comm d]

private theorem blocks (N b : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ range (b*N), f d = ∑ j ∈ range b, ∑ a ∈ range N, f (j*N+a) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

variable {N : ℕ} [NeZero N]

def fast (R : ℤ) (K : ℕ) (i : ZMod N) : ℤ :=
  beta i + 2 * (N : ℤ) * ∑ j ∈ range (K/N+1),
    (geom R K (j*N+i.val) - geom R K (j*N+(-i).val))

theorem fast_eq (R : ℤ) (K : ℕ) (h : 1 < R) (i : ZMod N) :
    fast R K i = pack R (K+1) (fourier i) := by
  rw [← Five.series_eq]
  unfold fast Five.series
  congr 2
  have hlt : K < (K/N+1)*N :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mp (Nat.lt_succ_self _)
  let f := fun d => delta i d * Five.multiples R K d
  have hs : ∑ d ∈ range (K+1), f d = ∑ d ∈ range ((K/N+1)*N), f d := by
    refine sum_subset (range_mono hlt) ?_
    intro d _ hd
    have hh : K < d := by simp only [mem_range] at hd; omega
    simp [f, Five.multiples, Nat.div_eq_of_lt hh]
  rw [hs, blocks]
  refine sum_congr rfl fun j _ => ?_
  have eq (a : ℕ) (ha : a ∈ range N) : f (j*N+a) =
      (if i.val = a then Five.multiples R K (j*N+a) else 0) -
      (if (-i).val = a then Five.multiples R K (j*N+a) else 0) := by
    have he (z : ZMod N) : (↑a : ZMod N) = z ↔ z.val = a := by
      constructor
      · rintro rfl
        exact ZMod.val_natCast_of_lt (mem_range.mp ha)
      · intro hz
        rw [← hz, ZMod.natCast_zmod_val]
    simp only [f, delta, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
      zero_add, neg_eq_iff_eq_neg, he, sub_mul, ite_mul, one_mul, zero_mul]
  rw [sum_congr rfl eq, sum_sub_distrib, sum_ite_eq, sum_ite_eq,
    ite_eq_left (mem_range.mpr i.val_lt), ite_eq_left (mem_range.mpr (-i).val_lt),
    geom_eq _ _ _ h, geom_eq _ _ _ h]

#print axioms fast_eq

end Paper60.OggPort.Scan.Inert
