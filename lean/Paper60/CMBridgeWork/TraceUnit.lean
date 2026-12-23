import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.Padics.Complex
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Cardinality

/-! # A unit at the varying prime via the trace pairing

For a fixed number field, take a prime p away from the discriminant.
If an algebraic integer is a nonunit at every p-adic embedding, every
entry of the matrix Tr(bᵢ a bⱼ) is divisible by p. Its determinant is the
discriminant times the norm of a. A nonunit at a second prime therefore
contradicts the archimedean bound (p+1)^d for p large compared to the degree.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open NumberField Algebra Module Matrix
open scoped NumberField Classical nonZeroDivisors
noncomputable section
namespace Paper60.CMBridgeWork.TraceUnit

variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime]


private theorem integral_norm_le (a : 𝓞 K) (σ : K →ₐ[ℚ] PadicAlgCl p) :
    ‖σ (a : K)‖ ≤ 1 :=
  IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
    ((show IsIntegral ℤ (a : K) from a.property).map σ.toRingHom.toIntAlgHom)

private theorem dvd_of_cast_lt (z : ℤ) (h : ‖(z : PadicAlgCl p)‖ < 1) : (p : ℤ) ∣ z := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap'] at h
  exact Padic.norm_intCast_lt_one_iff.mp h

private theorem trace_dvd (a : 𝓞 K)
    (h : ∀ σ : K →ₐ[ℚ] PadicAlgCl p, ‖σ (a : K)‖ < 1) (b : 𝓞 K) :
    (p : ℤ) ∣ Algebra.trace ℤ (𝓞 K) (a * b) := by
  apply dvd_of_cast_lt
  have he : ((Algebra.trace ℤ (𝓞 K) (a * b) : ℤ) : PadicAlgCl p) =
      ∑ σ : K →ₐ[ℚ] PadicAlgCl p, σ ((a*b : 𝓞 K) : K) := by
    rw [← trace_eq_sum_embeddings]
    have hloc := Algebra.trace_localization ℤ (Rₘ := ℚ) (Sₘ := K) ℤ⁰ (a*b)
    rw [hloc]
    simp
  rw [he]
  have hne : (Finset.univ : Finset (K →ₐ[ℚ] PadicAlgCl p)).Nonempty :=
    ⟨IsAlgClosed.lift, Finset.mem_univ _⟩
  obtain ⟨σ,_,hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (f := fun σ : K →ₐ[ℚ] PadicAlgCl p => σ ((a*b : 𝓞 K) : K)) hne
  refine hle.trans_lt ?_
  change ‖σ ((a : K) * (b : K))‖ < 1
  rw [map_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (integral_norm_le b σ)).trans_lt (h σ)

theorem pow_dvd_norm (a : 𝓞 K) (hp : p.Coprime (NumberField.discr K).natAbs)
    (h : ∀ σ : K →ₐ[ℚ] PadicAlgCl p, ‖σ (a : K)‖ < 1) :
    p ^ finrank ℚ K ∣ (Algebra.norm ℤ a).natAbs := by
  let b := RingOfIntegers.basis K
  let T := Algebra.traceMatrix ℤ b * Algebra.leftMulMatrix b a
  have e (i j) : T i j = Algebra.trace ℤ (𝓞 K) (a * (b i * b j)) := by
    calc
      _ = Algebra.traceForm ℤ (𝓞 K) (b i) (a*b j) := by
        conv_rhs => rw [← b.sum_repr (a*b j)]
        simp only [T,Matrix.mul_apply,Algebra.leftMulMatrix_eq_repr_mul, Algebra.traceMatrix_apply,
          map_sum,map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [Algebra.traceForm_apply,mul_left_comm]
  have hd (i j) : (p : ℤ) ∣ T i j := by rw [e]; exact trace_dvd a h _
  choose m hm using hd
  have ht : T = (p : ℤ) • Matrix.of m := Matrix.ext (fun i j => hm i j)
  have he : NumberField.discr K * Algebra.norm ℤ a = (p : ℤ) ^ finrank ℚ K * (Matrix.of m).det := by
    have hc := (Module.finrank_eq_card_basis b).symm.trans (RingOfIntegers.rank K)
    rw [← hc, Algebra.norm_eq_matrix_det b, NumberField.discr, Algebra.discr, ← Matrix.det_mul,
      show Algebra.traceMatrix ℤ b * Algebra.leftMulMatrix b a = T from rfl, ht,det_smul]
  have hm' := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hm'
  exact (hp.pow_left _).dvd_of_dvd_mul_left ⟨_,hm'⟩


private theorem norm_int_prod (E : Type) [Field E] [CharZero E] [IsAlgClosed E]
    (a : 𝓞 K) :
    (Algebra.norm ℤ a : E) = ∏ σ : K →ₐ[ℚ] E, σ (a : K) := by
  rw [← Algebra.norm_eq_prod_embeddings]
  have hloc := Algebra.norm_localization ℤ (Rₘ := ℚ) (Sₘ := K) ℤ⁰ a
  rw [hloc]
  simp

private theorem dvd_norm_of_lt (a : 𝓞 K)
    (σ : K →ₐ[ℚ] PadicAlgCl p) (h : ‖σ (a : K)‖ < 1) :
    p ∣ (Algebra.norm ℤ a).natAbs := by
  apply Int.natCast_dvd.mp
  apply dvd_of_cast_lt
  rw [norm_int_prod, _root_.norm_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ)]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun τ _ => integral_norm_le a τ))).trans_lt h

theorem norm_le_of_conjugates (a : 𝓞 K) {B : ℕ} (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (a : K)‖ ≤ (B : ℝ)) :
    (Algebra.norm ℤ a).natAbs ≤ B ^ finrank ℚ K := by
  have he : ((Algebra.norm ℤ a).natAbs : ℝ) = ‖(Algebra.norm ℤ a : ℂ)‖ := by simp
  have hle : ((Algebra.norm ℤ a).natAbs : ℝ) ≤ (B : ℝ) ^ finrank ℚ K := by
    rw [he,norm_int_prod,_root_.norm_prod]
    simpa [AlgHom.card] using (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun σ : K →ₐ[ℚ] ℂ =>
      ‖σ (a : K)‖) (g := fun _ => (B : ℝ)) (fun _ _ => norm_nonneg _) (fun σ _ => h σ))
  exact_mod_cast hle

private theorem bound {d : ℕ} (hp : 2^d < p) : (p+1)^d < 2 * p^d := by
  have h : (p+1)^d ≤ p^d + ∑ i ∈ Finset.range d, 1^ (d-i) * p^i * d.choose i := by
    rw [add_pow, Finset.sum_range_succ]
    simp [mul_comm,add_comm]
  cases d with
  | zero => simp
  | succ d =>
    have h1 : (∑ i ∈ Finset.range (d+1), 1^ (d+1-i) * p^i * (d+1).choose i) ≤
        p^d * 2^(d+1) := by
      rw [← Nat.sum_range_choose (d+1),Finset.mul_sum]
      apply le_trans (b := ∑ i ∈ Finset.range (d+1), p^d * (d+1).choose i)
      · apply Finset.sum_le_sum
        intro i hi
        rw [one_pow,one_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Fact.out (p:=p.Prime)).pos
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      rw [Finset.sum_range_succ _ (d+1)]
      exact Nat.le_add_right _ _
    have hh := Nat.mul_lt_mul_of_pos_left hp (pow_pos (Fact.out (p:=p.Prime)).pos d)
    rw [← pow_succ] at hh
    omega

/-- A nonzero integer of a fixed number field, nonunit at a place above
two and with all conjugates bounded by p+1, is a unit somewhere above p. -/
theorem exists_unit_embedding (a : 𝓞 K) (ha : a ≠ 0)
    (hp : p.Coprime (NumberField.discr K).natAbs) (hne : p ≠ 2)
    (hb : 2 ^ finrank ℚ K < p)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (a : K)‖ ≤ (p : ℝ) + 1)
    (τ : K →ₐ[ℚ] PadicAlgCl 2) (ht : ‖τ (a : K)‖ < 1) :
    ∃ σ : K →ₐ[ℚ] PadicAlgCl p, ‖σ (a : K)‖ = 1 := by
  by_contra! hno
  have hv := pow_dvd_norm a hp (fun σ => lt_of_le_of_ne (integral_norm_le a σ) (hno σ))
  have h₂ := dvd_norm_of_lt a τ ht
  have hc : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp h).symm)
  have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr ha))
    ((hc.pow_right _).mul_dvd_of_dvd_of_dvd h₂ hv)
  have hhi := norm_le_of_conjugates (B := p+1) a (by simpa using h)
  exact (bound hb).not_ge (hlo.trans hhi)

end Paper60.CMBridgeWork.TraceUnit
end
