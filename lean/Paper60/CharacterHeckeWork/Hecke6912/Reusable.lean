import Paper60.CharacterHeckeWork.Hecke720.Multiplicity

/-! # Reusable strict trace test from one eigenform (any source level, any prime)

Generalises `Hecke720.gamma0_T7_sq_gt_of_36` (source 36, `p = 7`) to an arbitrary source.
If `M ∣ N`, `p ∤ N` is prime and `f ∈ S₂(Γ₀(M))` is a nonzero `Tₚ`-eigenform with real eigenvalue
`a`, then `Hecke720.trace_sq_ge_of_eigen` gives `a² · τ(N/M) ≤ Re tr(Tₚ² | S₂(Γ₀(N)))`.
So the strict test `(p+1)² < Re tr(Tₚ² | S₂(Γ₀(N)))` follows once `(p+1)² < a² · τ(N/M)`.

`gamma0_Tp_sq_gt_of_eigen_int` takes an integer eigenvalue and a **natural-number** side
condition. For concrete `N, M, p, a` that condition closes by `decide`. -/

namespace Paper60.CharacterHeckeWork.Hecke6912

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720

noncomputable section

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- **Strict trace test from one eigenform and its degeneracy images (real eigenvalue).** -/
theorem gamma0_Tp_sq_gt_of_eigen (hMN : M ∣ N) {p : ℕ} [NeZero p] (hp : p.Prime)
    (hpN : p.Coprime N) {f : SH (Gamma0 M)} (hf : f ≠ 0) {a : ℝ}
    (hTf : heckeGamma0 M p f = (a : ℂ) • f)
    (hbound : ((p : ℝ) + 1) ^ 2 < a ^ 2 * ((N / M).divisors.card : ℝ)) :
    ((p : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re :=
  lt_of_lt_of_le hbound (trace_sq_ge_of_eigen hMN hp hpN hf hTf).1

/-- **Strict trace test, integer eigenvalue, decidable side condition.**
`(p+1)² < |a|² · τ(N/M)` in `ℕ` (closable by `decide` for concrete data). -/
theorem gamma0_Tp_sq_gt_of_eigen_int (hMN : M ∣ N) {p : ℕ} [NeZero p] (hp : p.Prime)
    (hpN : p.Coprime N) {f : SH (Gamma0 M)} (hf : f ≠ 0) {a : ℤ}
    (hTf : heckeGamma0 M p f = (a : ℂ) • f)
    (hbound : (p + 1) ^ 2 < a.natAbs ^ 2 * (N / M).divisors.card) :
    ((p : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re := by
  have hTf' : heckeGamma0 M p f = (((a : ℝ)) : ℂ) • f := by
    rw [hTf]; norm_cast
  refine gamma0_Tp_sq_gt_of_eigen hMN hp hpN hf hTf' ?_
  have hsq : ((a : ℝ)) ^ 2 = ((a.natAbs ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hsq]
  exact_mod_cast hbound

end

end Paper60.CharacterHeckeWork.Hecke6912
