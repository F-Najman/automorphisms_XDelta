import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Separable

/-! # Semisimplicity from the Hecke relation at 127

Let F and H be commuting endomorphisms of one vector space over a field of characteristic
zero with F² − HF + 127 = 0 and H(H − 8)(H + 16) = 0. Then F is annihilated by the separable
sextic (X² + 127)(X² − 8X + 127)(X² + 16X + 127), hence F is semisimple.

This is a reusable implication. Applying it to Frobenius on a Tate module requires the
Eichler–Shimura relation, the transfer of the cubic identity, and the commutation, which are
not proved here. -/

namespace Paper60.Level63.HeckeAt127

open Polynomial

/-- The sextic whose roots are the possible Frobenius eigenvalues at 127. -/
noncomputable def sextic (K : Type*) [Field K] : K[X] :=
  (X ^ 2 + 127) * (X ^ 2 - 8 * X + 127) * (X ^ 2 + 16 * X + 127)

/-- An integral Bézout identity for the sextic and its derivative, computed with Sage
(`xgcd` over ℚ, cleared by the denominator 2¹⁴·3⁴·7·37·127⁴). -/
private theorem bezout (K : Type*) [Field K] :
    (6686994 * X ^ 4 + 18095888 * X ^ 3 - 448136306 * X ^ 2 - 6756847040 * X + 33662042912) *
        sextic K +
      (-1114499 * X ^ 5 - 4501980 * X ^ 4 - 13414682 * X ^ 3 + 677047160 * X ^ 2 -
          5383608867 * X + 158597424740) * derivative (sextic K) =
      C (89416899355262976 : K) := by
  have hd : derivative (sextic K) =
      6 * X ^ 5 + 40 * X ^ 4 + 1012 * X ^ 3 + 6096 * X ^ 2 + 64262 * X + 129032 := by
    have hs : sextic K =
        X ^ 6 + 8 * X ^ 5 + 253 * X ^ 4 + 2032 * X ^ 3 + 32131 * X ^ 2 + 129032 * X + 2048383 := by
      rw [sextic]
      ring
    rw [hs]
    simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X, derivative_ofNat,
      zero_mul, zero_add, mul_one, map_natCast]
    push_cast
    ring
  rw [hd, sextic, show C (89416899355262976 : K) = 89416899355262976 from map_ofNat C _]
  ring

theorem sextic_separable (K : Type*) [Field K] [CharZero K] : (sextic K).Separable := by
  have hD : (89416899355262976 : K) ≠ 0 := by exact_mod_cast (by decide : (89416899355262976 : ℕ) ≠ 0)
  refine ⟨C (89416899355262976 : K)⁻¹ *
      (6686994 * X ^ 4 + 18095888 * X ^ 3 - 448136306 * X ^ 2 - 6756847040 * X + 33662042912),
    C (89416899355262976 : K)⁻¹ *
      (-1114499 * X ^ 5 - 4501980 * X ^ 4 - 13414682 * X ^ 3 + 677047160 * X ^ 2 -
        5383608867 * X + 158597424740), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, bezout, ← C_mul, inv_mul_cancel₀ hD, C_1]

/-- The Hecke relation at 127 and the cubic for the Hecke operator force semisimplicity. -/
theorem semisimple_of_hecke127 {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (F H : Module.End K V) (hFH : Commute F H)
    (hq : F ^ 2 - H * F + 127 = 0) (hc : H * (H - 8) * (H + 16) = 0) : F.IsSemisimple := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (sextic_separable K).squarefree
  have e0 : F ^ 2 + 127 = H * F := by
    rw [← sub_eq_zero, ← hq]
    abel
  have e8 : F ^ 2 - 8 * F + 127 = (H - 8) * F := by
    rw [sub_mul, ← e0]
    abel
  have e16 : F ^ 2 + 16 * F + 127 = (H + 16) * F := by
    rw [add_mul, ← e0]
    abel
  have c8 : Commute F (H - 8) := hFH.sub_right (Commute.ofNat_right F 8)
  have c16 : Commute (F * F) (H + 16) :=
    (hFH.add_right (Commute.ofNat_right F 16)).mul_left (hFH.add_right (Commute.ofNat_right F 16))
  simp only [sextic, map_mul, map_add, map_sub, aeval_X_pow, aeval_X, map_ofNat]
  rw [e0, e8, e16]
  calc H * F * ((H - 8) * F) * ((H + 16) * F)
      = H * (F * (H - 8)) * F * ((H + 16) * F) := by simp only [mul_assoc]
    _ = H * ((H - 8) * F) * F * ((H + 16) * F) := by rw [c8.eq]
    _ = H * (H - 8) * ((F * F) * (H + 16)) * F := by simp only [mul_assoc]
    _ = H * (H - 8) * ((H + 16) * (F * F)) * F := by rw [c16.eq]
    _ = H * (H - 8) * (H + 16) * (F * F * F) := by simp only [mul_assoc]
    _ = 0 := by rw [hc, zero_mul]

end Paper60.Level63.HeckeAt127
