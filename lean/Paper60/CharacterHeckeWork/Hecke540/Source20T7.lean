import Paper60.CharacterHeckeWork.Hecke640.Source20

/-! # Stage Hecke540: `T₇ E20 = 2 E20` on `S₂(Γ₀(20))`

`E20 = η(2τ)²η(10τ)²` (from `Hecke640.Source20`, imported, not copied). Here we certify its
`T₇`-eigenvalue: by Hecke510's `coeff_hecke` (`a_m(T₇ f) = a_{7m} + [7 ∣ m]·7·a_{m/7}` on
`S₂(Γ₀(20))`, `7 ∤ 20`) and the Sturm bound `6` on `Γ₀(20)` (`Hecke640.eq_of_coeff20`), it suffices
to check `a_{7n} + [7 ∣ n]·7·a_{n/7} = 2 aₙ` for `n ≤ 6` on the kernel jet `jet20` (coefficients up
to `q⁴²`, within the certified range `q¹¹⁶`). -/

namespace Paper60.CharacterHeckeWork.Hecke540

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke640
open Paper60.CharacterHeckeWork.Hecke510 (coeff_hecke coeffLin coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-- The `T₇`-relation `a_{7n} + [7 ∣ n]·7·a_{n/7} = 2 aₙ` through the Sturm bound `6`. -/
def HeckeListT7 (a : List ℤ) : Prop :=
  ∀ n : Fin 7, a.getD (7 * n) 0 + (if 7 ∣ (n : ℕ) then 7 * a.getD (n / 7) 0 else 0) =
    2 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeListT7 a) := by unfold HeckeListT7; infer_instance

theorem hecke7_jet20 : HeckeListT7 jet20 := by decide +kernel

theorem jet20_seven : jet20.getD 7 0 = 2 := by decide +kernel

theorem coeff_seven_E20 : (qExpansion 1 (E20 : ℍ → ℂ)).coeff 7 = 2 := by
  rw [coeff_E20 (by norm_num), jet20_seven]
  simp

/-- **`T₇ E20 = 2 E20`** on the actual `S₂(Γ₀(20))`. -/
theorem T7_E20 : heckeGamma0 20 7 E20 = (2 : ℂ) • E20 := by
  apply eq_of_coeff20
  intro n hn
  rw [← coeffLin_apply 20 n ((2 : ℂ) • E20), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_E20 (n := 7 * n) (by omega),
    coeff_E20 (n := n) (by omega), coeff_E20 (n := n / 7) (by omega)]
  have hk := hecke7_jet20 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h7
  · simp only [h7, ite_true] at hk
    exact_mod_cast hk
  · simp only [h7, ite_false] at hk
    exact_mod_cast hk

/-- Real-eigenvalue form, for `Hecke720.trace_sq_ge_of_eigen` / `Hecke1440.trace_sq_ge_of_two_eigen`. -/
theorem T7_E20_real : heckeGamma0 20 7 E20 = (((2 : ℝ)) : ℂ) • E20 := by
  rw [T7_E20]; norm_num

end Paper60.CharacterHeckeWork.Hecke540
