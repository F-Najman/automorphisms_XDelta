import CheckOpusFourRemaining
import Paper60.OpusBases.T1R19.Hecke
import Paper60.OpusBases.X44.Classification

/-! # Table 1, row 19 (zero based): X_Δ(44) has exactly 8 automorphisms, all modular

X = X_Δ(44), Δ = ⟨−1, 7⟩, genus 8, a ramified double cover of X₀(44). `row19_of_cusp_tests`
(`CheckOpusFourRemaining`) reduces the row to two inputs:

* `hbase`: every automorphism of X₀(44) is modular. This is `OpusBases.X44.full44`
  (X₀(44) has genus 4 and exactly 12 automorphisms, all modular).
* `CuspTests 44 Ramified44.Da Row19.u3 3 ((X − 1)(X + 1)) (X² + 3)`: on the native S₂(Γ_Δ(44)),
  with D = ⟨3⟩ and T = T₃, `(T − 1)(T + 1) = 0` where `D = 1` and `T² + 3 = 0` where `D = −1`.
  This is `OpusBases.T1R19.cusp_tests`: the D = 1 eigenspace is spanned by the basis
  (η₁²η₁₁², η₂²η₂₂², η₄²η₄₄², 44a) of S₂(Γ₀(44)), on which T₃ = diag(−1, −1, −1, 1); the D = −1
  eigenspace is spanned by four eta quotients with character (44/·), on which T₃² = −3. Both
  spans are certified by sample coefficients and the bound dim S₂(Γ_Δ(44)) ≤ 8 (canonical
  coordinates and Clifford's theorem). -/

set_option autoImplicit false

namespace Paper60.OpusFour

open Polynomial

/-- **The two Hecke tests at 3 for Table 1, row 19.** -/
theorem table1_row19_hecke_tests :
    CuspTests 44 Ramified44.Da Row19.u3 3 ((X - 1) * (X + 1)) (X ^ 2 + 3) :=
  OpusBases.T1R19.cusp_tests

/-- **Table 1, row 19.** X_Δ(44), Δ = ⟨−1, 7⟩, has genus 8 and exactly 8 automorphisms, all
modular. -/
theorem table1_row19_full_aut :
    let r := NormalizerLean.Table1.entries (19 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 8 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  row19_of_cusp_tests OpusBases.X44.full44.2.2 table1_row19_hecke_tests

#print axioms table1_row19_hecke_tests
#print axioms table1_row19_full_aut

end Paper60.OpusFour
