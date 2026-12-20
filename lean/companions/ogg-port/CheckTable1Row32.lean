import CheckOpusFourRemaining
import Paper60.OpusBases.T1R32.Hecke

/-! # Table 1, row 32 (zero based): the Hecke tests at 11 for X_Δ(69)

X = X_Δ(69), Δ = ⟨−1, 44⟩, genus 13, an unramified double cover of X₀(69) (genus 7) with relative
diamond δ = ⟨2⟩. `row32_of_cusp_tests` (`CheckOpusFourRemaining`) reduces the row to two inputs:

* `hbase`: every automorphism of X₀(69) is modular (proved separately; it is kept as a
  hypothesis of `table1_row32_full_aut_of_base`).
* `CuspTests 69 X0Batch.Cover69.Da Row32.d2 11 ((X − 4)(X² + 6X + 4)) X`: on the native
  S₂(Γ_Δ(69)), with D = ⟨2⟩ and T = T₁₁, `(T − 4)(T² + 6T + 4) = 0` where `D = 1` and `T = 0`
  where `D = −1`. This is `OpusBases.T1R32.cusp_tests`: the D = 1 eigenspace is spanned by the
  coordinates `X69.y` of S₂(Γ₀(69)) (y₀ = 69a with a₁₁ = 4; T₁₁ has characteristic polynomial
  (x − 4)³(x² + 6x + 4)² there); the D = −1 eigenspace (character χ₆₉ = (−3/·)(−23/·)) is spanned
  by W₁F₁, W₁F₂₃, W₃F₁, W₃F₂₃, U₃(W₁F₁), U₃(W₁F₂₃), with W₁ = η(τ)η(23τ), W₃ = W₁(3τ) and
  F₁ = 6E₁^{1,(−3/·)}(τ), F₂₃ = F₁(23τ), on which T₁₁ vanishes. Both spans are certified by
  sample coefficients and the bound dim S₂(Γ_Δ(69)) ≤ 13 (canonical coordinates and Clifford's
  theorem). -/

set_option autoImplicit false

namespace Paper60.OpusFour

open Polynomial

/-- **The two Hecke tests at 11 for Table 1, row 32.** -/
theorem table1_row32_hecke_tests :
    CuspTests 69 X0Batch.Cover69.Da Row32.d2 11 ((X - 4) * (X ^ 2 + 6 * X + 4)) X :=
  OpusBases.T1R32.cusp_tests

/-- **Table 1, row 32, given the base X₀(69).** If every automorphism of X₀(69) is modular, then
X_Δ(69), Δ = ⟨−1, 44⟩, has genus 13 and exactly 8 automorphisms, all modular. -/
theorem table1_row32_full_aut_of_base
    (hbase : ∀ a : Analytic.Aut (gammaDelta 69 ⊤), Analytic.IsModular a) :
    let r := NormalizerLean.Table1.entries (32 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 13 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  row32_of_cusp_tests hbase table1_row32_hecke_tests

#print axioms table1_row32_hecke_tests
#print axioms table1_row32_full_aut_of_base

end Paper60.OpusFour
