import CheckRow16Realization
import Paper60.Row40Hecke.MinusVanishing

/-! Table 1, row 16. The four explicit forms on the minus space supply the
last Hecke identity in the Frobenius separation argument at 7. -/

set_option autoImplicit false

namespace Paper60

open ModularCurve OggPort Row40Hecke

/-- All 64 automorphisms of the genus-nine intermediate curve at level 40
are modular. The subgroup is the actual zero-based row 16 of Table 1. -/
theorem table1_row16_genus_full_aut :
    let r := NormalizerLean.Table1.entries (16 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 9 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 64 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  ⟨NearHurwitzWork.L40a.genus_H, Realization.row16_of_vanishing Minus.T7X_minus⟩

/-- The order and modularity statement on the arithmetic Fourier field,
for every embedding of the algebraic closure of the rationals into ℂ. -/
theorem table1_row16_fourier_full_aut (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    let r := NormalizerLean.Table1.entries (16 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    let K := xHFunctionFieldBar r.level r.subgroup
    Nat.card (K ≃ₐ[AlgebraicClosure ℚ] K) = 64 ∧
      ∀ a : K ≃ₐ[AlgebraicClosure ℚ] K, IsFourierModular r.level r.subgroup ι a :=
  Realization.row16_fourier_of_vanishing ι Minus.T7X_minus

#print axioms table1_row16_genus_full_aut
#print axioms table1_row16_fourier_full_aut

end Paper60
