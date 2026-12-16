import CheckFullLevel
import Paper60.OpusFour.X128Full
import Paper60.OpusFour.Table2Status

/-! Full geometric automorphism groups of the Fourier fields for X₀(128)
and the ten currently resolved entries in Table 2. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60.OpusFour
open ModularCurve AlgebraicCurve OggPort
local notation "Qb" => AlgebraicClosure ℚ

theorem X0_128_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 128 ⊤
    genusFF Qb K = 9 ∧ Nat.card (K ≃ₐ[Qb] K) = 128 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 128 ⊤ ι a := by
  obtain ⟨hg, hc, hm⟩ := X0_128_full_aut
  have h2 := (by decide : 2 ≤ 9).trans hg.ge
  exact ⟨(Specialization.genusFF_eq_analyticGenus 128 ⊤).trans hg,
    (card_fourierAut_eq_analytic 128 ⊤ h2).trans hc,
    (fourier_all_modular_iff 128 ⊤ ι h2).mpr hm⟩

/-- On the eight full-level rows and rows 5 and 15, every automorphism
over the algebraic closure is modular and the order is the table entry. -/
theorem table2_geometric_orders (ι : Qb →ₐ[ℚ] ℂ) (i : Fin 28)
    (hi : i ∈ FullLevel.TableTwo.provedRows ∪ table2Full) :
    let r := NormalizerLean.Table2.entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let L := xHFunctionFieldBar r.level r.subgroup
    Nat.card (L ≃ₐ[Qb] L) = r.normalizerIndex ∧
      ∀ a : L ≃ₐ[Qb] L, IsFourierModular r.level r.subgroup ι a := by
  rcases Finset.mem_union.mp hi with hi | hi
  · exact FullLevel.TableTwo.geometric_orders ι i hi
  simp only [table2Full, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have h2 := (by decide : 2 ≤ 19).trans Table2Row5.genus_H.ge
    exact ⟨(card_fourierAut_eq_analytic 98 Table2Row5.Da h2).trans table2_row5_full.1,
      (fourier_all_modular_iff 98 Table2Row5.Da ι h2).mpr table2_row5_full.2⟩
  · have h2 := (by decide : 2 ≤ 46).trans Table2Row15.genus_H.ge
    exact ⟨(card_fourierAut_eq_analytic 162 Table2Row15.Da h2).trans table2_row15_full.1,
      (fourier_all_modular_iff 162 Table2Row15.Da ι h2).mpr table2_row15_full.2⟩

#print axioms X0_128_fourier_full_aut
#print axioms table2_geometric_orders

end Paper60.OpusFour
