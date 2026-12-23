import CheckFullLevel
import Paper60.OpusFour.X128Full
import Paper60.BasesIntegration

/-! Full geometric automorphism groups of the Fourier fields for X₀(128)
and the seventeen resolved entries in Table 2. -/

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

/-- The arithmetic automorphism group at each settled Table 2 entry. -/
theorem table2_geometric_orders (ι : Qb →ₐ[ℚ] ℂ) (i : Fin 28)
    (hi : i ∈ OpusBases.table2ProvedRows) :
    let r := NormalizerLean.Table2.entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    let L := xHFunctionFieldBar r.level r.subgroup
    Nat.card (L ≃ₐ[Qb] L) = r.normalizerIndex ∧
      ∀ a : L ≃ₐ[Qb] L, IsFourierModular r.level r.subgroup ι a := by
  intro r
  let : NeZero r.level := ⟨r.level_ne_zero⟩
  obtain ⟨hg, hc, hm⟩ := OpusBases.table2_analytic_orders i hi
  exact ⟨(card_fourierAut_eq_analytic r.level r.subgroup hg).trans hc,
    (fourier_all_modular_iff r.level r.subgroup ι hg).mpr hm⟩

#print axioms X0_128_fourier_full_aut
#print axioms table2_geometric_orders

end Paper60.OpusFour
