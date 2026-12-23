import Paper60.X0Aut.ModularCount
import Paper60.Row96Hecke.Cover
import Paper60.NearHurwitzWork.GapChecks2

/-! The remaining base in the Table 1 row 37 descent. The modular group
has order 64, so it suffices to exclude four larger orders on X₀(96). -/
namespace Paper60.X0Aut.L96

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open NormalizerLean NormalizerLean.IndexComputation NearHurwitzWork

noncomputable section

abbrev H := gammaDelta 96 ⊤
abbrev X := Analytic.Curve H
abbrev K := MeromorphicFunction X
local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem k_genus : genus ℂ K = 9 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans Row96Hecke.base_genus)

local instance : Finite (K ≃ₐ[ℂ] K) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [k_genus]; decide)

local instance : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X) (Y := X)).injective

theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 64 :=
  card_modular_top 96 (by norm_num) 4 64 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem card_aut_mem :
    Nat.card (Analytic.Aut H) ∈ ({64, 128, 192, 320, 384} : Finset ℕ) := by
  have hc : Nat.card (Analytic.Aut H) = Nat.card (K ≃ₐ[ℂ] K) :=
    Nat.card_congr (MeromorphicComparison.comapEquiv (X := X) (Y := X))
  have gap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k_genus]; decide)
  rw [← hc, k_genus] at gap
  have h256 : Nat.card (Analytic.Aut H) ≠ 256 := by
    rw [hc]
    exact card_ne_of_nil (X := X) Dv256 mem_Dv256 triple_256_16
      (by norm_num) (by norm_num) (by norm_num) (by rw [k_genus]; norm_num)
  have hd := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at hd
  rw [modular_card] at hd
  have hp : 0 < Nat.card (Analytic.Aut H) := Nat.card_pos
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem all_modular_iff :
    (∀ a : Analytic.Aut H, Analytic.IsModular a) ↔ Nat.card (Analytic.Aut H) < 128 := by
  constructor
  · intro hm
    rw [← Nat.card_congr (Equiv.subtypeUnivEquiv hm), modular_card]
    decide
  · intro h a
    by_contra ha
    have hc := Finite.card_subtype_lt ha
    rw [modular_card] at hc
    have hmem := card_aut_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega

end
end Paper60.X0Aut.L96
