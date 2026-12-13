import Paper60.SectionEight.CentralMatrices24
import Paper60.SectionEight.CentralNormalizer
import Paper60.SectionEight.CentralRamification

/-! # The modular group is a self-normalizing Sylow 2-subgroup at level 24

The two nonconjugate deck transformations both have centralizer equal to
the modular subgroup of order 16. This subgroup is nonabelian, so its centre
has at most four elements. Any additional element of its normalizer would
have to move both deck transformations to the same third nonidentity element.
Hence the modular index is odd. The Hurwitz gap and triangle signatures then
leave five possible full orders.
-/

namespace Paper60.SectionEight.Central24

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Paper60.Analytic Paper60.ClaudeWork.CorollaryX1 X1Covers CentralCovers24
open Paper60.NearHurwitzWork

noncomputable section

local instance : CompactSpace X :=
  (X1Group 24).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X :=
  (X1Group 24).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

private abbrev F := MeromorphicFunction X

private theorem genus_field : TauCeti.genus ℂ F = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans genus_x1_24)

local instance : Finite (F ≃ₐ[ℂ] F) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [genus_field]; decide)

local instance : Finite (X1Aut 24) :=
  Finite.of_injective _ (PlaceStab.autField (X := X)).injective

theorem modular_card : Nat.card M = 16 := by
  change Nat.card {u : X1Aut 24 // IsModular u} = 16
  rw [card_modularAut_X1 24 (by decide) (by decide)]
  decide +kernel

/-- Only modular automorphisms normalize the modular subgroup. -/
theorem normalizer_modular :
    Subgroup.normalizer (M : Set (X1Aut 24)) = M := by
  obtain ⟨d, e, hd, he, -, -, hdC, heC, hne⟩ := two_decks
  exact CentralNormalizer.normalizer_eq M modular_card CentralMatrices24.noncommutative
    (fun h => by rw [h, orderOf_one] at hd; contradiction)
    (fun h => by rw [h, orderOf_one] at he; contradiction) hdC heC hne

/-- The order of the full group has exact 2-part 16. -/
theorem odd_modular_index : Odd M.index := by
  have h : ¬ 32 ∣ Nat.card (X1Aut 24) := by
    intro h32
    have := Sylow.prime_pow_dvd_card_normalizer (p := 2) (n := 4) h32 modular_card
    rw [normalizer_modular, modular_card] at this
    exact absurd this (by decide)
  have he : M.index * Nat.card M = Nat.card (X1Aut 24) := M.index_mul_card
  rw [modular_card] at he
  rw [Nat.odd_iff]
  omega

/-- The full analytic automorphism order at level 24 is one of 16, 48, 80, 144, 336. -/
theorem card_aut_mem :
    Nat.card (X1Aut 24) ∈ ({16, 48, 80, 144, 336} : Finset ℕ) := by
  have he : Nat.card (X1Aut 24) = Nat.card (F ≃ₐ[ℂ] F) :=
    Nat.card_congr (PlaceStab.autField (X := X)).toEquiv
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := F)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [genus_field]; decide)
  rw [← he, genus_field] at hgap
  have hg : 2 * (TauCeti.genus ℂ F : ℚ) - 2 = 8 := by rw [genus_field]; norm_num
  have h112 : Nat.card (F ≃ₐ[ℂ] F) ≠ 112 := card_ne_of_nil (X := X) (K := 8)
    [2,4,7,8,14,16,28,56,112] (mem_of_bounded (by decide) (by decide +kernel))
    (by decide +kernel) (by decide) (by decide) (by decide) hg
  have h176 : Nat.card (F ≃ₐ[ℂ] F) ≠ 176 := card_ne_of_nil (X := X) (K := 8)
    [2,4,8,11,16,22,44,88,176] (mem_of_bounded (by decide) (by decide +kernel))
    (by decide +kernel) (by decide) (by decide) (by decide) hg
  rw [← he] at h112 h176
  have hi : M.index * Nat.card M = Nat.card (X1Aut 24) := M.index_mul_card
  rw [modular_card] at hi
  have ho := Nat.odd_iff.mp odd_modular_index
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end

end Paper60.SectionEight.Central24
