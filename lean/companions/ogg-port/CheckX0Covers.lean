import CheckFourierClassification
import CheckFourierForgetIff
import CheckLevel63Unramified
import Paper60.X0Batch.Cover69
import Paper60.X0Batch.Cover120
import Paper60.X0Batch.Ramified60

/-! # Three Table 1 covers on the arithmetic Fourier fields

The two unramified covers have genera g and 2g−1. For the cover at level 60
the genera are 7 and 15, and Riemann–Hurwitz gives a different of degree four.
All three maps below are the inclusions on Laurent series. -/

set_option autoImplicit false

namespace Paper60.X0Batch
open ModularCurve AlgebraicCurve OggPort OggHecke Paper60.Specialization
open ClaudeWork.DescentModular SectionEight

local notation "Qb" => AlgebraicClosure ℚ
local notation "F" n:max d:max => xHFunctionFieldBar n d
local notation "G" n:max d:max => (F n d ≃ₐ[Qb] F n d)

/-- The arithmetic automorphisms fixing the base field correspond exactly
to the analytic deck group. -/
theorem fourier_deck {N : ℕ} [NeZero N] {D E : Subgroup (ZMod N)ˣ} (h : D ≤ E)
    (ι : Qb →ₐ[ℚ] ℂ) (hx : 2 ≤ Analytic.genus (gammaDelta N D))
    (hy : 2 ≤ Analytic.genus (gammaDelta N E))
    (hc : Nat.card (DiamondDeck.group h) = 2)
    (hm : ∀ {d}, d ∈ DiamondDeck.group h → Analytic.IsModular d) :
    Nat.card {a : G N D // ∀ f : F N E, a (fourierForget N h f) = fourierForget N h f} = 2 ∧
      ∀ a : G N D, (∀ f : F N E, a (fourierForget N h f) = fourierForget N h f) →
        IsFourierModular N D ι a := by
  have he (a : G N D) :
      (∀ f : F N E, a (fourierForget N h f) = fourierForget N h f) ↔
        fourierAutEquiv N D ι hx a ∈ DiamondDeck.group h := by
    have e := fourierForget_commutes_iff N ι h rfl (forget h) (forget_ofQuotient h) hx hy a 1
    rw [map_one] at e
    exact e.symm
  exact ⟨(Nat.card_congr ((fourierAutEquiv N D ι hx).toEquiv.subtypeEquiv
    (q := fun u => u ∈ DiamondDeck.group h) he)).trans hc,
    fun a ha => (isFourierModular_iff N D ι hx a).mpr (hm ((he a).mp ha))⟩

private theorem unramified {N : ℕ} [NeZero N] {D : Subgroup (ZMod N)ˣ}
    (h : D ≤ ⊤) {g : ℕ} (hg : 2 ≤ g)
    (hx : Analytic.genus (gammaDelta N D) + 1 = 2 * g)
    (hy : Analytic.genus (gammaDelta N ⊤) = g) :
    finrankAlong Qb (fourierForget N h) = 2 ∧
      ∀ P : Place Qb (F N D), P.ramificationIndexAlong (fourierForget N h) = 1 := by
  apply unramified_double_of_genus _ (intermediateFourierFieldGenerators N ⊤).1
    (intermediateFourierFieldGenerators N D).1
  · rwa [genusFF_eq_analyticGenus, hy]
  · rwa [genusFF_eq_analyticGenus, genusFF_eq_analyticGenus, hy]

namespace Cover69

/-- Table 1, index 32. Every geometric place is unramified. -/
theorem fourier_cover :
    finrankAlong Qb (fourierForget 69 Da_le_Db) = 2 ∧
      ∀ P : Place Qb (F 69 Da), P.ramificationIndexAlong (fourierForget 69 Da_le_Db) = 1 :=
  unramified Da_le_Db (by decide) (by change Analytic.genus H + 1 = _; rw [genus_H])
    base_genus

theorem fourier_deck_group (ι : Qb →ₐ[ℚ] ℂ) :
    let π := fourierForget 69 Da_le_Db
    Nat.card {a : G 69 Da // ∀ f : F 69 Db, a (π f) = π f} = 2 ∧
      ∀ a : G 69 Da, (∀ f : F 69 Db, a (π f) = π f) → IsFourierModular 69 Da ι a :=
  fourier_deck Da_le_Db ι (by change 2 ≤ Analytic.genus H; rw [genus_H]; decide)
    (by change 2 ≤ Analytic.genus (gammaDelta 69 ⊤); rw [base_genus]; decide)
    card_deckGroup deck_modular

end Cover69

namespace Cover120

/-- Table 1, index 38. Every geometric place is unramified. -/
theorem fourier_cover :
    finrankAlong Qb (fourierForget 120 Da_le_Db) = 2 ∧
      ∀ P : Place Qb (F 120 Da), P.ramificationIndexAlong (fourierForget 120 Da_le_Db) = 1 :=
  unramified Da_le_Db (by decide) (by change Analytic.genus H + 1 = _; rw [genus_H])
    base_genus

theorem fourier_deck_group (ι : Qb →ₐ[ℚ] ℂ) :
    let π := fourierForget 120 Da_le_Db
    Nat.card {a : G 120 Da // ∀ f : F 120 Db, a (π f) = π f} = 2 ∧
      ∀ a : G 120 Da, (∀ f : F 120 Db, a (π f) = π f) → IsFourierModular 120 Da ι a :=
  fourier_deck Da_le_Db ι (by change 2 ≤ Analytic.genus H; rw [genus_H]; decide)
    (by change 2 ≤ Analytic.genus (gammaDelta 120 ⊤); rw [base_genus]; decide)
    card_deckGroup deck_modular

end Cover120

namespace Ramified60

local notation "π" => fourierForget 60 Da_le_top
local notation "X" => xHFunctionFieldBar 60 Da
local notation "Y" => xHFunctionFieldBar 60 ⊤

noncomputable section

local instance : Algebra Y X := algebraAlong π
local instance : IsScalarTower Qb Y X := isScalarTower_along π

private theorem finite_extension : Module.Finite Y X := by
  have hx : TauCeti.IsFunctionField Qb X := (intermediateFourierFieldGenerators 60 Da).1
  have hy : TauCeti.IsFunctionField Qb Y := (intermediateFourierFieldGenerators 60 ⊤).1
  have : Algebra.IsAlgebraic Y X := hy.isAlgebraic_of_isFunctionField hx
  have : Algebra.EssFiniteType Qb X := hx.essFiniteType
  have : Algebra.EssFiniteType Y X := Algebra.EssFiniteType.of_comp Qb Y X
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

attribute [local instance] finite_extension

private theorem degree_of_genera {k E L : Type} [Field k] [IsAlgClosed k]
    [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Module.Finite E L] [CharZero E]
    (hy : TauCeti.IsFunctionField k E) (hx : TauCeti.IsFunctionField k L)
    (gy : genusFF k E = 7) (gx : genusFF k L = 15) :
    Module.finrank E L = 2 ∧ TauCeti.Divisor.degree (TauCeti.Divisor.different k L hy) = 4 := by
  have hdeg : 2 ≤ Module.finrank E L := by
    have hpos := Module.finrank_pos (R := E) (M := L)
    by_contra! h
    have hb : Function.Bijective (IsScalarTower.toAlgHom k E L) :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (by omega : Module.finrank E L = 1)
    have := genusFF_eq_of_algEquiv (AlgEquiv.ofBijective (IsScalarTower.toAlgHom k E L) hb)
    omega
  rw [genusFF_eq_genus hx] at gx
  rw [genusFF_eq_genus hy] at gy
  have h := TauCeti.hurwitz_genus_formula hy hx TauCeti.isIntegrallyClosedIn_of_isAlgClosed
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  rw [Module.finrank_self, gx, gy] at h
  have hd := TauCeti.Divisor.degree_different_nonneg k L hy
  norm_num at h
  omega

/-- Table 1, index 29. The different is computed for the inclusion on Laurent series. -/
theorem fourier_cover :
    finrankAlong Qb π = 2 ∧
      TauCeti.Divisor.degree (TauCeti.Divisor.different Qb X
        (intermediateFourierFieldGenerators 60 ⊤).1) = 4 := by
  have hx : TauCeti.IsFunctionField Qb X := (intermediateFourierFieldGenerators 60 Da).1
  have hy : TauCeti.IsFunctionField Qb Y := (intermediateFourierFieldGenerators 60 ⊤).1
  have gx : genusFF Qb X = 15 := (genusFF_eq_analyticGenus 60 Da).trans genus_H
  have gy : genusFF Qb Y = 7 := (genusFF_eq_analyticGenus 60 ⊤).trans base_genus
  exact degree_of_genera hy hx gy gx

end
end Ramified60

#print axioms Ramified60.fourier_cover
#print axioms fourier_deck
#print axioms Cover69.fourier_cover
#print axioms Cover69.fourier_deck_group
#print axioms Cover120.fourier_cover
#print axioms Cover120.fourier_deck_group
end Paper60.X0Batch
