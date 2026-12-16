import Paper60.OpusFour.Ramified44
import Paper60.OpusFour.IndexTwoDescent
import Paper60.OpusFour.Separation4
import Paper60.AutomorphismTables

/-! # Table 1, row 19: the normality implication from a Frobenius realization at 3

`X = X_Δ(44)`, `Δ = ⟨−1, 7⟩ = {1, 5, 7, 9, 19, 25, 35, 37, 39, 43}`, genus 8, a double cover of
`X₀(44)` (genus 4) with ramification degree 2 (`Ramified44`). The packet (`spectra.tsv`) predicts
on `S₂(Γ_Δ(44))`, with `p = 3 ∉ Δ` (so `⟨3⟩ = δ`): `(T₃ − 1)(T₃ + 1) = 0` on `δ = 1` and
`T₃² = −3` on `δ = −1`. These identities are not proved here (item R19b: only three plus eta
forms at 44).

* `Separation.row19_commute` (`Separation4`): the power separation. The minus trace does not
  vanish; the roots `s` of `W² − 3W + 9` satisfy `s³ = −27`, and the plus roots of
  `W² + 5W + 9` have no power equal to a power of `s` (`isCoprime_A3_S3`).
* `row19_of_frobenius_realization`: if every automorphism of `X₀(44)` is modular and the
  Frobenius hypotheses hold for a representation in which a nontrivial automorphism over `X₀(44)`
  acts as `δ`, then `X_Δ(44)` has exactly 8 automorphisms, all modular. The deck transformation
  is `⟨3⟩` (`IndexTwoDescent.deck_eq`), and commuting automorphisms descend
  (`IndexTwoDescent.all_modular_of_commute`).

Both the base hypothesis and the Frobenius hypotheses are inputs. -/

namespace Paper60.OpusFour.Row19

open Analytic ClaudeWork.DescentModular Yang37.Descent
open TauCeti TauCeti.RiemannSurface MeromorphicFunction CongruenceSubgroup Paper60.OpusFour
open scoped MatrixGroups

noncomputable section


local instance : CompactSpace (Analytic.Curve (gammaDelta 44 Ramified44.Da)) :=
  (gammaDelta 44 Ramified44.Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType (Analytic.Curve (gammaDelta 44 Ramified44.Da)) :=
  (gammaDelta 44 Ramified44.Da).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem k_genus :
    TauCeti.genus ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta 44 Ramified44.Da))) = 8 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Analytic.Curve (gammaDelta 44 Ramified44.Da))).trans
      Ramified44.genus_H)

instance finiteFieldAut :
    Finite (MeromorphicFunction (Analytic.Curve (gammaDelta 44 Ramified44.Da)) ≃ₐ[ℂ]
      MeromorphicFunction (Analytic.Curve (gammaDelta 44 Ramified44.Da))) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [k_genus]; decide)

instance finiteAut : Finite (Aut (gammaDelta 44 Ramified44.Da)) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv
    (X := Analytic.Curve (gammaDelta 44 Ramified44.Da))
    (Y := Analytic.Curve (gammaDelta 44 Ramified44.Da))).injective

/-- The unit `3`, outside `Δ`. -/
def u3 : (ZMod 44)ˣ := ZMod.unitOfCoprime 3 (by decide)

theorem u3_not_mem : u3 ∉ Ramified44.Da := by
  rw [Ramified44.mem_Da_iff]
  decide

/-- **Table 1, row 19, from a Frobenius realization at 3 and the base.** -/
theorem row19_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (hbase : ∀ v : Aut (gammaDelta 44 ⊤), IsModular v)
    (G H δ : Module.End K V) (ρ : Aut (gammaDelta 44 Ramified44.Da) →* Module.End K V)
    (σ : Aut (gammaDelta 44 Ramified44.Da) ≃* Aut (gammaDelta 44 Ramified44.Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 3 * δ = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → ((H - 1) * (H + 1) : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → (H ^ 2 + 3 : Module.End K V) x = 0)
    {e : Aut (gammaDelta 44 Ramified44.Da)}
    (he : ∀ x, forget IndexTwoDescent.le_top' (e x) = forget IndexTwoDescent.le_top' x)
    (he1 : e ≠ 1) (hρe : ρ e = δ) :
    Analytic.genus (gammaDelta 44 Ramified44.Da) = 8 ∧
      Nat.card (Aut (gammaDelta 44 Ramified44.Da)) = 8 ∧
      ∀ u : Aut (gammaDelta 44 Ramified44.Da), IsModular u := by
  obtain rfl := IndexTwoDescent.deck_eq Ramified44.neg_one_mem_Da Ramified44.Da_index u3_not_mem
    he he1
  have hmod : ∀ u : Aut (gammaDelta 44 Ramified44.Da), IsModular u :=
    IndexTwoDescent.all_modular_of_commute Ramified44.neg_one_mem_Da Ramified44.Da_index
      u3_not_mem hbase fun u ↦ Separation.row19_commute G H δ ρ σ _ hfaith heq hGH hGδ hHδ hq
        hδ2 hminus hplus (Or.inl hρe) u
  refine ⟨Ramified44.genus_H, ?_, hmod⟩
  have hc : Nat.card {u : Aut (gammaDelta 44 Ramified44.Da) // IsModular u} = 8 := by
    have h := Paper60.table1_modularAutomorphisms (19 : Fin 42)
    exact h
  rw [← hc]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

end

end Paper60.OpusFour.Row19

#print axioms Paper60.OpusFour.Row19.row19_of_frobenius_realization
