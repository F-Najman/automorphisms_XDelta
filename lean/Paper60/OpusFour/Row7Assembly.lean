import Paper60.OpusFour.Ramified28
import Paper60.OpusFour.IndexTwoDescent
import Paper60.OpusFour.Separation
import Paper60.AutomorphismTables

/-! # Table 1, row 7: the normality implication from a Frobenius realization at 3

`X = X_Δ(28)`, `Δ = ⟨−1, 19⟩ = {1, 3, 9, 19, 25, 27}`, genus 4, a double cover of `X₀(28)`
(genus 2) with ramification degree 2 (`Ramified28`). The packet (`spectra.tsv`) predicts on
`S₂(Γ_Δ(28))`, with `p = 3 ∈ Δ` (so `⟨3⟩ = 1`): `T₃ = −2` on `δ = 1` and `T₃ = 0` on `δ = −1`.
These identities are not proved here (item R7b: no eta basis of the minus space at 28).

* `row7_commute`: the separation step. The plus root −2 has square prime to 3
  (`Separation.commute_of_frobenius_equivariant` with `E = 1`).
* `row7_of_frobenius_realization`: if every automorphism of `X₀(28)` is modular and the Frobenius
  hypotheses hold for a representation in which a nontrivial automorphism over `X₀(28)` acts as
  `δ`, then `X_Δ(28)` has exactly 8 automorphisms, all modular. The deck transformation is
  `⟨5⟩` (`IndexTwoDescent.deck_eq`), and commuting automorphisms descend
  (`IndexTwoDescent.all_modular_of_commute`).

Both the base hypothesis (item G28) and the Frobenius hypotheses are inputs. -/

namespace Paper60.OpusFour.Row7

open Analytic ClaudeWork.DescentModular Yang37.Descent
open TauCeti TauCeti.RiemannSurface MeromorphicFunction CongruenceSubgroup Paper60.OpusFour
open scoped MatrixGroups

noncomputable section

section Separation

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {Γ : Type*} [Group Γ] [Finite Γ] (G H ε : Module.End K V) (ρ : Γ →* Module.End K V)
  (σ : Γ ≃* Γ) (δ₀ : Γ)

/-- Row 7: `p = 3 ∈ Δ`, so `E = 1`; plus annihilator `X + 2`. -/
theorem row7_commute (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 3 = 0) (hε2 : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hplus : ∀ x, ε x = x → (H + 2 : Module.End K V) x = 0)
    (hδ : ρ δ₀ = ε ∨ ρ δ₀ = -ε) (g : Γ) : Commute g δ₀ := by
  refine Separation.commute_of_frobenius_equivariant 3 (by norm_num) [-2] (by decide) G H ε 1
    ρ σ δ₀ hfaith heq hGH hGε hHε (Or.inl rfl) (by rw [mul_one]; exact_mod_cast hq) hε2 hzero
    (fun x hx ↦ ?_) hδ g
  rw [← hplus x hx]
  congr 1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  push_cast
  noncomm_ring

end Separation

local instance : CompactSpace (Analytic.Curve (gammaDelta 28 Ramified28.Da)) :=
  (gammaDelta 28 Ramified28.Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType (Analytic.Curve (gammaDelta 28 Ramified28.Da)) :=
  (gammaDelta 28 Ramified28.Da).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem k_genus :
    TauCeti.genus ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta 28 Ramified28.Da))) = 4 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Analytic.Curve (gammaDelta 28 Ramified28.Da))).trans
      Ramified28.genus_H)

instance finiteFieldAut :
    Finite (MeromorphicFunction (Analytic.Curve (gammaDelta 28 Ramified28.Da)) ≃ₐ[ℂ]
      MeromorphicFunction (Analytic.Curve (gammaDelta 28 Ramified28.Da))) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [k_genus]; decide)

instance finiteAut : Finite (Aut (gammaDelta 28 Ramified28.Da)) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv
    (X := Analytic.Curve (gammaDelta 28 Ramified28.Da))
    (Y := Analytic.Curve (gammaDelta 28 Ramified28.Da))).injective

/-- The unit `5`, outside `Δ`. -/
def u5 : (ZMod 28)ˣ := ZMod.unitOfCoprime 5 (by decide)

theorem u5_not_mem : u5 ∉ Ramified28.Da := by
  rw [Ramified28.mem_Da_iff]
  decide

/-- **Table 1, row 7, from a Frobenius realization at 3 and the base.** -/
theorem row7_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (hbase : ∀ v : Aut (gammaDelta 28 ⊤), IsModular v)
    (G H δ : Module.End K V) (ρ : Aut (gammaDelta 28 Ramified28.Da) →* Module.End K V)
    (σ : Aut (gammaDelta 28 Ramified28.Da) ≃* Aut (gammaDelta 28 Ramified28.Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 3 = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → (H + 2 : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → H x = 0)
    {e : Aut (gammaDelta 28 Ramified28.Da)}
    (he : ∀ x, forget IndexTwoDescent.le_top' (e x) = forget IndexTwoDescent.le_top' x)
    (he1 : e ≠ 1) (hρe : ρ e = δ) :
    Analytic.genus (gammaDelta 28 Ramified28.Da) = 4 ∧
      Nat.card (Aut (gammaDelta 28 Ramified28.Da)) = 8 ∧
      ∀ u : Aut (gammaDelta 28 Ramified28.Da), IsModular u := by
  obtain rfl := IndexTwoDescent.deck_eq Ramified28.neg_one_mem_Da Ramified28.Da_index u5_not_mem
    he he1
  have hmod : ∀ u : Aut (gammaDelta 28 Ramified28.Da), IsModular u :=
    IndexTwoDescent.all_modular_of_commute Ramified28.neg_one_mem_Da Ramified28.Da_index
      u5_not_mem hbase fun u ↦ row7_commute G H δ ρ σ _ hfaith heq hGH hGδ hHδ hq hδ2 hminus
        hplus (Or.inl hρe) u
  refine ⟨Ramified28.genus_H, ?_, hmod⟩
  have hc : Nat.card {u : Aut (gammaDelta 28 Ramified28.Da) // IsModular u} = 8 := by
    have h := Paper60.table1_modularAutomorphisms (7 : Fin 42)
    exact h
  rw [← hc]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

end

end Paper60.OpusFour.Row7

#print axioms Paper60.OpusFour.Row7.row7_commute
#print axioms Paper60.OpusFour.Row7.row7_of_frobenius_realization
