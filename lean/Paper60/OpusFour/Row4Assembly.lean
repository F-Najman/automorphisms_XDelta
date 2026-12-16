import Paper60.OpusFour.Ramified26
import Paper60.OpusFour.IndexTwoDescent
import Paper60.OpusFour.Separation
import Paper60.AutomorphismTables

/-! # Table 1, row 4: the normality implication from a Frobenius realization at 11

`X = X_Δ(26)`, `Δ = ⟨−1, 17⟩ = {1, 3, 9, 17, 23, 25}`, genus 4, a double cover of `X₀(26)`
(genus 2) ramified at the two elliptic points (`Ramified26`). The packet (`spectra.tsv`) predicts
on `S₂(Γ_Δ(26))`, with `p = 11 ∉ Δ` (so `⟨11⟩ = δ`): `(T₁₁ − 6)(T₁₁ + 2) = 0` on `δ = 1` and
`T₁₁ = 0` on `δ = −1`. These identities are not proved here (item R4b: no eta basis of the minus
space at 26).

* `row4_commute`: the separation step. The plus roots 6 and −2 have squares prime to 11, so
  every automorphism commutes with the one acting as `δ` (`Separation.commute_of_frobenius_equivariant`
  with `E = δ`).
* `row4_of_frobenius_realization`: if every automorphism of `X₀(26)` is modular and the Frobenius
  hypotheses hold for a representation in which a nontrivial automorphism over `X₀(26)` acts as
  `δ`, then `X_Δ(26)` has exactly 8 automorphisms, all modular. The deck transformation is
  `⟨11⟩` (`IndexTwoDescent.deck_eq`), and commuting automorphisms descend
  (`IndexTwoDescent.all_modular_of_commute`, which allows the branch points).

Both the base hypothesis and the Frobenius hypotheses are inputs. -/

namespace Paper60.OpusFour.Row4

open Analytic ClaudeWork.DescentModular Yang37.Descent
open TauCeti TauCeti.RiemannSurface MeromorphicFunction CongruenceSubgroup Paper60.OpusFour
open scoped MatrixGroups

noncomputable section

section Separation

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {Γ : Type*} [Group Γ] [Finite Γ] (G H ε : Module.End K V) (ρ : Γ →* Module.End K V)
  (σ : Γ ≃* Γ) (δ₀ : Γ)

/-- Row 4: `p = 11 ∉ Δ`, so `E = ε`; plus annihilator `(X − 6)(X + 2)`. -/
theorem row4_commute (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 11 * ε = 0) (hε2 : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hplus : ∀ x, ε x = x → ((H - 6) * (H + 2) : Module.End K V) x = 0)
    (hδ : ρ δ₀ = ε ∨ ρ δ₀ = -ε) (g : Γ) : Commute g δ₀ := by
  refine Separation.commute_of_frobenius_equivariant 11 (by norm_num) [6, -2] (by decide) G H ε ε
    ρ σ δ₀ hfaith heq hGH hGε hHε (Or.inr rfl) (by exact_mod_cast hq) hε2 hzero (fun x hx ↦ ?_)
    hδ g
  rw [Separation.prod_two, ← hplus x hx]
  congr 1
  push_cast
  noncomm_ring

end Separation

local instance : CompactSpace (Analytic.Curve (gammaDelta 26 Ramified26.Da)) :=
  (gammaDelta 26 Ramified26.Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType (Analytic.Curve (gammaDelta 26 Ramified26.Da)) :=
  (gammaDelta 26 Ramified26.Da).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem k_genus :
    TauCeti.genus ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta 26 Ramified26.Da))) = 4 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Analytic.Curve (gammaDelta 26 Ramified26.Da))).trans
      Ramified26.genus_H)

instance finiteFieldAut :
    Finite (MeromorphicFunction (Analytic.Curve (gammaDelta 26 Ramified26.Da)) ≃ₐ[ℂ]
      MeromorphicFunction (Analytic.Curve (gammaDelta 26 Ramified26.Da))) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [k_genus]; decide)

instance finiteAut : Finite (Aut (gammaDelta 26 Ramified26.Da)) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv
    (X := Analytic.Curve (gammaDelta 26 Ramified26.Da))
    (Y := Analytic.Curve (gammaDelta 26 Ramified26.Da))).injective

/-- The unit `11`, outside `Δ`. -/
def u11 : (ZMod 26)ˣ := ZMod.unitOfCoprime 11 (by decide)

theorem u11_not_mem : u11 ∉ Ramified26.Da := by
  rw [Ramified26.mem_Da_iff]
  decide

/-- **Table 1, row 4, from a Frobenius realization at 11 and the base.** -/
theorem row4_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (hbase : ∀ v : Aut (gammaDelta 26 ⊤), IsModular v)
    (G H δ : Module.End K V) (ρ : Aut (gammaDelta 26 Ramified26.Da) →* Module.End K V)
    (σ : Aut (gammaDelta 26 Ramified26.Da) ≃* Aut (gammaDelta 26 Ramified26.Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 11 * δ = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → ((H - 6) * (H + 2) : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → H x = 0)
    {e : Aut (gammaDelta 26 Ramified26.Da)}
    (he : ∀ x, forget IndexTwoDescent.le_top' (e x) = forget IndexTwoDescent.le_top' x)
    (he1 : e ≠ 1) (hρe : ρ e = δ) :
    Analytic.genus (gammaDelta 26 Ramified26.Da) = 4 ∧
      Nat.card (Aut (gammaDelta 26 Ramified26.Da)) = 8 ∧
      ∀ u : Aut (gammaDelta 26 Ramified26.Da), IsModular u := by
  obtain rfl := IndexTwoDescent.deck_eq Ramified26.neg_one_mem_Da Ramified26.Da_index u11_not_mem
    he he1
  have hmod : ∀ u : Aut (gammaDelta 26 Ramified26.Da), IsModular u :=
    IndexTwoDescent.all_modular_of_commute Ramified26.neg_one_mem_Da Ramified26.Da_index
      u11_not_mem hbase fun u ↦ row4_commute G H δ ρ σ _ hfaith heq hGH hGδ hHδ hq hδ2 hminus
        hplus (Or.inl hρe) u
  refine ⟨Ramified26.genus_H, ?_, hmod⟩
  have hc : Nat.card {u : Aut (gammaDelta 26 Ramified26.Da) // IsModular u} = 8 := by
    have h := Paper60.table1_modularAutomorphisms (4 : Fin 42)
    exact h
  rw [← hc]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hmod)).symm

end

end Paper60.OpusFour.Row4

#print axioms Paper60.OpusFour.Row4.row4_commute
#print axioms Paper60.OpusFour.Row4.row4_of_frobenius_realization
