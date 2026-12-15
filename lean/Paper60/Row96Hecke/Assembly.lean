import Paper60.Row96Hecke.Cover
import Paper60.Row96Hecke.Normality
import Paper60.Row96Hecke.Hecke5

/-! # Row 37 from a Frobenius realization at 5

`row37_of_normal` needs normality of the order-two deck group of X_Δ(96) → X₀(96) and modularity
of every automorphism of X₀(96). This file supplies normality from a faithful Frobenius-equivariant
representation of Aut(X) satisfying the hypotheses of `Normality.commute_of_frobenius_equivariant`,
with the deck transformation acting as δ. The cusp-form identities behind those hypotheses are
`T5X_plus` and `T5X_minus`. Their transfer to the Tate module of the good reduction at 5 and the
modularity of Aut(X₀(96)) are explicit inputs, not proved here. -/

namespace Paper60.Row96Hecke

open Paper60.Analytic

/-- A central nontrivial deck transformation makes the deck group normal. -/
theorem deckGroup_normal_of_central {d : Aut (gammaDelta 96 Da)} (hd : d ∈ deckGroup) (hd1 : d ≠ 1)
    (hc : ∀ g : Aut (gammaDelta 96 Da), Commute g d) : deckGroup.Normal := by
  have hcard : Nat.card deckGroup = 2 := card_deckGroup
  refine ⟨fun n hn g ↦ ?_⟩
  by_cases hn1 : n = 1
  · rw [hn1, mul_one, mul_inv_cancel]
    exact deckGroup.one_mem
  · have hu := (Nat.card_eq_two_iff' (1 : deckGroup)).mp hcard
    have hnd : (⟨n, hn⟩ : deckGroup) = ⟨d, hd⟩ :=
      hu.unique (fun h ↦ hn1 (congrArg Subtype.val h)) (fun h ↦ hd1 (congrArg Subtype.val h))
    have hnd' : n = d := congrArg Subtype.val hnd
    rw [hnd', (hc g).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact hd

/-- **Table 1, row 37, from a Frobenius realization at 5 and modularity of Aut(X₀(96)).** Given a
faithful representation of Aut(X) over a characteristic-zero field with Frobenius-twisted
equivariance, commuting F, H, δ with F² − HF + 5 = 0 and δ² = 1, the two δ-space identities, and a
nontrivial deck transformation acting as δ, and if every automorphism of X₀(96) is modular, then
X_Δ(96) has exactly 128 analytic automorphisms, all modular. -/
theorem row37_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (F H δ : Module.End K V) (ρ : Aut (gammaDelta 96 Da) →* Module.End K V)
    (σ : Aut (gammaDelta 96 Da) ≃* Aut (gammaDelta 96 Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (hFH : Commute F H) (hFδ : Commute F δ) (hHδ : Commute H δ)
    (hq : F ^ 2 - H * F + 5 = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → (H ^ 2 - 4 : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → H x = 0)
    {d : Aut (gammaDelta 96 Da)} (hd : d ∈ deckGroup) (hd1 : d ≠ 1) (hρd : ρ d = δ)
    (hbase : ∀ v : Aut (gammaDelta 96 Db), IsModular v) :
    Nat.card (Aut (gammaDelta 96 Da)) = 128 ∧ ∀ u : Aut (gammaDelta 96 Da), IsModular u :=
  row37_of_normal (deckGroup_normal_of_central hd hd1 fun g ↦
    Normality.commute_of_frobenius_equivariant F H δ ρ σ d hfaith heq hFH hFδ hHδ hq hδ2 hplus
      hminus hρd g) hbase

/-- The cusp-form counterpart of `hplus`: (T₅² − 4) vanishes on δ = 1 in S₂(Γ_Δ(96)). -/
theorem T5X_sq_sub_four (f : SX) (hf : delta f = f) : (T5X ^ 2 - 4 : Module.End ℂ SX) f = 0 := by
  rw [LinearMap.sub_apply, pow_two, Module.End.mul_apply, T5X_plus f hf]
  change (4 : ℂ) • f - ((4 : ℕ) : Module.End ℂ SX) f = 0
  rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, sub_self]

end Paper60.Row96Hecke
