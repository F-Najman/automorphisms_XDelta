import Paper60.Row40Hecke.Cover
import Paper60.Row40Hecke.Normality

/-! # Row 16 from a Frobenius realization at 7

The stage-2 reduction `row16_of_normal` needs normality of the order-two deck group of X → Y.
This file supplies normality from a faithful Frobenius-equivariant representation of Aut(X) satisfying
the hypotheses of `Normality.commute_of_frobenius_equivariant`, with the deck transformation acting as
E². All of these are explicit inputs. Realizing them on the Tate module of the good reduction at 7 and
proving the δ-space identities there are not part of this file. -/

namespace Paper60.Row40Hecke

open Paper60.Analytic

/-- A central nontrivial deck transformation makes the deck group normal. -/
theorem deckGroup_normal_of_central {d : Aut (gammaDelta 40 Da)} (hd : d ∈ deckGroup) (hd1 : d ≠ 1)
    (hc : ∀ g : Aut (gammaDelta 40 Da), Commute g d) : deckGroup.Normal := by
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

/-- **Table 1, row 16, from a Frobenius realization at 7.** Given a faithful representation of
Aut(X) over a characteristic-zero field with:
- Frobenius-twisted equivariance;
- commuting F, H, E with F² − HF + 7E = 0 and E⁴ = 1;
- the two δ-space identities;
- a nontrivial deck transformation acting as E²;

X has exactly 64 analytic automorphisms, all modular. -/
theorem row16_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (F H E : Module.End K V) (ρ : Aut (gammaDelta 40 Da) →* Module.End K V)
    (σ : Aut (gammaDelta 40 Da) ≃* Aut (gammaDelta 40 Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (hFH : Commute F H) (hFE : Commute F E) (hHE : Commute H E)
    (hq : F ^ 2 - H * F + 7 * E = 0) (hE : E ^ 4 = 1)
    (hplus : ∀ x, (E ^ 2) x = x →
      ((E ^ 3 * H ^ 2 - 4) * (E ^ 3 * H ^ 2 - 16) : Module.End K V) x = 0)
    (hminus : ∀ x, (E ^ 2) x = -x → H x = 0)
    {d : Aut (gammaDelta 40 Da)} (hd : d ∈ deckGroup) (hd1 : d ≠ 1) (hρd : ρ d = E ^ 2) :
    Nat.card (Aut (gammaDelta 40 Da)) = 64 ∧ ∀ u : Aut (gammaDelta 40 Da), IsModular u :=
  row16_of_normal (deckGroup_normal_of_central hd hd1 fun g ↦
    Normality.commute_of_frobenius_equivariant F H E ρ σ d hfaith heq hFH hFE hHE hq hE hplus
      hminus hρd g)

end Paper60.Row40Hecke
