import Paper60.NearHurwitzWork.Row39Group
import Paper60.NearHurwitzWork.Row39Orbit
import Paper60.X0Batch.Level128

/-! The numerical and group-theoretic steps for the ordinary curve X₀(128). -/

namespace Paper60.OpusFour.X128

open Paper60.NearHurwitzWork

def D384 : List ℕ := [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384]

theorem mem_D384 : ∀ x, 2 ≤ x → x ∣ 384 → x ∈ D384 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_384_16 : ∀ a ∈ D384, ∀ b ∈ D384, ∀ c ∈ D384,
    384 / a + 384 / b + 384 / c + 16 = 384 →
      a ∈ [2,3,8] ∧ b ∈ [2,3,8] ∧ c ∈ [2,3,8] := by
  decide +kernel

theorem triple_384_16_once : ∀ a ∈ D384, ∀ b ∈ D384, ∀ c ∈ D384,
    384 / a + 384 / b + 384 / c + 16 = 384 →
      ¬ (a = 8 ∧ b = 8) ∧ ¬ (a = 8 ∧ c = 8) ∧ ¬ (b = 8 ∧ c = 8) := by
  decide +kernel

/-- Adjoining a central factor of order two lets the row 39 argument apply
with just 33 commuting elements and five conjugates on the ordinary curve. -/
theorem centralizer_gap {A : Type*} [Group A] [Finite A] (hA : Nat.card A = 384)
    (G : Subgroup A) (hG : Nat.card G = 128) (z c a : A) (hc : c = a * z * a⁻¹)
    {ι : Type} [Finite ι] (hι : 33 ≤ Nat.card ι)
    (f : ι → A) (hf : Function.Injective f) (hfG : ∀ i, f i ∈ G)
    (hfz : ∀ i, f i * z = z * f i)
    {κ : Type} [Finite κ] (hκ : 5 ≤ Nat.card κ)
    (g : κ → A) (hgG : ∀ i, g i ∈ G)
    (hg : Function.Injective fun i => g i * c * (g i)⁻¹) : False := by
  let B := Multiplicative (ZMod 2)
  have hB : Nat.card B = 2 := by
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hAB : Nat.card (A × B) = 768 := by rw [Nat.card_prod, hA, hB]
  have hGB : Nat.card (G.prod (⊤ : Subgroup B)) = 256 := by
    rw [Nat.card_congr (G.prodEquiv (⊤ : Subgroup B)).toEquiv, Nat.card_prod, hG, Subgroup.card_top, hB]
  refine false_of_conj_centralizer_gap hAB _ hGB (z, 1) (c, 1) (a, 1)
    (by simp [hc]) (ι := ι × B) (by rw [Nat.card_prod, hB]; omega)
    (fun i => (f i.1, i.2)) ?_ (fun i => ⟨hfG i.1, Subgroup.mem_top _⟩) ?_
    hκ (fun i => (g i, 1)) (fun i => ⟨hgG i, Subgroup.mem_top _⟩) ?_
  · exact fun _ _ he => Prod.ext (hf (congrArg Prod.fst he)) (congrArg (Prod.snd (α := A) (β := B)) he)
  · intro i
    exact Prod.ext (hfz i.1) (by simp)
  · exact fun _ _ he => hg (congrArg Prod.fst he)

end Paper60.OpusFour.X128
