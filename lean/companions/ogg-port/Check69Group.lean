import Check69Degree
import Check69Normalizer
import Paper60.OpusFour.TgapBases
import Paper60.OpusBases.After56.Reduce

/-! The two good-prime bounds and the action on the degree-four quotient.
Check69Action proves the geometric inputs. Check69Reduction supplies the two counts. -/

namespace Paper60.OpusBases.X69
open Model Pencil

noncomputable section

abbrev Aut69 := L ≃ₐ[ℂ] L
local instance : Finite Aut69 := X0Batch.finite_fieldAut X0Batch.Cover69.base_genus (by decide)

def deck : Subgroup Aut69 where
  carrier := {g | g t = t}
  mul_mem' := by
    intro g h hg hh
    change g (h t) = t
    change h t = t at hh
    rwa [hh]
  one_mem' := rfl
  inv_mem' := by
    intro g hg
    change g.symm t = t
    exact g.symm_apply_eq.mpr (Eq.symm hg)

local notation "ι" => algebraMap ℂ L

/-- Only required on the normalizer of the stabilizer of t. -/
def PreservesPencil : Prop :=
  ∀ g ∈ Subgroup.normalizer (deck : Set Aut69),
    ∃ a b c d u v : ℂ, a*d - b*c ≠ 0 ∧
      (ι c * t + ι d) * g t = ι a * t + ι b ∧
      (∀ x y, quartic (a*x + b*y) (c*x + d*y) = u * quartic x y) ∧
      (∀ x y, sextic (a*x + b*y) (c*x + d*y) = v * sextic x y)

theorem no_extra_coset (hp : PreservesPencil) (g : Aut69)
    (hg : g ∈ Subgroup.normalizer (deck : Set Aut69)) (hs : g^2 ∈ deck) : g ∈ deck := by
  obtain ⟨a,b,c,d,u,v,det,h,h4,h6⟩ := hp g hg
  change g t = t
  by_contra hn
  rw [sq] at hs
  change g (g t) = t at hs
  have hh := congrArg g h
  simp only [map_mul, map_add, AlgEquiv.commutes, hs] at hh
  have ht : ι (a+d) * (g t - t) = 0 := by
    rw [map_add]
    linear_combination h - hh
  have he : a + d = 0 :=
    (map_eq_zero_iff ι (algebraMap ℂ L).injective).mp
      ((mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hn))
  have hd : d = -a := by linear_combination he
  subst d
  apply no_extra_involution a b c u v
  · intro hm
    apply det
    linear_combination -hm
  · simpa only [neg_mul, ← sub_eq_add_neg] using h4
  · simpa only [neg_mul, ← sub_eq_add_neg] using h6

/-- Every two-power order larger than four is impossible under the
two stated geometric inputs, including 8 and 16. -/
theorem order_of_two_power (hdeg : Nat.card deck = 4) (hp : PreservesPencil)
    (h2 : IsPGroup 2 Aut69) : Nat.card Aut69 = 4 := by
  by_cases he : deck = ⊤
  · rwa [he, Subgroup.card_top] at hdeg
  obtain ⟨g, hg, ho, hs⟩ := normalizer_step deck h2 he
  exact (ho (no_extra_coset hp g hg hs)).elim

/-- Apply the bound at 41 first, since 17 divides the candidate 68. -/
theorem full69_of_reductions (hdeg : Nat.card deck = 4) (hp : PreservesPencil)
    (h17 : ¬17 ∣ Nat.card Aut69 → Nat.card Aut69 ∣ 12*16)
    (h41 : Nat.card Aut69 ∣ 40*40) : X0Batch.Full 69 7 4 := by
  have hn : ¬17 ∣ Nat.card Aut69 := fun h =>
    (by decide : ¬17 ∣ 40*40) (dvd_trans h h41)
  have hd : Nat.card Aut69 ∣ 2^6 := Nat.dvd_gcd (h17 hn) h41
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  apply X0Batch.full_of_card_eq X0Batch.Cover69.base_genus (by decide)
    OpusFour.TgapBases.modular69
  exact (X0Batch.card_aut_eq_card_fieldAut (N := 69)).trans
    (order_of_two_power hdeg hp (IsPGroup.of_card hk))

end
end Paper60.OpusBases.X69
#print axioms Paper60.OpusBases.X69.no_extra_coset
#print axioms Paper60.OpusBases.X69.order_of_two_power
#print axioms Paper60.OpusBases.X69.full69_of_reductions
