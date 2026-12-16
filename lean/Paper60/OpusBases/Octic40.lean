import Paper60.OpusFour.MobiusReduction

/-! A finite certificate for the proposed level-40 octic. The identification with
the compact curve and the lifting of the roots are separate obligations. -/
namespace Paper60.OpusBases.Octic40
open OpusFour OpusFour.Mobius

set_option maxHeartbeats 6000000
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def roots : List (ZMod 29) := [5, 6, 9, 13, 16, 20, 23, 24]

theorem roots_ok : roots.Nodup ∧ ∀ z ∈ roots, z ^ 8 + 8*z ^ 6 - 2*z ^ 4 + 8*z ^ 2 + 1 = 0 := by
  decide +kernel

theorem stab : Sextics.stabCount roots = 8 := by decide +kernel

theorem count : stabCountF roots = 8 := by
  unfold roots
  rw [← Sextics.stabCount_eq_stabCountF]
  exact stab

theorem images_bound : (images roots).ncard ≤ 8 :=
  (ncard_images_le (5 : ZMod 29) 6 9 [13, 16, 20, 23, 24] roots_ok.1).trans count.le

theorem lift_bound {A K : Type*} [CommRing A] [Field K] [DecidableEq K]
    (ι : A →+* K) (hi : Function.Injective ι) (φ : A →+* ZMod 29)
    (a b c : A) (rest : List A) (hr : (a :: b :: c :: rest).map φ = roots) :
    (images ((a :: b :: c :: rest).map ι)).ncard ≤ 8 := by
  have hn : ((a :: b :: c :: rest).map φ).Nodup := hr.symm ▸ roots_ok.1
  have h := ncard_images_le_reduction ι hi φ a b c rest hn
  rwa [hr, count] at h

theorem conic {K : Type*} [CommRing K] (a b c : K)
    (h : a*b + a*c - 2*b*c - c^2 = 0) : (b+c)*(b+c-a) = b^2 := by
  linear_combination -h

#print axioms roots_ok
#print axioms stab
#print axioms count
#print axioms images_bound
#print axioms lift_bound
#print axioms conic
end Paper60.OpusBases.Octic40
