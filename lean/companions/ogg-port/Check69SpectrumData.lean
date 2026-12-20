import Check69SpectrumRatio

/-! The two auxiliary primes and their residue-field Frobenius roots. -/
namespace Paper60.X69.Spectrum

open Polynomial
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
abbrev I := Fin 5

def a17 : I → ℤ := ![4,3,3,-5,-5]
def b17 : I → ℤ := ![0,1,-1,1,-1]
def a41 : I → ℤ := ![2,1,1,-2,-2]
def b41 : I → ℤ := ![0,2,-2,4,-4]

/-- At each auxiliary prime we list the two roots for each trace.
Their fourth powers distinguish distinct roots. -/
theorem good_norm {q : ℕ} [Fact q.Prime] (p : ℤ)
    (a b : I → ℤ) (r : ZMod q) (hr : r^2 = 5) (swap : I → I)
    (x y : I → ZMod q) (hp : (p : ZMod q) ≠ 0)
    (hs : ∀ i, x i + y i = (a i : ZMod q) + b i*r ∧
       x (swap i) + y (swap i) = (a i : ZMod q) - b i*r ∧ x i*y i = (p : ZMod q))
    (h4 : ∀ i j, (x i ^4 = x j ^4 → x i = x j) ∧ (x i ^4 = y j ^4 → x i = y j) ∧
       (y i ^4 = x j ^4 → y i = x j) ∧ (y i ^4 = y j ^4 → y i = y j))
    (i j : I) :
    Good ((normRatio p (a i) (b i) (a j) (b j)).map (Int.castRingHom (ZMod q))) := by
  rw [normRatio_map, normRatio_factor _ _ _ _ _ r hr]
  simp only [Int.coe_castRingHom]
  apply Good.mul
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h4 i j
    exact good_ratio (hs i).1 (hs j).1 (hs i).2.2 (hs j).2.2 hp h₁ h₂ h₃ h₄
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h4 (swap i) (swap j)
    exact good_ratio (hs i).2.1 (hs j).2.1 (hs (swap i)).2.2 (hs (swap j)).2.2 hp h₁ h₂ h₃ h₄

def swap : I → I := ![0,2,1,4,3]

local instance : Fact (Nat.Prime 389) := ⟨by decide⟩
local instance : Fact (Nat.Prime 419) := ⟨by decide⟩

theorem data17 (i j : I) :
    Good ((normRatio 17 (a17 i) (b17 i) (a17 j) (b17 j)).map (Int.castRingHom (ZMod 389))) :=
  good_norm 17 a17 b17 86 (by decide) swap ![156,385,132,187,129] ![237,93,174,283,169]
    (by decide) (by decide +kernel) (by decide +kernel) i j

theorem data41 (i j : I) :
    Good ((normRatio 41 (a41 i) (b41 i) (a41 j) (b41 j)).map (Int.castRingHom (ZMod 419))) :=
  good_norm 41 a41 b41 41 (by decide) swap ![331,228,360,248,324] ![90,274,397,333,348]
    (by decide) (by decide +kernel) (by decide +kernel) i j

theorem small389 : ∀ n < 389, n ∣ 389 - 1 → n.totient ≤ 8 → n ∣ 4 := by decide +kernel
theorem small419 : ∀ n < 419, n ∣ 419 - 1 → n.totient ≤ 8 → n ∣ 4 := by decide +kernel

variable {K : Type*} [Field K] [CharZero K]

def s17 (r : K) (i : I) : K := a17 i + b17 i * r
def s41 (r : K) (i : I) : K := a41 i + b41 i * r

theorem ratios17 {r : K} (hr : r^2 = 5) (i j : I) {x y : K}
    (hx : x^2 - s17 r i * x + 17 = 0) (hy : y^2 - s17 r j * y + 17 = 0)
    (hfin : IsOfFinOrder (x/y)) : (x/y)^1 = 1 := by
  have h := IsPrimitiveRoot.orderOf (x/y)
  have he := ratio_order_one (q := 389) (by decide) small389 (orderOf_pos_iff.mpr hfin)
    h _ (normRatio_degree _ _ _ _ _)
    (ratio_norm_root 17 (a17 i) (b17 i) (a17 j) (b17 j) (by norm_num) r hr
      (by simpa only [s17, Int.cast_ofNat] using hx)
      (by simpa only [s17, Int.cast_ofNat] using hy)) (data17 i j)
  rw [← he]
  exact h.pow_eq_one

theorem ratios41 {r : K} (hr : r^2 = 5) (i j : I) {x y : K}
    (hx : x^2 - s41 r i * x + 41 = 0) (hy : y^2 - s41 r j * y + 41 = 0)
    (hfin : IsOfFinOrder (x/y)) : (x/y)^1 = 1 := by
  have h := IsPrimitiveRoot.orderOf (x/y)
  have he := ratio_order_one (q := 419) (by decide) small419 (orderOf_pos_iff.mpr hfin)
    h _ (normRatio_degree _ _ _ _ _)
    (ratio_norm_root 41 (a41 i) (b41 i) (a41 j) (b41 j) (by norm_num) r hr
      (by simpa only [s41, Int.cast_ofNat] using hx)
      (by simpa only [s41, Int.cast_ofNat] using hy)) (data41 i j)
  rw [← he]
  exact h.pow_eq_one

end
end Paper60.X69.Spectrum
#print axioms Paper60.X69.Spectrum.ratios17
#print axioms Paper60.X69.Spectrum.ratios41
