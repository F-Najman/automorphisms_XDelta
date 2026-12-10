import Paper60.CMScanWork.ReducedLoop

/-! # Exact class numbers below `10^7` by a per-discriminant count

`classBound D` is defined through the bucket of the `10^7` loop (a huge finite set).  For
`3 ≤ D ≤ 10^7` the bucket is the image of the pairs `(a, b)` with `1 ≤ a ≤ s`,
`1 - a ≤ b ≤ a`, `4a ∣ b² + D`, `a ≤ c := (b² + D)/(4a)` and `a ≠ c ∨ 0 ≤ b`,
where `s` is any number with `D < 3(s+1)²`.  Hence `classBound D = (abSet D s).card`
(`classBound_eq`), which the kernel evaluates in `O(s²)` steps. -/

namespace Paper60.FullScanWork.Class69

open Paper60.CMScanSpec Paper60.CMScanWork.ReducedLoop

def cOf (D : ℕ) (a b : ℤ) : ℤ := (b * b + D) / (4 * a)

def abPred (D : ℕ) (ab : ℤ × ℤ) : Prop :=
  1 - ab.1 ≤ ab.2 ∧ ab.2 ≤ ab.1 ∧ (ab.2 * ab.2 + D) % (4 * ab.1) = 0 ∧ ab.1 ≤ cOf D ab.1 ab.2 ∧
    (ab.1 ≠ cOf D ab.1 ab.2 ∨ 0 ≤ ab.2)

instance (D : ℕ) : DecidablePred (abPred D) := fun _ => by unfold abPred; infer_instance

def abSet (D s : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (1:ℤ) s) ×ˢ (Finset.Icc (-(s:ℤ)) s)).filter (abPred D)

theorem bucket_eq (H D s : ℕ) (hD : 3 ≤ D) (hDH : D ≤ H) (hs : D < 3 * (s+1)^2) :
    bucket H D = (abSet D s).image (fun ab => (ab.1, ab.2, cOf D ab.1 ab.2)) := by
  ext ⟨a, b, c⟩
  rw [mem_bucket_iff, mem_emitted_iff, Finset.mem_image]
  have hD3 : (3:ℤ) ≤ D := by exact_mod_cast hD
  have hDH' : (D:ℤ) ≤ H := by exact_mod_cast hDH
  have hs' : (D:ℤ) < 3 * ((s:ℤ)+1)^2 := by exact_mod_cast hs
  constructor
  · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, hne, h3⟩, hdisc⟩
    have hc : c = cOf D a b := by
      unfold cOf
      rw [← hdisc]
      have : b * b + (4 * a * c - b * b) = (4 * a) * c := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by omega)]
    refine ⟨(a, b), ?_, by simp [hc]⟩
    simp only [abSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abPred]
    have hbb : b * b ≤ a * a := by nlinarith
    have hac : a * a ≤ a * c := by nlinarith
    have has : a ≤ s := by
      by_contra hcon
      have : (s:ℤ) + 1 ≤ a := by omega
      nlinarith
    refine ⟨⟨⟨ha1, has⟩, ⟨by omega, by omega⟩⟩, hb1, hb2, ?_, ?_, ?_⟩
    · rw [← hdisc]
      have : b * b + (4 * a * c - b * b) = (4 * a) * c := by ring
      rw [this]; simp
    · rw [← hc]; exact hc1
    · rw [← hc]; exact hne
  · rintro ⟨⟨a', b'⟩, hab, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp only [abSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abPred] at hab
    obtain ⟨⟨⟨ha1, ha2⟩, -⟩, hb1, hb2, hdv, hc1, hne⟩ := hab
    have h4a : (0:ℤ) < 4 * a' := by omega
    have hcd : 4 * a' * cOf D a' b' = b' * b' + D := by
      unfold cOf
      exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdv)
    have hdisc : 4 * a' * cOf D a' b' - b' * b' = D := by omega
    have hbb : b' * b' ≤ a' * a' := by nlinarith
    have hac : a' * a' ≤ a' * cOf D a' b' := by nlinarith
    refine ⟨⟨⟨ha1, ?_⟩, ⟨hb1, hb2⟩, ⟨hc1, ?_⟩, hne, by omega⟩, hdisc⟩
    · rw [le_sqrt_div_three_iff H (by omega)]; nlinarith
    · rw [le_div_iff H (by omega)]; omega

theorem classBound_eq (D s : ℕ) (hD : 3 ≤ D) (hD7 : D ≤ 10^7) (hs : D < 3 * (s+1)^2) :
    classBound D = (abSet D s).card := by
  simp only [classBound, hD7, ↓reduceIte]
  rw [bucket_eq (10^7) D s hD hD7 hs, Finset.card_image_of_injective]
  intro x y hxy
  simp only [Prod.mk.injEq] at hxy
  exact Prod.ext hxy.1 hxy.2.1

end Paper60.FullScanWork.Class69
