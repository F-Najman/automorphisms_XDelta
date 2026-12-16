import Paper60.OpusFour.Sextics

/-! # Cross ratios and Möbius transformations over a field

The two algebraic facts behind the stabilizer counts of `Sextics` (item G1):

* `cross_mob`: a Möbius transformation `z ↦ (az + b)/(cz + d)` with `ad − bc ≠ 0` preserves the
  cross ratio `(z − a)(b − c) / ((z − c)(b − a))` of four distinct points at which it is finite;
* `eq_of_cross_eq`: for distinct `A, B, C`, the cross ratio with respect to `(A, B, C)` is
  injective away from `C`. Hence a Möbius transformation permuting a finite set is determined there
  by the images of three of its points (`mob_eq_of_eq_three`).

`Sextics.cross` is `crossF` on `ZMod p` (`Sextics.cross_eq_crossF`). The counting statement (the
number of Möbius transformations permuting the six roots is at most `Sextics.stabCount`) is not
proved here. -/

namespace Paper60.OpusFour.Mobius

variable {F : Type*} [Field F]

/-- The cross ratio `(z − a)(b − c) / ((z − c)(b − a))`. -/
def crossF (a b c z : F) : F := (z - a) * (b - c) * ((z - c) * (b - a))⁻¹

theorem _root_.Paper60.OpusFour.Sextics.cross_eq_crossF {p : ℕ} [Fact p.Prime] (a b c z : ZMod p) :
    Sextics.cross a b c z = crossF a b c z := rfl

/-- The Möbius transformation `z ↦ (az + b)/(cz + d)`. -/
def mob (a b c d z : F) : F := (a * z + b) / (c * z + d)

theorem mob_sub (a b c d z w : F) (hz : c * z + d ≠ 0) (hw : c * w + d ≠ 0) :
    mob a b c d z - mob a b c d w = (a * d - b * c) * (z - w) / ((c * z + d) * (c * w + d)) := by
  rw [mob, mob, div_sub_div _ _ hz hw]
  congr 1
  ring

/-- **Möbius transformations preserve cross ratios.** -/
theorem cross_mob (a b c d : F) (hdet : a * d - b * c ≠ 0) {z₁ z₂ z₃ z₄ : F}
    (h₁ : c * z₁ + d ≠ 0) (h₂ : c * z₂ + d ≠ 0) (h₃ : c * z₃ + d ≠ 0) (h₄ : c * z₄ + d ≠ 0)
    (h₄₃ : z₄ ≠ z₃) (h₂₁ : z₂ ≠ z₁) :
    crossF (mob a b c d z₁) (mob a b c d z₂) (mob a b c d z₃) (mob a b c d z₄) =
      crossF z₁ z₂ z₃ z₄ := by
  unfold crossF
  rw [mob_sub a b c d z₄ z₁ h₄ h₁, mob_sub a b c d z₂ z₃ h₂ h₃, mob_sub a b c d z₄ z₃ h₄ h₃,
    mob_sub a b c d z₂ z₁ h₂ h₁]
  have e₄₃ : z₄ - z₃ ≠ 0 := sub_ne_zero.mpr h₄₃
  have e₂₁ : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h₂₁
  field_simp

/-- **The cross ratio with respect to three distinct points is injective away from the third.** -/
theorem eq_of_cross_eq {A B C X Y : F} (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) (hX : X ≠ C)
    (hY : Y ≠ C) (h : crossF A B C X = crossF A B C Y) : X = Y := by
  unfold crossF at h
  have eX : X - C ≠ 0 := sub_ne_zero.mpr hX
  have eY : Y - C ≠ 0 := sub_ne_zero.mpr hY
  have eBA : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
  have eBC : B - C ≠ 0 := sub_ne_zero.mpr hBC
  have eAC : A - C ≠ 0 := sub_ne_zero.mpr hAC
  field_simp at h
  have h' : (A - C) * (X - Y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h3 | h3
  · exact absurd h3 eAC
  · exact sub_eq_zero.mp h3

/-- **Two Möbius transformations agreeing at three distinct points agree at every fourth point**
where both are finite and avoid the image of the third point. -/
theorem mob_eq_of_eq_three (a b c d a' b' c' d' : F) (hdet : a * d - b * c ≠ 0)
    (hdet' : a' * d' - b' * c' ≠ 0) {z₁ z₂ z₃ z : F}
    (h₁ : c * z₁ + d ≠ 0) (h₂ : c * z₂ + d ≠ 0) (h₃ : c * z₃ + d ≠ 0) (h : c * z + d ≠ 0)
    (h₁' : c' * z₁ + d' ≠ 0) (h₂' : c' * z₂ + d' ≠ 0) (h₃' : c' * z₃ + d' ≠ 0)
    (h' : c' * z + d' ≠ 0) (h₂₁ : z₂ ≠ z₁) (h₃z : z ≠ z₃)
    (e₁ : mob a b c d z₁ = mob a' b' c' d' z₁) (e₂ : mob a b c d z₂ = mob a' b' c' d' z₂)
    (e₃ : mob a b c d z₃ = mob a' b' c' d' z₃)
    (d₁₂ : mob a b c d z₁ ≠ mob a b c d z₂) (d₂₃ : mob a b c d z₂ ≠ mob a b c d z₃)
    (d₁₃ : mob a b c d z₁ ≠ mob a b c d z₃) (dz : mob a b c d z ≠ mob a b c d z₃)
    (dz' : mob a' b' c' d' z ≠ mob a' b' c' d' z₃) :
    mob a b c d z = mob a' b' c' d' z := by
  have c1 := cross_mob a b c d hdet h₁ h₂ h₃ h h₃z h₂₁
  have c2 := cross_mob a' b' c' d' hdet' h₁' h₂' h₃' h' h₃z h₂₁
  rw [e₁, e₂, e₃] at c1
  simp only [e₁, e₂, e₃] at d₁₂ d₂₃ d₁₃ dz
  exact eq_of_cross_eq d₁₂ d₂₃ d₁₃ dz dz' (c1.trans c2.symm)

end Paper60.OpusFour.Mobius

#print axioms Paper60.OpusFour.Mobius.cross_mob
#print axioms Paper60.OpusFour.Mobius.eq_of_cross_eq
#print axioms Paper60.OpusFour.Mobius.mob_eq_of_eq_three
