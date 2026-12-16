import Paper60.OpusBases.X54.Count

/-! # The two rulings of `t³(w³ − 8) + w³ + 1 = 0`

Let `F` be a field over `ℂ` with `w` transcendental, `t³(w³ − 8) + w³ + 1 = 0` and
`F = ℂ(w, t)`. This is the curve `y₀³ − 8y₁³ + y₂³ + y₃³ = 0` on the quadric `y₀y₃ = y₁y₂` with
`t = y₁/y₀`, `w = y₂/y₀`. Over `ℂ(w)`, `t³ = T(w) = −(w³ + 1)/(w³ − 8)` is not a cube (`not_cube`),
so `1, t, t²` are a basis.

An automorphism `σ` given on the coordinates by `σ(t) = λ₁/λ₀`, `σ(w) = λ₂/λ₀` with
`λᵢ = Aᵢ₀ + Aᵢ₁ t + Aᵢ₂ w + Aᵢ₃ tw` and `λ₀λ₃ = λ₁λ₂` either preserves the ruling `w`, acting on `w`
by a Möbius map that permutes the roots of `(w³ + 1)(w³ − 8)` (`MobAct`), or exchanges the rulings,
with `σ(t)` a Möbius function of `w` (`ruling`).

Write `λᵢ = γᵢ + δᵢ t` with `γᵢ, δᵢ` linear in `w`. The quadric gives three identities over `ℂ(w)`,
which imply `(γ₂δ₀ − γ₀δ₂)(γ₁δ₀ − γ₀δ₁) = 0`. The second factor means that `σ(t) ∈ ℂ(w)`. If only
the first vanishes, `σ(w) = γ₂/γ₀` or `δ₂/δ₀`, and expanding `λ₁³ = T(σw) λ₀³` in the basis
`1, t, t²` gives `σ(t) = κt` or `κ/t`. Then `T(σ w) = κ³ T(w)^{±1}`, which forces the Möbius map
to permute the roots. -/

namespace Paper60.OpusBases.X54

open Polynomial Paper60.OpusFour.Mobius
open X13ModelWork.SexticExtension (ratFuncEmb ratFuncEmb_algebraMap)
open scoped IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

local notation "ι" => algebraMap ℂ F

theorem aeval_ne_zero {w : F} (hw : Transcendental ℂ w) {P : ℂ[X]} (hP : P ≠ 0) :
    aeval w P ≠ 0 := fun h ↦ hP ((transcendental_iff.mp hw) P h)

theorem cube_sub_ne {w : F} (hw : Transcendental ℂ w) (c : ℂ) : w ^ 3 - ι c ≠ 0 := by
  have h := aeval_ne_zero hw (P := X ^ 3 - C c) (X_pow_sub_C_ne_zero (by norm_num) c)
  simpa using h

theorem cube_add_ne {w : F} (hw : Transcendental ℂ w) (c : ℂ) : w ^ 3 + ι c ≠ 0 := by
  have h := cube_sub_ne hw (-c)
  rwa [map_neg, sub_neg_eq_add] at h

theorem not_const {w : F} (hw : Transcendental ℂ w) (σ : F ≃ₐ[ℂ] F) (c : ℂ) : σ w ≠ ι c := by
  intro h
  apply hw
  have : w = ι c := by
    have := congrArg σ.symm h
    rwa [AlgEquiv.symm_apply_apply, AlgEquiv.commutes] at this
  rw [this]
  exact isAlgebraic_algebraMap c

theorem mem_of_lin {w : F} (a b : ℂ) : ι a + ι b * w ∈ ℂ⟮w⟯ :=
  add_mem (IntermediateField.algebraMap_mem _ a)
    (mul_mem (IntermediateField.algebraMap_mem _ b) (IntermediateField.mem_adjoin_simple_self ℂ w))

theorem eight_mem (w : F) : (8 : F) ∈ ℂ⟮w⟯ := by
  have := IntermediateField.algebraMap_mem ℂ⟮w⟯ (8 : ℂ)
  rwa [map_ofNat] at this

/-- `T(w) = −(w³ + 1)/(w³ − 8)`. -/
def T3 (w : F) : F := -(w ^ 3 + 1) / (w ^ 3 - 8)

theorem T3_mem (w : F) : T3 w ∈ ℂ⟮w⟯ := by
  have hw : w ∈ ℂ⟮w⟯ := IntermediateField.mem_adjoin_simple_self ℂ w
  unfold T3
  exact div_mem (neg_mem (add_mem (pow_mem hw 3) (one_mem _)))
    (sub_mem (pow_mem hw 3) (eight_mem w))

/-- **`T(w)` is not a cube in `ℂ(w)`**: `−(w³ + 1)(w³ − 8)²` has the simple root `−1`. -/
theorem not_cube {w : F} (hw : Transcendental ℂ w) (z : F) (hz : z ∈ ℂ⟮w⟯) : z ^ 3 ≠ T3 w := by
  intro h
  have h8 : w ^ 3 - 8 ≠ 0 := by
    have := cube_sub_ne hw 8
    rwa [map_ofNat] at this
  have hmem : z * (w ^ 3 - 8) ∈ ℂ⟮w⟯ := by
    have hw' : w ∈ ℂ⟮w⟯ := IntermediateField.mem_adjoin_simple_self ℂ w
    exact mul_mem hz (sub_mem (pow_mem hw' 3) (eight_mem w))
  apply no_cube_of_simple_root hw (-(X ^ 3 + 1) * (X ^ 3 - 8) ^ 2)
    (-(X ^ 2 - X + 1) * (X ^ 3 - 8) ^ 2) (-1) (by simp only [map_neg, map_one]; ring)
    (by norm_num) hmem
  rw [mul_pow, h, T3]
  simp only [map_mul, map_neg, map_add, map_pow, map_sub, aeval_X, map_one, map_ofNat]
  field_simp

variable {t w : F} (hw : Transcendental ℂ w) (hcurve : t ^ 3 * (w ^ 3 - 8) + w ^ 3 + 1 = 0)
include hw hcurve

omit hw in
theorem t_cube (hw : Transcendental ℂ w) : t ^ 3 = T3 w := by
  have h8 : w ^ 3 - 8 ≠ 0 := by
    have := cube_sub_ne hw 8
    rwa [map_ofNat] at this
  rw [T3, eq_div_iff h8]
  linear_combination hcurve

/-- **`1, t, t²` are independent over `ℂ(w)`.** -/
theorem coeffs {c₀ c₁ c₂ : F} (h₀ : c₀ ∈ ℂ⟮w⟯) (h₁ : c₁ ∈ ℂ⟮w⟯) (h₂ : c₂ ∈ ℂ⟮w⟯)
    (h : c₀ + c₁ * t + c₂ * t ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 :=
  coeffs_eq_zero' ⟨T3 w, T3_mem w⟩ (fun z hz ↦ not_cube hw z z.2 (congrArg Subtype.val hz))
    (t_cube hcurve hw) h₀ h₁ h₂ h

theorem t_not_mem : t ∉ ℂ⟮w⟯ :=
  not_mem ⟨T3 w, T3_mem w⟩ (fun z hz ↦ not_cube hw z z.2 (congrArg Subtype.val hz))
    (t_cube hcurve hw)

theorem fixing_le (hgen : ℂ⟮w, t⟯ = ⊤) : Nat.card ℂ⟮w⟯.fixingSubgroup ≤ 3 :=
  card_fixing_le ⟨T3 w, T3_mem w⟩ (fun z hz ↦ not_cube hw z z.2 (congrArg Subtype.val hz))
    (t_cube hcurve hw) hgen

omit hcurve in
/-- A Möbius action on `w` is nondegenerate. -/
theorem det_ne (σ : F ≃ₐ[ℂ] F) (a b c d : ℂ) (hP : ι c * w + ι d ≠ 0)
    (hm : σ w * (ι c * w + ι d) = ι a * w + ι b) : a * d - b * c ≠ 0 := by
  intro hD
  have e1 : ι d * (ι a * w + ι b) - ι b * (ι c * w + ι d) = 0 := by
    have : ι d * ι a - ι b * ι c = 0 := by rw [← map_mul, ← map_mul, ← map_sub]; simp [mul_comm d a, hD]
    linear_combination w * this
  have e2 : ι c * (ι a * w + ι b) - ι a * (ι c * w + ι d) = 0 := by
    have : ι c * ι b - ι a * ι d = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]; simp [show c * b - a * d = -(a * d - b * c) by ring, hD]
    linear_combination this
  rw [← hm] at e1 e2
  have f1 : (ι d * σ w - ι b) * (ι c * w + ι d) = 0 := by linear_combination e1
  have f2 : (ι c * σ w - ι a) * (ι c * w + ι d) = 0 := by linear_combination e2
  have g1 := (mul_eq_zero.mp f1).resolve_right hP
  have g2 := (mul_eq_zero.mp f2).resolve_right hP
  by_cases hd : d = 0
  · have hc : c ≠ 0 := by rintro rfl; apply hP; simp [hd]
    apply not_const hw σ (a / c)
    rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).mpr hc)]
    linear_combination g2
  · apply not_const hw σ (b / d)
    rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).mpr hd)]
    linear_combination g1

omit hcurve in
/-- The Möbius map `w ↦ (aw + b)/(cw + d)` with the image condition. -/
theorem mobAct_of (R : List ℂ) (hR : ∀ z, z ∈ R ↔ z ^ 3 = 8 ∨ z ^ 3 = -1) (σ : F ≃ₐ[ℂ] F)
    (a b c d κ : ℂ) (hκ : κ ≠ 0) (hP : ι c * w + ι d ≠ 0)
    (hm : σ w * (ι c * w + ι d) = ι a * w + ι b)
    (hid : ι κ ^ 3 * (w ^ 3 + 1) * ((ι a * w + ι b) ^ 3 - 8 * (ι c * w + ι d) ^ 3) =
        ((ι a * w + ι b) ^ 3 + (ι c * w + ι d) ^ 3) * (w ^ 3 - 8) ∨
      ι κ ^ 3 * ((ι a * w + ι b) ^ 3 - 8 * (ι c * w + ι d) ^ 3) * (w ^ 3 - 8) =
        ((ι a * w + ι b) ^ 3 + (ι c * w + ι d) ^ 3) * (w ^ 3 + 1)) :
    MobAct w hw R σ := by
  have hD : a * d - b * c ≠ 0 := det_ne hw σ a b c d hP hm
  -- the polynomial identity, evaluated at the roots
  have key (z : ℂ) (hz : z ^ 3 = 8 ∨ z ^ 3 = -1) :
      c * z + d ≠ 0 ∧ ((a * z + b) ^ 3 = 8 * (c * z + d) ^ 3 ∨
        (a * z + b) ^ 3 = -(c * z + d) ^ 3) := by
    have hcd : ¬ (c * z + d = 0 ∧ a * z + b = 0) := by
      rintro ⟨h1, h2⟩
      exact hD (by linear_combination a * h1 - c * h2)
    have hκ3 : κ ^ 3 ≠ 0 := pow_ne_zero 3 hκ
    have h8 (h3 : (a * z + b) ^ 3 = 8 * (c * z + d) ^ 3) : c * z + d ≠ 0 := by
      intro h0
      rw [h0] at h3
      exact hcd ⟨h0, pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by simpa using h3)⟩
    have h1' (h3 : (a * z + b) ^ 3 = -(c * z + d) ^ 3) : c * z + d ≠ 0 := by
      intro h0
      rw [h0] at h3
      exact hcd ⟨h0, pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by simpa using h3)⟩
    set A := (a * z + b) ^ 3 - 8 * (c * z + d) ^ 3 with hA
    set B := (a * z + b) ^ 3 + (c * z + d) ^ 3 with hB
    have fromA (e : κ ^ 3 * 9 * A = 0) : (a * z + b) ^ 3 = 8 * (c * z + d) ^ 3 := by
      have := (mul_eq_zero.mp e).resolve_left (mul_ne_zero hκ3 (by norm_num))
      linear_combination this
    have fromB (e : B * 9 = 0) : (a * z + b) ^ 3 = -(c * z + d) ^ 3 := by
      have := (mul_eq_zero.mp e).resolve_right (by norm_num)
      linear_combination this
    rcases hid with hid | hid
    · have hΦ : C κ ^ 3 * (X ^ 3 + 1) * ((C a * X + C b) ^ 3 - 8 * (C c * X + C d) ^ 3) -
          ((C a * X + C b) ^ 3 + (C c * X + C d) ^ 3) * (X ^ 3 - 8) = 0 := by
        apply (transcendental_iff.mp hw)
        simp only [map_sub, map_mul, map_pow, map_add, aeval_C, aeval_X, map_one, map_ofNat]
        linear_combination hid
      have e := congrArg (Polynomial.eval z) hΦ
      simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one,
        eval_ofNat, eval_zero] at e
      rcases hz with hz | hz
      · have h3 := fromA (by linear_combination e + (B - κ ^ 3 * A) * hz)
        exact ⟨h8 h3, Or.inl h3⟩
      · have h3 := fromB (by linear_combination e + (B - κ ^ 3 * A) * hz)
        exact ⟨h1' h3, Or.inr h3⟩
    · have hΦ : C κ ^ 3 * ((C a * X + C b) ^ 3 - 8 * (C c * X + C d) ^ 3) * (X ^ 3 - 8) -
          ((C a * X + C b) ^ 3 + (C c * X + C d) ^ 3) * (X ^ 3 + 1) = 0 := by
        apply (transcendental_iff.mp hw)
        simp only [map_sub, map_mul, map_pow, map_add, aeval_C, aeval_X, map_one, map_ofNat]
        linear_combination hid
      have e := congrArg (Polynomial.eval z) hΦ
      simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one,
        eval_ofNat, eval_zero] at e
      rcases hz with hz | hz
      · have h3 := fromB (by linear_combination -e + (κ ^ 3 * A - B) * hz)
        exact ⟨h1' h3, Or.inr h3⟩
      · have h3 := fromA (by linear_combination -e + (κ ^ 3 * A - B) * hz)
        exact ⟨h8 h3, Or.inl h3⟩
  refine ⟨a, b, c, d, hD, ?_, ?_, ?_⟩
  · rw [Branch.mobiusOf_eq_div, map_div₀, ratFuncEmb_algebraMap, ratFuncEmb_algebraMap,
      eq_div_iff (by simpa only [map_add, map_mul, aeval_C, aeval_X] using hP)]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    linear_combination hm
  · exact fun z hz ↦ (key z ((hR z).mp hz)).1
  · intro z hz
    obtain ⟨h0, h3⟩ := key z ((hR z).mp hz)
    rw [hR, mob, div_pow]
    rcases h3 with h3 | h3
    · left; rw [h3]; field_simp
    · right; rw [h3]; field_simp

end

end Paper60.OpusBases.X54

#print axioms Paper60.OpusBases.X54.not_cube
#print axioms Paper60.OpusBases.X54.mobAct_of
