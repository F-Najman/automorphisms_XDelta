import Paper60.OpusBases.X54.Dichotomy

/-! # Curves `t³(w³ − α) + β(w³ − γ) = 0` on a smooth quadric

The generalization of `X54.Ruling` and `X54.ruling` (the case `α = 8`, `β = 1`, `γ = −1`) to
arbitrary constants with `β ≠ 0`, `γ ≠ 0`, `α ≠ γ`. Over `ℂ(w)`, `t³ = T(w) = −β(w³ − γ)/(w³ − α)`
is not a cube, because `−β(w³ − γ)(w³ − α)²` has the simple root `ρ` (`ρ³ = γ`). An automorphism
acting projectively on `(1, t, w, tw)` either exchanges the rulings or acts on `w` by a Möbius map
that permutes the roots of `(w³ − α)(w³ − γ)` (`ruling`). -/

namespace Paper60.OpusBases.Genus4

open Polynomial Paper60.OpusFour.Mobius Paper60.OpusBases.X54
open X13ModelWork.SexticExtension (ratFuncEmb ratFuncEmb_algebraMap)
open scoped IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

local notation "ι" => algebraMap ℂ F

/-- `T(w) = −β(w³ − γ)/(w³ − α)`. -/
def T3 (α β γ : ℂ) (w : F) : F := -(ι β * (w ^ 3 - ι γ)) / (w ^ 3 - ι α)

theorem const_mem (w : F) (c : ℂ) : ι c ∈ ℂ⟮w⟯ := IntermediateField.algebraMap_mem _ c

theorem T3_mem (α β γ : ℂ) (w : F) : T3 α β γ w ∈ ℂ⟮w⟯ := by
  have hw : w ∈ ℂ⟮w⟯ := IntermediateField.mem_adjoin_simple_self ℂ w
  unfold T3
  exact div_mem (neg_mem (mul_mem (const_mem w β) (sub_mem (pow_mem hw 3) (const_mem w γ))))
    (sub_mem (pow_mem hw 3) (const_mem w α))

/-- **`T(w)` is not a cube in `ℂ(w)`.** -/
theorem not_cube {α β γ ρ : ℂ} (hβ : β ≠ 0) (hαγ : α ≠ γ) (hρ : ρ ^ 3 = γ) (hρ0 : ρ ≠ 0)
    {w : F} (hw : Transcendental ℂ w) (z : F) (hz : z ∈ ℂ⟮w⟯) :
    z ^ 3 ≠ T3 α β γ w := by
  intro h
  have hα : w ^ 3 - ι α ≠ 0 := cube_sub_ne hw α
  have hmem : z * (w ^ 3 - ι α) ∈ ℂ⟮w⟯ := by
    have hw' : w ∈ ℂ⟮w⟯ := IntermediateField.mem_adjoin_simple_self ℂ w
    exact mul_mem hz (sub_mem (pow_mem hw' 3) (const_mem w α))
  apply no_cube_of_simple_root hw (-(C β) * (X ^ 3 - C γ) * (X ^ 3 - C α) ^ 2)
    (-(C β) * (X ^ 2 + C ρ * X + C (ρ ^ 2)) * (X ^ 3 - C α) ^ 2) ρ
    (by rw [← hρ]; simp only [C_pow]; ring)
    (by
      simp only [eval_mul, eval_neg, eval_C, eval_add, eval_pow, eval_X, eval_sub]
      rw [hρ]
      have h3 : ρ ^ 2 + ρ * ρ + ρ ^ 2 = 3 * ρ ^ 2 := by ring
      rw [h3]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hβ) (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 hρ0))) (pow_ne_zero 2 (sub_ne_zero.mpr hαγ.symm)))
    hmem
  rw [mul_pow, h, T3]
  simp only [map_mul, map_neg, map_sub, map_pow, aeval_X, aeval_C]
  field_simp

variable {α β γ ρ : ℂ} {t w : F}

theorem t_cube (hw : Transcendental ℂ w)
    (hcurve : t ^ 3 * (w ^ 3 - ι α) + ι β * (w ^ 3 - ι γ) = 0) : t ^ 3 = T3 α β γ w := by
  rw [T3, eq_div_iff (cube_sub_ne hw α)]
  linear_combination hcurve

/-- **`1, t, t²` are independent over `ℂ(w)`.** -/
theorem coeffs (hβ : β ≠ 0) (hαγ : α ≠ γ) (hρ : ρ ^ 3 = γ) (hρ0 : ρ ≠ 0)
    (hw : Transcendental ℂ w) (hcurve : t ^ 3 * (w ^ 3 - ι α) + ι β * (w ^ 3 - ι γ) = 0)
    {c₀ c₁ c₂ : F} (h₀ : c₀ ∈ ℂ⟮w⟯) (h₁ : c₁ ∈ ℂ⟮w⟯) (h₂ : c₂ ∈ ℂ⟮w⟯)
    (h : c₀ + c₁ * t + c₂ * t ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 :=
  coeffs_eq_zero' ⟨T3 α β γ w, T3_mem α β γ w⟩
    (fun z hz ↦ not_cube hβ hαγ hρ hρ0 hw z z.2 (congrArg Subtype.val hz))
    (t_cube hw hcurve) h₀ h₁ h₂ h

theorem t_not_mem (hβ : β ≠ 0) (hαγ : α ≠ γ) (hρ : ρ ^ 3 = γ) (hρ0 : ρ ≠ 0)
    (hw : Transcendental ℂ w) (hcurve : t ^ 3 * (w ^ 3 - ι α) + ι β * (w ^ 3 - ι γ) = 0) :
    t ∉ ℂ⟮w⟯ :=
  X54.not_mem ⟨T3 α β γ w, T3_mem α β γ w⟩
    (fun z hz ↦ not_cube hβ hαγ hρ hρ0 hw z z.2 (congrArg Subtype.val hz)) (t_cube hw hcurve)

theorem fixing_le (hβ : β ≠ 0) (hαγ : α ≠ γ) (hρ : ρ ^ 3 = γ) (hρ0 : ρ ≠ 0)
    (hw : Transcendental ℂ w) (hcurve : t ^ 3 * (w ^ 3 - ι α) + ι β * (w ^ 3 - ι γ) = 0)
    (hgen : ℂ⟮w, t⟯ = ⊤) : Nat.card ℂ⟮w⟯.fixingSubgroup ≤ 3 :=
  card_fixing_le ⟨T3 α β γ w, T3_mem α β γ w⟩
    (fun z hz ↦ not_cube hβ hαγ hρ hρ0 hw z z.2 (congrArg Subtype.val hz)) (t_cube hw hcurve)
    hgen

/-- The Möbius map `w ↦ (aw + b)/(cw + d)` with the image condition. -/
theorem mobAct_of (hβ : β ≠ 0) (hαγ : α ≠ γ) (hw : Transcendental ℂ w) (R : List ℂ) (hR : ∀ z, z ∈ R ↔ z ^ 3 = α ∨ z ^ 3 = γ) (σ : F ≃ₐ[ℂ] F)
    (a b c d κ : ℂ) (hκ : κ ≠ 0) (hP : ι c * w + ι d ≠ 0)
    (hm : σ w * (ι c * w + ι d) = ι a * w + ι b)
    (hid : ι κ ^ 3 * (w ^ 3 - ι γ) * ((ι a * w + ι b) ^ 3 - ι α * (ι c * w + ι d) ^ 3) =
        ((ι a * w + ι b) ^ 3 - ι γ * (ι c * w + ι d) ^ 3) * (w ^ 3 - ι α) ∨
      ι κ ^ 3 * ((ι a * w + ι b) ^ 3 - ι α * (ι c * w + ι d) ^ 3) * (w ^ 3 - ι α) =
        ι β ^ 2 * ((ι a * w + ι b) ^ 3 - ι γ * (ι c * w + ι d) ^ 3) * (w ^ 3 - ι γ)) :
    MobAct w hw R σ := by
  have hD : a * d - b * c ≠ 0 := det_ne hw σ a b c d hP hm
  have hαγ' : α - γ ≠ 0 := sub_ne_zero.mpr hαγ
  have key (z : ℂ) (hz : z ^ 3 = α ∨ z ^ 3 = γ) :
      c * z + d ≠ 0 ∧ ((a * z + b) ^ 3 = α * (c * z + d) ^ 3 ∨
        (a * z + b) ^ 3 = γ * (c * z + d) ^ 3) := by
    have hcd : ¬ (c * z + d = 0 ∧ a * z + b = 0) := by
      rintro ⟨h1, h2⟩
      exact hD (by linear_combination a * h1 - c * h2)
    have hκ3 : κ ^ 3 ≠ 0 := pow_ne_zero 3 hκ
    have hfin (e : ℂ) (h3 : (a * z + b) ^ 3 = e * (c * z + d) ^ 3) : c * z + d ≠ 0 := by
      intro h0
      rw [h0] at h3
      exact hcd ⟨h0, pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by simpa using h3)⟩
    set A := (a * z + b) ^ 3 - α * (c * z + d) ^ 3 with hA
    set B := (a * z + b) ^ 3 - γ * (c * z + d) ^ 3 with hB
    have fromA (e : κ ^ 3 * (α - γ) * A = 0) : (a * z + b) ^ 3 = α * (c * z + d) ^ 3 := by
      have := (mul_eq_zero.mp e).resolve_left (mul_ne_zero hκ3 hαγ')
      linear_combination this
    have fromB (e : B * (α - γ) = 0) : (a * z + b) ^ 3 = γ * (c * z + d) ^ 3 := by
      have := (mul_eq_zero.mp e).resolve_right hαγ'
      linear_combination this
    have fromB' (e : β ^ 2 * B * (α - γ) = 0) : (a * z + b) ^ 3 = γ * (c * z + d) ^ 3 :=
      fromB (by
        have := (mul_eq_zero.mp (by linear_combination e : β ^ 2 * (B * (α - γ)) = 0)).resolve_left
          (pow_ne_zero 2 hβ)
        exact this)
    rcases hid with hid | hid
    · have hΦ : C κ ^ 3 * (X ^ 3 - C γ) * ((C a * X + C b) ^ 3 - C α * (C c * X + C d) ^ 3) -
          ((C a * X + C b) ^ 3 - C γ * (C c * X + C d) ^ 3) * (X ^ 3 - C α) = 0 := by
        apply (transcendental_iff.mp hw)
        simp only [map_sub, map_mul, map_pow, map_add, aeval_C, aeval_X]
        linear_combination hid
      have e := congrArg (Polynomial.eval z) hΦ
      simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_zero] at e
      rcases hz with hz | hz
      · have h3 := fromA (by linear_combination e + (B - κ ^ 3 * A) * hz)
        exact ⟨hfin α h3, Or.inl h3⟩
      · have h3 := fromB (by linear_combination e + (B - κ ^ 3 * A) * hz)
        exact ⟨hfin γ h3, Or.inr h3⟩
    · have hΦ : C κ ^ 3 * ((C a * X + C b) ^ 3 - C α * (C c * X + C d) ^ 3) * (X ^ 3 - C α) -
          C β ^ 2 * ((C a * X + C b) ^ 3 - C γ * (C c * X + C d) ^ 3) * (X ^ 3 - C γ) = 0 := by
        apply (transcendental_iff.mp hw)
        simp only [map_sub, map_mul, map_pow, map_add, aeval_C, aeval_X]
        linear_combination hid
      have e := congrArg (Polynomial.eval z) hΦ
      simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_zero] at e
      rcases hz with hz | hz
      · have h3 := fromB' (by linear_combination -e + (κ ^ 3 * A - β ^ 2 * B) * hz)
        exact ⟨hfin γ h3, Or.inr h3⟩
      · have h3 := fromA (by linear_combination -e + (κ ^ 3 * A - β ^ 2 * B) * hz)
        exact ⟨hfin α h3, Or.inl h3⟩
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

set_option maxHeartbeats 1000000 in
/-- **The dichotomy.** -/
theorem ruling (hβ : β ≠ 0) (hαγ : α ≠ γ) (hρ : ρ ^ 3 = γ) (hρ0 : ρ ≠ 0)
    (hw : Transcendental ℂ w) (hcurve : t ^ 3 * (w ^ 3 - ι α) + ι β * (w ^ 3 - ι γ) = 0)
    (R : List ℂ) (hR : ∀ z, z ∈ R ↔ z ^ 3 = α ∨ z ^ 3 = γ)
    (σ : F ≃ₐ[ℂ] F) (A : Matrix (Fin 4) (Fin 4) ℂ) (h0 : ell (A 0) t w ≠ 0)
    (hσt : σ t * ell (A 0) t w = ell (A 1) t w) (hσw : σ w * ell (A 0) t w = ell (A 2) t w)
    (hq : ell (A 0) t w * ell (A 3) t w = ell (A 1) t w * ell (A 2) t w) :
    MobAct w hw R σ ∨
      ∃ a b c d : ℂ, ι c * w + ι d ≠ 0 ∧ σ t * (ι c * w + ι d) = ι a * w + ι b := by
  set g : Fin 4 → F := fun i ↦ ι (A i 0) + ι (A i 2) * w with hg
  set e : Fin 4 → F := fun i ↦ ι (A i 1) + ι (A i 3) * w with he
  have hl : ∀ i, ell (A i) t w = g i + e i * t := fun i ↦ by simp only [ell, hg, he]; ring
  have gm : ∀ i, g i ∈ ℂ⟮w⟯ := fun i ↦ mem_of_lin _ _
  have em : ∀ i, e i ∈ ℂ⟮w⟯ := fun i ↦ mem_of_lin _ _
  simp only [hl] at h0 hσt hσw hq
  have ht0 : t ≠ 0 := fun h ↦ t_not_mem hβ hαγ hρ hρ0 hw hcurve (h ▸ zero_mem _)
  -- the quadric over `ℂ(w)`
  obtain ⟨Q0, Q1, Q2⟩ := coeffs hβ hαγ hρ hρ0 hw hcurve
    (c₀ := g 0 * g 3 - g 1 * g 2) (c₁ := g 0 * e 3 + e 0 * g 3 - g 1 * e 2 - e 1 * g 2)
    (c₂ := e 0 * e 3 - e 1 * e 2)
    (sub_mem (mul_mem (gm 0) (gm 3)) (mul_mem (gm 1) (gm 2)))
    (sub_mem (sub_mem (add_mem (mul_mem (gm 0) (em 3)) (mul_mem (em 0) (gm 3)))
      (mul_mem (gm 1) (em 2))) (mul_mem (em 1) (gm 2)))
    (sub_mem (mul_mem (em 0) (em 3)) (mul_mem (em 1) (em 2))) (by linear_combination hq)
  have hD : (g 2 * e 0 - g 0 * e 2) * (g 1 * e 0 - g 0 * e 1) = 0 := by
    linear_combination (-(e 0) ^ 2) * Q0 + (g 0 * e 0) * Q1 + (-(g 0) ^ 2) * Q2
  by_cases hS : g 1 * e 0 - g 0 * e 1 = 0
  · -- `σ t ∈ ℂ(w)`
    right
    have hsg : (σ t * g 0 - g 1) * (g 0 + e 0 * t) = 0 := by
      linear_combination g 0 * hσt - t * hS
    have hse : (σ t * e 0 - e 1) * (g 0 + e 0 * t) = 0 := by
      linear_combination e 0 * hσt + hS
    have hsg' := sub_eq_zero.mp ((mul_eq_zero.mp hsg).resolve_right h0)
    have hse' := sub_eq_zero.mp ((mul_eq_zero.mp hse).resolve_right h0)
    have ee0 : ι (A 0 3) * w + ι (A 0 1) = e 0 := by simp only [he]; ring
    have ee1 : ι (A 1 3) * w + ι (A 1 1) = e 1 := by simp only [he]; ring
    have eg0 : ι (A 0 2) * w + ι (A 0 0) = g 0 := by simp only [hg]; ring
    have eg1 : ι (A 1 2) * w + ι (A 1 0) = g 1 := by simp only [hg]; ring
    by_cases hg0 : g 0 = 0
    · have he0 : e 0 ≠ 0 := fun h ↦ h0 (by rw [hg0, h]; ring)
      exact ⟨A 1 3, A 1 1, A 0 3, A 0 1, by rw [ee0]; exact he0, by rw [ee0, ee1]; exact hse'⟩
    · exact ⟨A 1 2, A 1 0, A 0 2, A 0 0, by rw [eg0]; exact hg0, by rw [eg0, eg1]; exact hsg'⟩
  -- `σ` preserves the ruling `w`
  left
  have hP : g 2 * e 0 - g 0 * e 2 = 0 := (mul_eq_zero.mp hD).resolve_right hS
  set m := σ w with hmdef
  set s := σ t with hsdef
  have hmg : m * g 0 = g 2 := by
    have : (m * g 0 - g 2) * (g 0 + e 0 * t) = 0 := by linear_combination g 0 * hσw - t * hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  have hme : m * e 0 = e 2 := by
    have : (m * e 0 - e 2) * (g 0 + e 0 * t) = 0 := by linear_combination e 0 * hσw + hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  have hm_mem : m ∈ ℂ⟮w⟯ := by
    by_cases hg0 : g 0 = 0
    · have he0 : e 0 ≠ 0 := fun h ↦ h0 (by rw [hg0, h]; ring)
      rw [show m = e 2 / e 0 by rw [← hme, mul_div_cancel_right₀ _ he0]]
      exact div_mem (em 2) (em 0)
    · rw [show m = g 2 / g 0 by rw [← hmg, mul_div_cancel_right₀ _ hg0]]
      exact div_mem (gm 2) (gm 0)
  -- the curve, transported
  have hσc : s ^ 3 * (m ^ 3 - ι α) + ι β * (m ^ 3 - ι γ) = 0 := by
    have := congrArg σ hcurve
    simpa only [map_add, map_mul, map_pow, map_sub, AlgEquiv.commutes, map_zero] using this
  have hm8 : m ^ 3 - ι α ≠ 0 := by
    have : σ (w ^ 3 - ι α) ≠ 0 := (_root_.map_ne_zero σ).mpr (cube_sub_ne hw α)
    rwa [map_sub, map_pow, AlgEquiv.commutes] at this
  have hm1 : m ^ 3 - ι γ ≠ 0 := by
    have : σ (w ^ 3 - ι γ) ≠ 0 := (_root_.map_ne_zero σ).mpr (cube_sub_ne hw γ)
    rwa [map_sub, map_pow, AlgEquiv.commutes] at this
  have hβ' : ι β ≠ 0 := (_root_.map_ne_zero _).mpr hβ
  set R' := T3 α β γ m with hR'def
  have hR'mem : R' ∈ ℂ⟮w⟯ := by
    rw [hR'def, T3]
    exact div_mem (neg_mem (mul_mem (const_mem w β) (sub_mem (pow_mem hm_mem 3)
      (const_mem w γ)))) (sub_mem (pow_mem hm_mem 3) (const_mem w α))
  have hR'0 : R' ≠ 0 := by
    rw [hR'def, T3]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hβ' hm1)) hm8
  have hR' : R' * (m ^ 3 - ι α) = -(ι β * (m ^ 3 - ι γ)) := by
    rw [hR'def, T3, div_mul_cancel₀ _ hm8]
  have hs3 : s ^ 3 = R' := by
    rw [hR'def, T3, eq_div_iff hm8]
    linear_combination hσc
  set T := T3 α β γ w with hTdef
  have hw8 : w ^ 3 - ι α ≠ 0 := cube_sub_ne hw α
  have hT : T * (w ^ 3 - ι α) = -(ι β * (w ^ 3 - ι γ)) := by
    rw [hTdef, T3, div_mul_cancel₀ _ hw8]
  have htT : t ^ 3 = T := t_cube hw hcurve
  have hcube : (g 1 + e 1 * t) ^ 3 = R' * (g 0 + e 0 * t) ^ 3 := by
    rw [← hσt, mul_pow, hs3]
  obtain ⟨E0, E1, E2⟩ := coeffs hβ hαγ hρ hρ0 hw hcurve
    (c₀ := g 1 ^ 3 + e 1 ^ 3 * T - R' * (g 0 ^ 3 + e 0 ^ 3 * T))
    (c₁ := 3 * (g 1 ^ 2 * e 1 - R' * g 0 ^ 2 * e 0))
    (c₂ := 3 * (g 1 * e 1 ^ 2 - R' * g 0 * e 0 ^ 2))
    (sub_mem (add_mem (pow_mem (gm 1) 3) (mul_mem (pow_mem (em 1) 3) (T3_mem α β γ w)))
      (mul_mem hR'mem (add_mem (pow_mem (gm 0) 3) (mul_mem (pow_mem (em 0) 3) (T3_mem α β γ w)))))
    (mul_mem (by simp)
      (sub_mem (mul_mem (pow_mem (gm 1) 2) (em 1))
        (mul_mem (mul_mem hR'mem (pow_mem (gm 0) 2)) (em 0))))
    (mul_mem (by simp)
      (sub_mem (mul_mem (gm 1) (pow_mem (em 1) 2))
        (mul_mem (mul_mem hR'mem (gm 0)) (pow_mem (em 0) 2))))
    (by linear_combination hcube - (e 1 ^ 3 - R' * e 0 ^ 3) * htT)
  replace E1 := (mul_eq_zero.mp E1).resolve_left three_ne
  replace E2 := (mul_eq_zero.mp E2).resolve_left three_ne
  have hge1 : g 1 * e 1 = 0 := by
    have : g 1 * e 1 * (g 1 * e 0 - g 0 * e 1) = 0 := by
      linear_combination e 0 * E1 - g 0 * E2
    exact (mul_eq_zero.mp this).resolve_right hS
  have hge0 : g 0 * e 0 = 0 := by
    have : R' * (g 0 * e 0) * (g 1 * e 0 - g 0 * e 1) = 0 := by
      linear_combination e 1 * E1 - g 1 * E2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hS)).resolve_left hR'0
  rcases mul_eq_zero.mp hge1 with hg1 | he1 <;> rcases mul_eq_zero.mp hge0 with hg0 | he0
  · exact absurd (by rw [hg1, hg0]; ring) hS
  · -- `σ t = κ t`
    have hg0 : g 0 ≠ 0 := fun h ↦ hS (by rw [hg1, h]; ring)
    have he1 : e 1 ≠ 0 := fun h ↦ hS (by rw [hg1, h]; ring)
    have hQ1 : g 0 * e 3 = e 1 * g 2 := by
      have := Q1; rw [he0, hg1] at this; linear_combination this
    have eg0 : ι (A 0 2) * w + ι (A 0 0) = g 0 := by simp only [hg]; ring
    have eg2 : ι (A 2 2) * w + ι (A 2 0) = g 2 := by simp only [hg]; ring
    have hdet := det_ne hw σ (A 2 2) (A 2 0) (A 0 2) (A 0 0)
      (by rw [eg0]; exact hg0) (by rw [eg0, eg2]; exact hmg)
    obtain ⟨k0, k1, k2⟩ := lin_prod_coeffs hw (p0 := A 0 0) (p1 := A 0 2) (y0 := A 3 1)
      (y1 := A 3 3) (x0 := A 1 1) (x1 := A 1 3) (q0 := A 2 0) (q1 := A 2 2) hQ1
    obtain ⟨κ, hκ0, hκ1⟩ := proportional (fun h ↦ hdet (by linear_combination h)) k0 k1 k2
      (lin_ne_zero (w := w) hg0)
    have hek : e 1 = ι κ * g 0 := by simp only [he, hg, hκ0, hκ1, map_mul]; ring
    have hκ : κ ≠ 0 := by rintro rfl; apply he1; rw [hek]; simp
    have hκT : ι κ ^ 3 * T = R' := by
      have := E0
      rw [hg1, he0, hek] at this
      have h3 : g 0 ^ 3 * (ι κ ^ 3 * T - R') = 0 := by linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hg0))
    apply mobAct_of hβ hαγ hw R hR σ (A 2 2) (A 2 0) (A 0 2) (A 0 0) κ hκ
      (by rw [eg0]; exact hg0) (by rw [eg0, eg2]; exact hmg)
    left
    rw [eg0, eg2]
    have key' : ι β * (ι κ ^ 3 * (w ^ 3 - ι γ) * (g 2 ^ 3 - ι α * g 0 ^ 3) -
        (g 2 ^ 3 - ι γ * g 0 ^ 3) * (w ^ 3 - ι α)) = 0 := by
      linear_combination (-(g 0) ^ 3 * (w ^ 3 - ι α) * (m ^ 3 - ι α)) * hκT +
        (g 0 ^ 3 * ι κ ^ 3 * (m ^ 3 - ι α)) * hT + (-(g 0) ^ 3 * (w ^ 3 - ι α)) * hR' +
        (-ι β * (g 2 ^ 2 + g 2 * m * g 0 + m ^ 2 * g 0 ^ 2) *
          (ι κ ^ 3 * (w ^ 3 - ι γ) - (w ^ 3 - ι α))) * hmg
    have key := sub_eq_zero.mp ((mul_eq_zero.mp key').resolve_left hβ')
    exact key
  · -- `σ t = κ / t`
    have he0 : e 0 ≠ 0 := fun h ↦ hS (by rw [he1, h]; ring)
    have hg1 : g 1 ≠ 0 := fun h ↦ hS (by rw [hg0, h]; ring)
    have hQ1 : e 0 * g 3 = g 1 * e 2 := by
      have := Q1; rw [hg0, he1] at this; linear_combination this
    have ee0 : ι (A 0 3) * w + ι (A 0 1) = e 0 := by simp only [he]; ring
    have ee2 : ι (A 2 3) * w + ι (A 2 1) = e 2 := by simp only [he]; ring
    have hdet := det_ne hw σ (A 2 3) (A 2 1) (A 0 3) (A 0 1)
      (by rw [ee0]; exact he0) (by rw [ee0, ee2]; exact hme)
    obtain ⟨k0, k1, k2⟩ := lin_prod_coeffs hw (p0 := A 0 1) (p1 := A 0 3) (y0 := A 3 0)
      (y1 := A 3 2) (x0 := A 1 0) (x1 := A 1 2) (q0 := A 2 1) (q1 := A 2 3) hQ1
    obtain ⟨κ, hκ0, hκ1⟩ := proportional (fun h ↦ hdet (by linear_combination h)) k0 k1 k2
      (lin_ne_zero (w := w) he0)
    have hgk : g 1 = ι κ * e 0 := by simp only [he, hg, hκ0, hκ1, map_mul]; ring
    have hκ : κ ≠ 0 := by rintro rfl; apply hg1; rw [hgk]; simp
    have hκT : ι κ ^ 3 = R' * T := by
      have := E0
      rw [he1, hg0, hgk] at this
      have h3 : e 0 ^ 3 * (ι κ ^ 3 - R' * T) = 0 := by linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 he0))
    apply mobAct_of hβ hαγ hw R hR σ (A 2 3) (A 2 1) (A 0 3) (A 0 1) κ hκ
      (by rw [ee0]; exact he0) (by rw [ee0, ee2]; exact hme)
    right
    rw [ee0, ee2]
    have key : ι κ ^ 3 * (e 2 ^ 3 - ι α * e 0 ^ 3) * (w ^ 3 - ι α) =
        ι β ^ 2 * (e 2 ^ 3 - ι γ * e 0 ^ 3) * (w ^ 3 - ι γ) := by
      linear_combination (e 0 ^ 3 * (m ^ 3 - ι α) * (w ^ 3 - ι α)) * hκT +
        (e 0 ^ 3 * T * (w ^ 3 - ι α)) * hR' + (-(e 0) ^ 3 * ι β * (m ^ 3 - ι γ)) * hT +
        (-(e 2 ^ 2 + e 2 * m * e 0 + m ^ 2 * e 0 ^ 2) *
          (ι κ ^ 3 * (w ^ 3 - ι α) - ι β ^ 2 * (w ^ 3 - ι γ))) * hme
    exact key
  · exact absurd (by rw [he1, he0]; ring) hS

end

end Paper60.OpusBases.Genus4

#print axioms Paper60.OpusBases.Genus4.not_cube
#print axioms Paper60.OpusBases.Genus4.mobAct_of
#print axioms Paper60.OpusBases.Genus4.ruling
