import Paper60.Row40.DiscAction

/-! # The projective action on the discriminant has order at most two

A determinant comparison transports the two tests over ℤ[√5].
The same comparison shows that a transformation fixing each line is scalar.
-/

namespace Paper60.Row40
open Matrix Lines

noncomputable section

private def frame (i j k : Fin 5) : M3 := ![line i, line j, line k]

private theorem frame_eq {B C : M3} {p : Fin 5 → Fin 5} {a : Fin 5 → ℂ}
    (h : ∀ i, line i ᵥ* B = a i • (line (p i) ᵥ* C)) (i j k : Fin 5) :
    frame i j k * B = Matrix.diagonal ![a i, a j, a k] * (frame (p i) (p j) (p k) * C) := by
  ext s t
  rw [Matrix.diagonal_mul]
  fin_cases s
  · exact congrFun (h i) t
  · exact congrFun (h j) t
  · exact congrFun (h k) t

private theorem minor_transform {B C : M3} {p : Fin 5 → Fin 5} {a : Fin 5 → ℂ}
    (h : ∀ i, line i ᵥ* B = a i • (line (p i) ᵥ* C)) (i j k : Fin 5) :
    embed (minor i j k) * B.det =
      a i * a j * a k * (embed (minor (p i) (p j) (p k)) * C.det) := by
  have he := congrArg Matrix.det (frame_eq h i j k)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at he
  unfold frame at he
  rw [det_line, det_line] at he
  simpa [Fin.prod_univ_succ, mul_assoc] using he

private theorem good {i j k : Fin 5} (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    embed (minor i j k) ≠ 0 := by
  rw [← map_zero embed, Ne, embed_injective.eq_iff]
  exact (general_position i j k).mpr h

section
variable {B : M3} {p : Fin 5 → Fin 5} {a : Fin 5 → ℂ}
    (ha : ∀ i, a i ≠ 0)
    (ht : ∀ i j k, embed (minor i j k) * B.det =
      a i * a j * a k * embed (minor (p i) (p j) (p k)))

include ha ht in
private theorem preserve_test {i j k l m : Fin 5} {z : R} (h : test i j k l m z) :
    test (p i) (p j) (p k) (p l) (p m) z := by
  unfold test at h ⊢
  apply embed_injective
  simp only [map_mul]
  have h' := congrArg embed h
  simp only [map_mul] at h'
  apply mul_left_cancel₀ (show a i * a j * a k * (a i * a l * a m) ≠ 0 from
    mul_ne_zero (mul_ne_zero (mul_ne_zero (ha _) (ha _)) (ha _))
      (mul_ne_zero (mul_ne_zero (ha _) (ha _)) (ha _)))
  calc
    _ = embed 2 * (a i * a j * a k * embed (minor (p i) (p j) (p k))) *
        (a i * a l * a m * embed (minor (p i) (p l) (p m))) := by ring
    _ = embed (5 + z) * (a i * a j * a l * embed (minor (p i) (p j) (p l))) *
        (a i * a k * a m * embed (minor (p i) (p k) (p m))) := by
      rw [← ht, ← ht, ← ht, ← ht]
      linear_combination B.det ^ 2 * h'
    _ = _ := by ring

include ha ht in
private theorem perm_shape (hd : B.det ≠ 0) :
    p = id ∨ p = ![1,0,2,4,3] := by
  have hi (i j k : Fin 5) (hne : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
      p i ≠ p j ∧ p i ≠ p k ∧ p j ≠ p k := by
    apply (general_position _ _ _).mp
    intro hz
    exact mul_ne_zero (good hne) hd (by rw [ht, hz, map_zero, mul_zero])
  have d : distinct (p 0) (p 1) (p 2) (p 3) (p 4) := by
    have d₁ := hi 0 1 2 (by decide)
    have d₂ := hi 0 3 4 (by decide)
    have d₃ := hi 1 3 4 (by decide)
    have d₄ := hi 2 3 4 (by decide)
    exact ⟨⟨d₁.1,d₁.2.1,d₂.1,d₂.2.1⟩, ⟨d₁.2.2,d₃.1,d₃.2.1⟩, ⟨d₄.1,d₄.2.1⟩, d₂.2.2⟩
  rcases permutations _ _ _ _ _ d (preserve_test ha ht test₀) (preserve_test ha ht test₁)
    with ⟨h₀,h₁,h₂,h₃,h₄⟩ | ⟨h₀,h₁,h₂,h₃,h₄⟩
  · left
    funext j
    fin_cases j <;> assumption
  · right
    funext j
    fin_cases j <;> assumption
end

private theorem same_action {B C : M3} (hc : C.det ≠ 0)
    {p : Fin 5 → Fin 5} {a b : Fin 5 → ℂ}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hB : ∀ i, line i ᵥ* B = a i • line (p i))
    (hC : ∀ i, line i ᵥ* C = b i • line (p i)) :
    ∃ c : ℂ, c ≠ 0 ∧ B = c • C := by
  let c (i : Fin 5) := a i / b i
  have hn i : c i ≠ 0 := div_ne_zero (ha _) (hb _)
  have he (i : Fin 5) : line i ᵥ* B = c i • (line (id i) ᵥ* C) := by
    rw [id_eq, hB, hC, smul_smul, div_mul_cancel₀ _ (hb i)]
  have hd (i j k : Fin 5) (hne : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
      B.det = c i * c j * c k * C.det := by
    apply mul_left_cancel₀ (good hne)
    rw [minor_transform he, id_eq, id_eq, id_eq]
    ring
  have h₀ : c 0 = c 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (hn 3) (hn 4))
    apply mul_right_cancel₀ hc
    exact (hd 3 4 0 (by decide)).symm.trans (hd 3 4 2 (by decide))
  have h₁ : c 1 = c 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (hn 3) (hn 4))
    apply mul_right_cancel₀ hc
    exact (hd 3 4 1 (by decide)).symm.trans (hd 3 4 2 (by decide))
  refine ⟨c 2, hn _, ?_⟩
  have hu : IsUnit (frame 0 1 2) := by
    rw [Matrix.isUnit_iff_isUnit_det, frame, det_line, isUnit_iff_ne_zero]
    exact good (by decide)
  apply hu.mul_right_inj.mp
  rw [frame_eq he 0 1 2, h₀, h₁, Matrix.mul_smul, id_eq, id_eq, id_eq]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> rfl

private theorem alternatives {B : M3} (hd : B.det ≠ 0) (h : PreservesDiscriminant B) :
    ∃ p : Fin 5 → Fin 5, (p = id ∨ p = ![1,0,2,4,3]) ∧
      ∃ a : Fin 5 → ℂ, (∀ i, a i ≠ 0) ∧ ∀ i, line i ᵥ* B = a i • line (p i) := by
  obtain ⟨p,a,ha,he⟩ := disc_action h
  refine ⟨p, perm_shape ha ?_ hd, a, ha, he⟩
  intro i j k
  have e : ∀ i, line i ᵥ* B = a i • (line (p i) ᵥ* (1 : M3)) := by simpa using he
  simpa using minor_transform e i j k

open Classical in
def discLabel (B : M3) : Bool :=
  decide (∃ a : Fin 5 → ℂ, (∀ i, a i ≠ 0) ∧ ∀ i, line i ᵥ* B = a i • line i)

theorem discLabel_eq {B C : M3} (hb : B.det ≠ 0) (hc : C.det ≠ 0)
    (hB : PreservesDiscriminant B) (hC : PreservesDiscriminant C)
    (hl : discLabel B = discLabel C) : ∃ c : ℂ, c ≠ 0 ∧ B = c • C := by
  simp only [discLabel, decide_eq_decide] at hl
  by_cases h : ∃ a : Fin 5 → ℂ, (∀ i, a i ≠ 0) ∧ ∀ i, line i ᵥ* B = a i • line i
  · obtain ⟨b,hb',he'⟩ := hl.mp h
    obtain ⟨a,ha,he⟩ := h
    exact same_action (p := id) hc ha hb' he he'
  have hn := mt hl.mpr h
  obtain ⟨p,hp,a,ha,he⟩ := alternatives hb hB
  obtain ⟨q,hq,b,hb',he'⟩ := alternatives hc hC
  rcases hp with rfl | rfl
  · exact (h ⟨a,ha,he⟩).elim
  rcases hq with rfl | rfl
  · exact (hn ⟨b,hb',he'⟩).elim
  exact same_action hc ha hb' he he'

end
end Paper60.Row40
