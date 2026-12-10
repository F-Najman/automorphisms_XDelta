import Paper60.Level63PassportRootCases
import Paper60.Level63PassportMobius

/-! The exact geometric upper bound from the branch places of the explicit pencil. -/

namespace Paper60.Level63

open TauCeti Polynomial
open scoped Paper60.Level63 Polynomial

noncomputable section

set_option linter.concreteInstances false
variable [IsGalois pencilField CoverField]

private theorem chartPlace_markedValue (e : pencilField ≃ₐ[ℂ] RatFunc ℂ)
    (P : Place ℂ pencilField) : Passport.chartPlace (markedValue e P) = P.map e := by
  classical
  by_cases h : P.map e = Place.infty ℂ
  · rw [markedValue_of_map_eq_infty e P h, h]
    rfl
  · simp only [markedValue, ite_eq_right h, Passport.chartPlace]
    exact (chartValue_spec e P h).symm

private theorem exclude_normalized_actual {n : ℕ} {r : ℂ} (hr : r^2+12*r+144 = 0)
    (hf : ∀ t ∈ [none,some 20,some r,some (-12-r)],
      1 < ((Passport.chartPlace t).map pencilRatFuncEquiv).ramificationIdxIn CoverField)
    (h : ∃ (e : pencilField ≃ₐ[ℂ] RatFunc ℂ) (p : ℂ[X]) (l : List (Option ℂ)),
      Passport.PolynomialPassport p n l ∧
        ∀ Q : Place ℂ pencilField, 1 < Q.ramificationIdxIn CoverField → markedValue e Q ∈ l) : False := by
  obtain ⟨e,p,l,hpoly,hmark⟩ := h
  apply Passport.no_polynomialPassport_of_middle_marks pencilRatFuncEquiv.symm e hpoly
    (fun P ↦ 1 < P.ramificationIdxIn CoverField) hr
  · simpa only [AlgEquiv.symm_symm] using hf
  · intro P hP
    exact ⟨markedValue e P, hmark P hP, (chartPlace_markedValue e P).symm⟩

/-- None of the four possible strict overgroups survives the actual marked quartic. -/
theorem card_coverAut_eq_96_of_four_marked_places
    (h96 : Module.finrank pencilField CoverField = 96) (hm : PencilBranchSignature)
    {r : ℂ} (hr : r^2+12*r+144 = 0)
    (h20 : 1 < (pencilAffinePlace 20).ramificationIdxIn CoverField)
    (hram : 1 < (pencilAffinePlace r).ramificationIdxIn CoverField)
    (hs : 1 < (pencilAffinePlace (-12-r)).ramificationIdxIn CoverField) :
    Nat.card CoverAut = 96 := by
  apply card_coverAut_eq_96_of_no_actual_passport h96 hm
  intro hp
  have hf : ∀ t ∈ [none,some 20,some r,some (-12-r)],
      1 < ((Passport.chartPlace t).map pencilRatFuncEquiv).ramificationIdxIn CoverField := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · change 1 < pencilInfinityPlace.ramificationIdxIn CoverField
      rw [pencilInfinity_ramificationIdx]
      decide
    · exact h20
    · exact hram
    · exact hs
  rcases hp with ⟨_,hp⟩ | ⟨_,hp⟩ | ⟨_,hp⟩ | ⟨_,hp⟩
  · obtain ⟨f,g,h⟩ := threeNamedPencilFibers_of_perm hp
    exact exclude_normalized_actual hr hf (actual_normalized_index_two hm f g h)
  · obtain ⟨f,g,h⟩ := threeNamedPencilFibers_of_perm hp
    exact exclude_normalized_actual hr hf (actual_normalized_index_three hm f g h)
  · obtain ⟨f,g,h⟩ := threeNamedPencilFibers_of_perm hp
    exact exclude_normalized_actual hr hf (actual_normalized_index_four hm f g h)
  · obtain ⟨f,g,h⟩ := threeNamedPencilFibers_of_perm hp
    exact exclude_normalized_actual hr hf (actual_normalized_index_seven hm f g h)

omit [IsGalois pencilField CoverField] in
private theorem pencil_branch_values_distinct {r : ℂ} (hr : r^2+12*r+144 = 0) :
    (20 : ℂ) ≠ r ∧ (20 : ℂ) ≠ -12-r ∧ r ≠ -12-r := by
  have ht : (-12-r)^2+12*(-12-r)+144 = 0 := by linear_combination hr
  refine ⟨?_,?_,?_⟩
  · intro he
    rw [← he] at hr
    norm_num at hr
  · intro he
    rw [← he] at ht
    norm_num at ht
  · intro he
    have hh : r = -6 := by linear_combination (1/2 : ℂ) * he
    rw [hh] at hr
    norm_num at hr

/-- The two exact pencil square identities suffice for the full order-96 upper bound. -/
theorem card_coverAut_eq_96_of_pencil_squares
    (h96 : Module.finrank pencilField CoverField = 96)
    {r c₁ c₂ : ℂ} (hr : r^2+12*r+144 = 0)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s₁ s₂ : CoverField)
    (hs₁ : (QuotientPencil.parameter - algebraMap ℂ CoverField 20) *
      (QuotientPencil.parameter - algebraMap ℂ CoverField r) =
        algebraMap ℂ CoverField c₁ * s₁^2)
    (hs₂ : (QuotientPencil.parameter - algebraMap ℂ CoverField 20) *
      (QuotientPencil.parameter - algebraMap ℂ CoverField (-12-r)) =
        algebraMap ℂ CoverField c₂ * s₂^2) :
    Nat.card CoverAut = 96 := by
  obtain ⟨h20r,h20s,hrs⟩ := pencil_branch_values_distinct hr
  have hm := pencilBranchSignature_of_two_squares h96 h20r h20s hrs hc₁ hc₂ s₁ s₂ hs₁ hs₂
  exact card_coverAut_eq_96_of_four_marked_places h96 hm hr
    (pencilAffine_ramifies_of_square h20r hc₁ s₁ hs₁)
    (pencilAffine_ramifies_of_square h20r.symm hc₁ s₁ (by simpa only [mul_comm] using hs₁))
    (pencilAffine_ramifies_of_square h20s.symm hc₂ s₂ (by simpa only [mul_comm] using hs₂))

/-- The archived square identities use the pairs `(r,-12-r)` and `(20,r)`. -/
theorem card_coverAut_eq_96_of_pencil_squares_centered_at_root
    (h96 : Module.finrank pencilField CoverField = 96)
    {r : ℂ} (hr : r^2+12*r+144 = 0) (s₁ s₂ : CoverField)
    (hs₁ : (QuotientPencil.parameter - algebraMap ℂ CoverField r) *
      (QuotientPencil.parameter - algebraMap ℂ CoverField (-12-r)) = s₁^2)
    (hs₂ : (QuotientPencil.parameter - algebraMap ℂ CoverField 20) *
      (QuotientPencil.parameter - algebraMap ℂ CoverField r) = s₂^2) :
    Nat.card CoverAut = 96 := by
  obtain ⟨h20r,h20s,hrs⟩ := pencil_branch_values_distinct hr
  have h₁ : (QuotientPencil.parameter - algebraMap ℂ CoverField r) *
      (QuotientPencil.parameter - algebraMap ℂ CoverField (-12-r)) =
        algebraMap ℂ CoverField 1 * s₁^2 := by simpa using hs₁
  have h₂ : (QuotientPencil.parameter - algebraMap ℂ CoverField r) *
      (QuotientPencil.parameter - algebraMap ℂ CoverField 20) =
        algebraMap ℂ CoverField 1 * s₂^2 := by simpa [mul_comm] using hs₂
  have hn : (1 : ℂ) ≠ 0 := one_ne_zero
  have hm := pencilBranchSignature_of_two_squares h96 h20r.symm hrs h20s hn hn s₂ s₁ h₂ h₁
  exact card_coverAut_eq_96_of_four_marked_places h96 hm hr
    (pencilAffine_ramifies_of_square h20r hn s₂ (by simpa only [mul_comm] using h₂))
    (pencilAffine_ramifies_of_square hrs hn s₁ h₁)
    (pencilAffine_ramifies_of_square hrs.symm hn s₁ (by simpa only [mul_comm] using h₁))

end
end Paper60.Level63
