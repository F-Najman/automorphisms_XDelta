import Paper60.Level63BasePassportRootCases
import Paper60.Level63PassportMobius

/-! # Proposition 9.1: `X₀(63)` has exactly 48 automorphisms

The 96 automorphisms of the exceptional cover descend to 48 distinct automorphisms of
`X₀(63)` (`card_descentHom_range`). For the upper bound, the degree-six pencil parameter
descends to `X₀(63)`, and the meromorphic field of `X₀(63)` is Galois of degree 48 over the
rational field it generates, with the same branch signature `(0; 2, 2, 2, 3)` and the same
four branch values `∞, 20, r, -12-r` as upstairs (the cover is unramified). Riemann–Hurwitz
in genus five again leaves overgroups of index 2, 3, 4 and 7, and Codex's branch-invariant
obstruction excludes all four. This file is Codex's `Level63PassportUpper` transported to
the base. Consequently every automorphism of `X₀(63)` lifts to the exceptional cover. -/

namespace Paper60.Level63.Base

open TauCeti Polynomial
open scoped Paper60.Level63 Polynomial

noncomputable section

set_option linter.concreteInstances false

section Upper

variable [IsGalois basePencilField BaseField]

private theorem chartPlace_markedValue (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ)
    (P : Place ℂ basePencilField) : Passport.chartPlace (markedValue e P) = P.map e := by
  classical
  by_cases h : P.map e = Place.infty ℂ
  · rw [markedValue_of_map_eq_infty e P h, h]
    rfl
  · simp only [markedValue, ite_eq_right h, Passport.chartPlace]
    exact (chartValue_spec e P h).symm

private theorem exclude_normalized_actual {n : ℕ} {r : ℂ} (hr : r^2+12*r+144 = 0)
    (hf : ∀ t ∈ [none,some 20,some r,some (-12-r)],
      1 < ((Passport.chartPlace t).map pencilRatFuncEquiv).ramificationIdxIn BaseField)
    (h : ∃ (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (p : ℂ[X]) (l : List (Option ℂ)),
      Passport.PolynomialPassport p n l ∧
        ∀ Q : Place ℂ basePencilField, 1 < Q.ramificationIdxIn BaseField →
          markedValue e Q ∈ l) : False := by
  obtain ⟨e,p,l,hpoly,hmark⟩ := h
  apply Passport.no_polynomialPassport_of_middle_marks pencilRatFuncEquiv.symm e hpoly
    (fun P ↦ 1 < P.ramificationIdxIn BaseField) hr
  · simpa only [AlgEquiv.symm_symm] using hf
  · intro P hP
    exact ⟨markedValue e P, hmark P hP, (chartPlace_markedValue e P).symm⟩

/-- None of the four possible strict overgroups survives the marked quartic. -/
theorem card_baseAut_le_48_of_four_marked_places
    (h48 : Module.finrank basePencilField BaseField = 48) (hm : PencilBranchSignature)
    {r : ℂ} (hr : r^2+12*r+144 = 0)
    (h20 : 1 < (pencilAffinePlace 20).ramificationIdxIn BaseField)
    (hram : 1 < (pencilAffinePlace r).ramificationIdxIn BaseField)
    (hs : 1 < (pencilAffinePlace (-12-r)).ramificationIdxIn BaseField) :
    Nat.card BaseAut ≤ 48 := by
  apply card_baseAut_le_48_of_no_actual_passport h48 hm
  intro hp
  have hf : ∀ t ∈ [none,some 20,some r,some (-12-r)],
      1 < ((Passport.chartPlace t).map pencilRatFuncEquiv).ramificationIdxIn BaseField := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · change 1 < pencilInfinityPlace.ramificationIdxIn BaseField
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

omit [IsGalois basePencilField BaseField] in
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

/-- The archived square identities upstairs, with the pairs `(r,-12-r)` and `(20,r)`,
bound the automorphism group of `X₀(63)`. -/
theorem card_baseAut_le_48_of_pencil_squares_centered_at_root
    (h48 : Module.finrank basePencilField BaseField = 48)
    {r : ℂ} (hr : r^2+12*r+144 = 0) (s₁ s₂ : CoverField)
    (hs₁ : (QuotientPencil.parameter - algebraMap ℂ CoverField r) *
      (QuotientPencil.parameter - algebraMap ℂ CoverField (-12-r)) = s₁^2)
    (hs₂ : (QuotientPencil.parameter - algebraMap ℂ CoverField 20) *
      (QuotientPencil.parameter - algebraMap ℂ CoverField r) = s₂^2) :
    Nat.card BaseAut ≤ 48 := by
  obtain ⟨h20r,h20s,hrs⟩ := pencil_branch_values_distinct hr
  have h₁ : (QuotientPencil.parameter - algebraMap ℂ CoverField r) *
      (QuotientPencil.parameter - algebraMap ℂ CoverField (-12-r)) =
        algebraMap ℂ CoverField 1 * s₁^2 := by simpa using hs₁
  have h₂ : (QuotientPencil.parameter - algebraMap ℂ CoverField r) *
      (QuotientPencil.parameter - algebraMap ℂ CoverField 20) =
        algebraMap ℂ CoverField 1 * s₂^2 := by simpa [mul_comm] using hs₂
  have hn : (1 : ℂ) ≠ 0 := one_ne_zero
  have hm := pencilBranchSignature_of_two_squares h48 h20r.symm hrs h20s hn hn s₂ s₁ h₂ h₁
  exact card_baseAut_le_48_of_four_marked_places h48 hm hr
    (pencilAffine_ramifies_of_square h20r hn s₂ (by simpa only [mul_comm] using h₂))
    (pencilAffine_ramifies_of_square hrs hn s₁ h₁)
    (pencilAffine_ramifies_of_square hrs.symm hn s₁ (by simpa only [mul_comm] using h₁))

end Upper

open QuotientPencil CanonicalOrbit CanonicalGenerators in
/-- The upper bound: `X₀(63)` has at most 48 automorphisms. -/
theorem card_baseAut_le_48 : Nat.card BaseAut ≤ 48 := by
  let : IsGalois basePencilField BaseField := basePencilField_isGalois
  let r := BranchObstruction.pencilBranchRoot z
  have hr : r^2+12*r+144 = 0 :=
    BranchObstruction.pencilBranchRoot_equation z
      (by simpa only [rootEquation] using z_rootEquation)
  obtain ⟨s₁,s₂,hs₁,hs₂⟩ := SexticChart.parameter_branch_squares r hr
  exact card_baseAut_le_48_of_pencil_squares_centered_at_root finrank_basePencilField hr
    s₁ s₂ hs₁ hs₂

end

end Paper60.Level63.Base

namespace Paper60.Level63

/-- Proposition 9.1: the compact modular curve `X₀(63)` has exactly 48 automorphisms. -/
theorem card_baseAut_eq_48 : Nat.card BaseAut = 48 :=
  le_antisymm Base.card_baseAut_le_48
    (card_descentHom_range ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- Every automorphism of `X₀(63)` lifts to the exceptional cover `X_{Δ₆₃}(63)`, so
`Aut(X_{Δ₆₃}(63))/⟨δ⟩ ≅ Aut(X₀(63))`. -/
theorem all_baseAut_lift (a : BaseAut) : Nonempty (CurveLifts a) := by
  have : Finite BaseAut := Base.finiteBaseAut
  have he : descentHom.range = ⊤ :=
    Subgroup.eq_of_le_of_card_ge le_top
      (by rw [Subgroup.card_top, card_baseAut_eq_48, card_descentHom_range])
  exact (mem_descentHom_range a).mp (he ▸ Subgroup.mem_top a)

/-- The centralizer of the deck, modulo the kernel of the descent, is the full automorphism group
of `X₀(63)`. Since the deck is central and the kernel is generated by it, this is
`Aut(X) ⧸ ⟨δ⟩ ≃* Aut(X₀(63))`; see `quotientZpowersDeckEquivBaseAut` in `Level63Proposition91.lean`. -/
noncomputable def quotientDeckEquivBaseAut : (descending ⧸ descentHom.ker) ≃* BaseAut :=
  quotientDeckEquivBase all_baseAut_lift

end Paper60.Level63
