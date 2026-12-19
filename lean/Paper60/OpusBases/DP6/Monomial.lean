import Paper60.OpusBases.DP6.Lie

/-! # Matrices normalizing the torus are monomial

* `monomial_of_diagAff`: if `A` is invertible and `A⁻¹ D1 A`, `A⁻¹ D2 A` are diagonal-affine, then
  `A` is monomial, `A i j ≠ 0 ↔ i = π j`, with `π` injective and induced by an affine map of the
  weight lattice: `wt (π j) = aff (π 0) (π 1) (π 3) j`.
* `goodSet`: the triples `(π 0, π 1, π 3)` of affine bijections of the seven weights (the hexagon
  and its centre). There are twelve of them (`goodSet_card`), the dihedral group of the hexagon.
* `pres_QS`: if every quadric of a space `Q` that is singular at a nonzero common zero of `Q` lies
  in `QS` ("Step 1"), and such quadrics span `QS` (for instance, each binomial is singular at a
  nonzero common zero of `Q`: `span_of_vert`), then every invertible transport of `Q` transports
  `QS`.
* `classify`: under these hypotheses every invertible transport of `Q` is monomial with triple in
  `goodSet`; two of them with the same triple differ by an invertible diagonal matrix
  (`eq_mul_diagonal`).
-/

namespace Paper60.OpusBases.DP6

open Matrix Finset

/-- The affine map of the weight lattice sending the weights `(0,0), (1,0), (0,1)` of `z₀, z₁, z₃`
to the weights of `z_p, z_q, z_r`, evaluated at the weight of `z_j`. -/
def aff (p q r j : Fin 7) : ℤ × ℤ :=
  (w1 p + (w1 q - w1 p) * w1 j + (w1 r - w1 p) * w2 j,
    w2 p + (w2 q - w2 p) * w1 j + (w2 r - w2 p) * w2 j)

/-- The affine map maps the seven weights injectively into themselves. -/
def goodB (p q r : Fin 7) : Bool :=
  (List.finRange 7).all (fun j => (List.finRange 7).any fun i => wt i == aff p q r j) &&
    (List.finRange 7).all fun j => (List.finRange 7).all fun j' =>
      aff p q r j != aff p q r j' || j == j'

/-- The admissible triples. -/
def goodSet : Finset (Fin 7 × Fin 7 × Fin 7) :=
  Finset.univ.filter fun t => goodB t.1 t.2.1 t.2.2 = true

/-- **Twelve symmetries of the hexagon.** -/
theorem goodSet_card : goodSet.card = 12 := by decide +kernel

theorem mem_goodSet {π : Fin 7 → Fin 7} (hπ : Function.Injective π)
    (haff : ∀ j, wt (π j) = aff (π 0) (π 1) (π 3) j) : (π 0, π 1, π 3) ∈ goodSet := by
  simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, goodB, Bool.and_eq_true,
    List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq, true_and]
  refine ⟨fun j => ⟨π j, haff j⟩, fun j j' => ?_⟩
  by_cases h : aff (π 0) (π 1) (π 3) j = aff (π 0) (π 1) (π 3) j'
  · right
    rw [← haff, ← haff] at h
    exact hπ (wt_injective h)
  · exact Or.inl h

/-- The triple determines the permutation. -/
theorem eq_of_triple {π π' : Fin 7 → Fin 7}
    (haff : ∀ j, wt (π j) = aff (π 0) (π 1) (π 3) j)
    (haff' : ∀ j, wt (π' j) = aff (π' 0) (π' 1) (π' 3) j)
    (h : (π 0, π 1, π 3) = (π' 0, π' 1, π' 3)) : π = π' := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h0, h1, h3⟩ := h
  funext j
  apply wt_injective
  rw [haff, haff', h0, h1, h3]

/-- **Monomiality.** -/
theorem monomial_of_diagAff {A : Matrix (Fin 7) (Fin 7) ℂ} (hdet : A.det ≠ 0)
    (h1 : DiagAff (A⁻¹ * D1 * A)) (h2 : DiagAff (A⁻¹ * D2 * A)) :
    ∃ π : Fin 7 → Fin 7, (∀ i j, A i j ≠ 0 ↔ i = π j) ∧ Function.Injective π ∧
      ∀ j, wt (π j) = aff (π 0) (π 1) (π 3) j := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  obtain ⟨X1, hX1d⟩ : ∃ X, X = A⁻¹ * D1 * A := ⟨_, rfl⟩
  obtain ⟨X2, hX2d⟩ : ∃ X, X = A⁻¹ * D2 * A := ⟨_, rfl⟩
  rw [← hX1d] at h1
  rw [← hX2d] at h2
  have hX1 : A * X1 = D1 * A := by
    rw [hX1d, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  have hX2 : A * X2 = D2 * A := by
    rw [hX2d, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  have entry : ∀ {X D : Matrix (Fin 7) (Fin 7) ℂ} {w : Fin 7 → ℤ}, DiagAff X →
      D = diagonal (fun i => (w i : ℂ)) → A * X = D * A → ∀ i j, A i j * X j j = (w i : ℂ) * A i j := by
    intro X D w hX hD hAX i j
    have := congrFun (congrFun hAX i) j
    rw [Matrix.mul_apply, Finset.sum_eq_single j, hD, diagonal_mul] at this
    · exact this
    · intro b _ hb
      rw [hX.1 b j hb, mul_zero]
    · simp
  have e1 := entry h1 rfl hX1
  have e2 := entry h2 rfl hX2
  have hw : ∀ i j, A i j ≠ 0 → (w1 i : ℂ) = X1 j j ∧ (w2 i : ℂ) = X2 j j := by
    intro i j hij
    constructor
    · have := e1 i j
      exact (mul_left_cancel₀ hij (by rw [this, mul_comm])).symm
    · have := e2 i j
      exact (mul_left_cancel₀ hij (by rw [this, mul_comm])).symm
  have hex : ∀ j, ∃ i, A i j ≠ 0 := by
    intro j
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hdet (det_eq_zero_of_column_eq_zero j h)
  choose π hπ using hex
  have huniq : ∀ i j, A i j ≠ 0 → i = π j := by
    intro i j hij
    apply wt_injective
    obtain ⟨a1, a2⟩ := hw i j hij
    obtain ⟨b1, b2⟩ := hw (π j) j (hπ j)
    simp only [wt, Prod.mk.injEq]
    exact ⟨by exact_mod_cast a1.trans b1.symm, by exact_mod_cast a2.trans b2.symm⟩
  refine ⟨π, fun i j => ⟨huniq i j, fun h => h ▸ hπ j⟩, ?_, ?_⟩
  · intro j j' hjj
    by_contra hne
    apply hdet
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨Pi.single j (A (π j) j') - Pi.single j' (A (π j) j), ?_, ?_⟩
    · intro h0
      have := congrFun h0 j
      simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero,
        Pi.zero_apply] at this
      exact hπ j' (hjj ▸ this)
    · funext i
      simp only [mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Pi.zero_apply]
      by_cases hi : i = π j
      · rw [hi]
        ring
      · have a : A i j = 0 := by
          by_contra h
          exact hi (huniq i j h)
        have b : A i j' = 0 := by
          by_contra h
          exact hi (hjj ▸ huniq i j' h)
        rw [a, b]
        ring
  · intro j
    have hj := hw (π j) j (hπ j)
    have g0 := hw (π 0) 0 (hπ 0)
    have g1 := hw (π 1) 1 (hπ 1)
    have g3 := hw (π 3) 3 (hπ 3)
    have d1 := h1.2 j
    have d2 := h2.2 j
    simp only [aff, wt, Prod.mk.injEq]
    constructor
    · have : ((w1 (π j) : ℤ) : ℂ) =
          ((w1 (π 0) + (w1 (π 1) - w1 (π 0)) * w1 j + (w1 (π 3) - w1 (π 0)) * w2 j : ℤ) : ℂ) := by
        push_cast
        rw [hj.1, d1, ← g0.1, ← g1.1, ← g3.1]
      exact_mod_cast this
    · have : ((w2 (π j) : ℤ) : ℂ) =
          ((w2 (π 0) + (w2 (π 1) - w2 (π 0)) * w1 j + (w2 (π 3) - w2 (π 0)) * w2 j : ℤ) : ℂ) := by
        push_cast
        rw [hj.2, d2, ← g0.2, ← g1.2, ← g3.2]
      exact_mod_cast this

/-! ### From Step 1 to the classification -/

/-- The quadrics of `Q` that are singular at some nonzero common zero of `Q`. -/
def singQ (Q : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ)) : Set (Matrix (Fin 7) (Fin 7) ℂ) :=
  {E | E ∈ Q ∧ ∃ p : Fin 7 → ℂ, p ≠ 0 ∧ InZ Q p ∧ E *ᵥ p = 0}

/-- **The surface quadrics are transported**, if they are spanned by quadrics of `Q` singular at
common zeros of `Q` (`hspan`), and all such quadrics lie in `QS` (Step 1, `hstep`). -/
theorem pres_QS {Q : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ)}
    (hstep : ∀ x : Fin 7 → ℂ, x ≠ 0 → InZ Q x → ∀ E ∈ Q, E *ᵥ x = 0 → E ∈ QS)
    (hspan : QS ≤ Submodule.span ℂ (singQ Q))
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : Pres Q A) (hdet : A.det ≠ 0) : Pres QS A := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  intro E hE
  refine Pres.of_span (S := singQ Q) ?_ E (hspan hE)
  rintro F ⟨hFQ, p, hp0, hpZ, hFp⟩
  have hx0 : A⁻¹ *ᵥ p ≠ 0 := by
    intro h
    apply hp0
    have := congrArg (fun v => A *ᵥ v) h
    simpa [mulVec_mulVec, mul_nonsing_inv _ hu] using this
  have hxZ : InZ Q (A⁻¹ *ᵥ p) := (hA.inv hdet).inZ hpZ
  apply hstep _ hx0 hxZ _ (hA _ hFQ)
  rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one, ← mulVec_mulVec,
    hFp, mulVec_zero]

/-- `hspan` holds if every binomial is singular at a nonzero common zero of `Q`. -/
theorem span_of_vert {Q : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ)} (hBQ : ∀ l, B l ∈ Q)
    (hvert : ∀ l, ∃ p : Fin 7 → ℂ, p ≠ 0 ∧ InZ Q p ∧ B l *ᵥ p = 0) :
    QS ≤ Submodule.span ℂ (singQ Q) := by
  rw [QS, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  exact Submodule.subset_span ⟨hBQ l, hvert l⟩

/-- **Classification.** Every invertible transport of `Q` is monomial with an admissible triple. -/
theorem classify {Q : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ)}
    (hstep : ∀ x : Fin 7 → ℂ, x ≠ 0 → InZ Q x → ∀ E ∈ Q, E *ᵥ x = 0 → E ∈ QS)
    (hspan : QS ≤ Submodule.span ℂ (singQ Q))
    {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : Pres Q A) (hdet : A.det ≠ 0) :
    ∃ π : Fin 7 → Fin 7, (∀ i j, A i j ≠ 0 ↔ i = π j) ∧ (π 0, π 1, π 3) ∈ goodSet ∧
      ∀ j, wt (π j) = aff (π 0) (π 1) (π 3) j := by
  obtain ⟨h1, h2⟩ := diagAff_conj (pres_QS hstep hspan hA hdet) hdet
  obtain ⟨π, hsupp, hinj, haff⟩ := monomial_of_diagAff hdet h1 h2
  exact ⟨π, hsupp, mem_goodSet hinj haff, haff⟩

/-- Two monomial matrices with the same pattern differ by an invertible diagonal factor. -/
theorem eq_mul_diagonal {A A' : Matrix (Fin 7) (Fin 7) ℂ} {π : Fin 7 → Fin 7}
    (h : ∀ i j, A i j ≠ 0 ↔ i = π j) (h' : ∀ i j, A' i j ≠ 0 ↔ i = π j) :
    ∃ ν : Fin 7 → ℂ, (∀ j, ν j ≠ 0) ∧ A = A' * diagonal ν := by
  refine ⟨fun j => A (π j) j / A' (π j) j, fun j => div_ne_zero ((h _ j).mpr rfl)
    ((h' _ j).mpr rfl), ?_⟩
  ext i j
  rw [mul_diagonal]
  by_cases hi : i = π j
  · subst hi
    rw [mul_div_cancel₀ _ ((h' _ j).mpr rfl)]
  · have a : A i j = 0 := by
      by_contra hc
      exact hi ((h i j).mp hc)
    have b : A' i j = 0 := by
      by_contra hc
      exact hi ((h' i j).mp hc)
    rw [a, b, zero_mul]

end Paper60.OpusBases.DP6
