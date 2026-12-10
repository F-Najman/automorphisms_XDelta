import Paper60.Level63DeckCentral
import Paper60.Level63BaseOrder
import Paper60.Level63StructureTable

/-! Proposition 9.1: `Aut(X₀(63)) ≅ S₄ × C₂`.

The 96 automorphisms of `X_{Δ₆₃}(63)` are the words in two explicit canonical matrices.
An automorphism is determined by its projective action on the nine coordinate ratios, and the
composite of two automorphisms acts through the product of their matrices (in the opposite
order). Since every automorphism is one of the 96 words, the composite of a generator with a
word is again a word, and which one is read off from the reduced orbit rows modulo the prime
above 127 (`StructureTable.mul_action`), by the same separation argument as
`CanonicalOrbit.separated_words`. The deck involution is the word `32`. The explicit labelling
`StructureTable.label` of the words by `S₄ × C₂` is then a surjective homomorphism with kernel
`{1, deck}`, and `Aut(X₀(63)) ≅ Aut(X_{Δ₆₃}(63))/⟨δ⟩`. -/

namespace Paper60.Level63

open CanonicalQExpansion CanonicalOrbit TauCeti.RiemannSurface MeromorphicFunction StructureTable
open Matrix
open scoped Matrix MatrixGroups

noncomputable section

namespace BaseStructure

private instance : Fact (Nat.Prime 127) := ⟨by decide⟩

/-! ### Separation of projective matrices by reduction -/

private abbrev RR := CanonicalField.R

private theorem map_start' {S : Type*} [CommRing S] (f : RR →+* S) :
    f ∘ (start : Fin 9 → RR) = (start : Fin 9 → S) := by
  ext j
  fin_cases j <;> norm_num [start, map_ofNat]

private theorem map_start_vecMul {S : Type*} [CommRing S] (f : RR →+* S) (M : Mat RR) :
    f ∘ (start ᵥ* M) = start ᵥ* M.map f := by
  funext k
  exact (f.map_vecMul _ _ k).trans (by rw [map_start'])

/-- Two matrices over the coefficient ring that are proportional after the complex embedding
send the initial row to proportional reduced rows. -/
theorem separation {M₁ M₂ : Mat RR} {c : ℂ}
    (hc : M₁.map CanonicalField.toComplex = c • M₂.map CanonicalField.toComplex)
    {k₁ k₂ : Fin 96} {s t : F} (hs : s ≠ 0) (ht : t ≠ 0)
    (h₁ : CanonicalField.reduce ∘ (start ᵥ* M₁) = s • row k₁)
    (h₂ : CanonicalField.reduce ∘ (start ᵥ* M₂) = t • row k₂) : k₁ = k₂ := by
  let w₁ := (start : Fin 9 → RR) ᵥ* M₁
  let w₂ := (start : Fin 9 → RR) ᵥ* M₂
  have proj : CanonicalField.toComplex ∘ w₁ = c • (CanonicalField.toComplex ∘ w₂) := by
    change CanonicalField.toComplex ∘ (start ᵥ* M₁) = c • (CanonicalField.toComplex ∘ (start ᵥ* M₂))
    rw [map_start_vecMul, map_start_vecMul, hc, Matrix.vecMul_smul]
  have minor (k : Fin 9) : w₁ k * w₂ 0 = w₂ k * w₁ 0 := by
    apply CanonicalField.toComplex_injective
    have hu (l : Fin 9) : CanonicalField.toComplex (w₁ l) = c * CanonicalField.toComplex (w₂ l) :=
      congrFun proj l
    rw [map_mul, map_mul, hu, hu]
    ring
  have e₁ (k : Fin 9) : CanonicalField.reduce (w₁ k) = s * row k₁ k := congrFun h₁ k
  have e₂ (k : Fin 9) : CanonicalField.reduce (w₂ k) = t * row k₂ k := congrFun h₂ k
  apply CanonicalOrbit.row_injective
  funext k
  have H := congrArg CanonicalField.reduce (minor k)
  simp only [map_mul, e₁, e₂, row_first, mul_one] at H
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  linear_combination H

private theorem pair_mod' : ∀ (a : Fin 2) (i j : Fin 9), pair (62 : F) a i j = generators a i j := by
  intro a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> decide

theorem reduces' (a : Fin 2) :
    (pair CanonicalField.z a).map CanonicalField.reduce = generators a := by
  rw [map_pair, CanonicalField.reduce_z]
  exact Matrix.ext (pair_mod' a)

theorem coe_wordUnit' (i : Fin 96) :
    (wordUnit i : Mat ℂ) = (wordMatrix (pair CanonicalField.z) i).map CanonicalField.toComplex := by
  rw [map_wordMatrix]
  change (Units.coeHom _ : GL (Fin 9) ℂ →* Mat ℂ) (((word i).map complexGenerator).prod) = _
  rw [map_list_prod, List.map_map]
  apply congrArg List.prod
  apply congrArg (fun f => (word i).map f)
  funext a
  exact (map_pair CanonicalField.toComplex CanonicalField.z a).symm

theorem reduce_word (i : Fin 96) : ∃ s : F, s ≠ 0 ∧
    CanonicalField.reduce ∘ (start ᵥ* wordMatrix (pair CanonicalField.z) i) = s • row i := by
  rw [map_start_vecMul, map_wordMatrix, funext reduces', start_mod]
  exact word_action i

/-! ### Automorphisms and their matrices -/

/-- The automorphism `u` acts on the normalized coordinate ratios through the row action
of the matrix `A`. -/
def ActsBy (u : CoverAut) (A : Mat ℂ) : Prop :=
  ∀ j, comapAlgEquiv u (ratioCoord j / ratioCoord 0) =
    (ratioCoord ᵥ* A.map (algebraMap ℂ CoverField)) j /
      (ratioCoord ᵥ* A.map (algebraMap ℂ CoverField)) 0

theorem ActsBy.ne_zero {u : CoverAut} {A : Mat ℂ} (h : ActsBy u A) :
    (ratioCoord ᵥ* A.map (algebraMap ℂ CoverField)) 0 ≠ 0 := by
  intro h0
  have h1 := h 0
  rw [div_self (ratio_ne_zero 0), map_one, h0, div_zero] at h1
  exact one_ne_zero h1

theorem actsBy_word (i : Fin 96) : ActsBy (distinctCurveAutomorphisms i) (wordUnit i : Mat ℂ) := by
  intro j
  have h := (exists_distinctCurveAutomorphisms 0).choose_spec i (MvPolynomial.X j)
  simp only [MvPolynomial.aeval_X, projectiveRatios] at h
  exact h

theorem actsBy_deck : ActsBy deck diamondMatrix := by
  intro j
  rw [map_div₀, DeckCentral.comap_deck_ratioCoord, DeckCentral.comap_deck_ratioCoord]

theorem actsBy_one : ActsBy 1 1 := by
  intro j
  have h : comapAlgEquiv (1 : CoverAut) (ratioCoord j / ratioCoord 0) =
      ratioCoord j / ratioCoord 0 := MeromorphicFunction.ext fun _ => rfl
  rw [h, Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]

/-- Composition is contravariant in the matrices. -/
theorem ActsBy.mul {u v : CoverAut} {A B : Mat ℂ} (hu : ActsBy u A) (hv : ActsBy v B) :
    ActsBy (u * v) (B * A) := by
  intro j
  have hr0 : ratioCoord 0 ≠ 0 := ratio_ne_zero 0
  have hB0 := hv.ne_zero
  have hy : (fun k ↦ comapAlgEquiv v (((ratioCoord 0)⁻¹ • ratioCoord) k)) =
      ((ratioCoord ᵥ* B.map (algebraMap ℂ CoverField)) 0)⁻¹ •
        (ratioCoord ᵥ* B.map (algebraMap ℂ CoverField)) := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, hv k, Pi.smul_apply, smul_eq_mul,
      inv_mul_eq_div]
  rw [DeckCentral.comap_mul, hu j,
    ← DeckCentral.ratio_smul_vecMul (inv_ne_zero hr0) ratioCoord
      (A.map (algebraMap ℂ CoverField)) j 0,
    map_div₀, DeckCentral.algEquiv_vecMul, DeckCentral.algEquiv_vecMul, hy,
    DeckCentral.ratio_smul_vecMul (inv_ne_zero hB0), Matrix.vecMul_vecMul, Matrix.map_mul]

/-- Two invertible matrices through which the same automorphism acts are proportional. -/
theorem ActsBy.proportional {u : CoverAut} {A B : GL (Fin 9) ℂ} (hA : ActsBy u A)
    (hB : ActsBy u B) : ∃ c : ℂ, (A : Mat ℂ) = c • (B : Mat ℂ) := by
  have h := projectiveMatrix_mk_eq_of_ratios_eq ratioCoord ratio_independent A B 0
    hA.ne_zero hB.ne_zero (funext fun j => by
      change (ratioCoord ᵥ* (A : Mat ℂ).map (algebraMap ℂ CoverField)) j /
          (ratioCoord ᵥ* (A : Mat ℂ).map (algebraMap ℂ CoverField)) 0 =
        (ratioCoord ᵥ* (B : Mat ℂ).map (algebraMap ℂ CoverField)) j /
          (ratioCoord ᵥ* (B : Mat ℂ).map (algebraMap ℂ CoverField)) 0
      rw [← hA j, ← hB j])
  obtain ⟨t, ht⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h.symm
  have H := congrArg (fun a : GL (Fin 9) ℂ => (a : Mat ℂ)) ht
  change (B : Mat ℂ) * (GeneralLinearGroup.scalar (Fin 9) t : Mat ℂ) = _ at H
  rw [GeneralLinearGroup.coe_scalar] at H
  refine ⟨t, ?_⟩
  rw [← H]
  ext x y
  simp [Matrix.mul_diagonal, mul_comm]

/-- An automorphism is determined by its action on the coordinate ratios. -/
theorem ActsBy.eq {u v : CoverAut} {A : Mat ℂ} (hu : ActsBy u A) (hv : ActsBy v A) : u = v := by
  apply MeromorphicComparison.comapEquiv.injective
  apply AlgEquiv.coe_toAlgHom_injective
  apply DeckCentral.algHom_eq_of_adjoin_eq_top (projectiveField_eq_top 0)
  rintro _ ⟨j, rfl⟩
  change comapAlgEquiv u (ratioCoord j / ratioCoord 0) = comapAlgEquiv v (ratioCoord j / ratioCoord 0)
  rw [hu j, hv j]

/-! ### The multiplication table -/

/-- The `i`-th of the 96 explicit automorphisms of `X_{Δ₆₃}(63)`. -/
abbrev aut (i : Fin 96) : CoverAut := distinctCurveAutomorphisms i

theorem aut_bijective : Function.Bijective aut := by
  have hfin : Finite CoverAut := Nat.finite_of_card_ne_zero (by rw [card_coverAut_eq_96]; decide)
  exact distinctCurveAutomorphisms.injective.bijective_of_nat_card_le
    (by rw [card_coverAut_eq_96, Nat.card_eq_fintype_card, Fintype.card_fin])

theorem word_zero : word 0 = [] := by
  rw [word]
  simp

theorem word_one : word 1 = [0] := by
  rw [word, dite_eq_right_of_eq_false (eq_false (by decide)), show parent 1 = 0 by decide, show letter 1 = 0 by decide, word_zero]
  rfl

theorem word_two : word 2 = [1] := by
  rw [word, dite_eq_right_of_eq_false (eq_false (by decide)), show parent 2 = 0 by decide, show letter 2 = 1 by decide, word_zero]
  rfl

theorem aut_zero : aut 0 = 1 := by
  have h : ((wordUnit 0 : GL (Fin 9) ℂ) : Mat ℂ) = 1 := by
    rw [wordUnit, word_zero]
    rfl
  have h0 := actsBy_word 0
  rw [h] at h0
  exact h0.eq actsBy_one

/-- The indices of the two one-letter words. -/
def genIndex : Fin 2 → Fin 96 := ![1, 2]

theorem wordUnit_genIndex (a : Fin 2) : wordUnit (genIndex a) = complexGenerator a := by
  fin_cases a
  · change wordUnit 1 = _
    rw [wordUnit, word_one]
    simp
  · change wordUnit 2 = _
    rw [wordUnit, word_two]
    simp

/-- The automorphisms given by the two generator matrices. -/
abbrev gen (a : Fin 2) : CoverAut := aut (genIndex a)

theorem actsBy_gen (a : Fin 2) : ActsBy (gen a) (complexGenerator a : Mat ℂ) := by
  rw [← wordUnit_genIndex]
  exact actsBy_word _

theorem coe_complexGenerator (a : Fin 2) :
    (complexGenerator a : Mat ℂ) = (pair CanonicalField.z a).map CanonicalField.toComplex := by
  rw [map_pair]
  rfl

/-- The multiplication table: a generator composed with the `i`-th word is the word
`mulTable a i`. -/
theorem gen_mul_aut (a : Fin 2) (i : Fin 96) : gen a * aut i = aut (mulTable a i) := by
  obtain ⟨k, hk⟩ := aut_bijective.2 (gen a * aut i)
  have h1 : ActsBy (gen a * aut i) ((wordUnit i * complexGenerator a : GL (Fin 9) ℂ) : Mat ℂ) := by
    rw [Units.val_mul]
    exact (actsBy_gen a).mul (actsBy_word i)
  have hk' : ActsBy (gen a * aut i) (wordUnit k : Mat ℂ) := by rw [← hk]; exact actsBy_word k
  obtain ⟨c, hc⟩ := ActsBy.proportional hk' h1
  refine hk.symm.trans (congrArg aut ?_)
  obtain ⟨s, hs, hs'⟩ := reduce_word k
  obtain ⟨s₂, hs₂, hs₂'⟩ := reduce_word i
  refine separation (M₁ := wordMatrix (pair CanonicalField.z) k)
    (M₂ := wordMatrix (pair CanonicalField.z) i * pair CanonicalField.z a) (c := c) ?_ hs
    (mul_ne_zero hs₂ (mulFactor_ne_zero a i)) hs' ?_
  · rw [Matrix.map_mul, ← coe_wordUnit', ← coe_wordUnit', ← coe_complexGenerator, hc,
      Units.val_mul]
  · funext j
    have hm := CanonicalField.reduce.map_vecMul (pair CanonicalField.z a)
      (start ᵥ* wordMatrix (pair CanonicalField.z) i) j
    rw [Function.comp_apply, ← Matrix.vecMul_vecMul, hm, hs₂', reduces', Matrix.smul_vecMul,
      Pi.smul_apply, mul_action, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The deck involution is the word `32`. -/
theorem deck_eq_aut : deck = aut 32 := by
  obtain ⟨k, hk⟩ := aut_bijective.2 deck
  let D : GL (Fin 9) ℂ := ⟨diamondMatrix, diamondMatrix, by rw [← sq, diamondMatrix_sq],
    by rw [← sq, diamondMatrix_sq]⟩
  obtain ⟨c, hc⟩ := ActsBy.proportional (u := deck) (A := wordUnit k) (B := D)
    (by rw [← hk]; exact actsBy_word k) actsBy_deck
  refine hk.symm.trans (congrArg aut ?_)
  obtain ⟨s, hs, hs'⟩ := reduce_word k
  refine separation (M₁ := wordMatrix (pair CanonicalField.z) k)
    (M₂ := diamondIntegral.map (Int.castRingHom RR)) (c := c) ?_ hs
    (by decide : (67 : F) ≠ 0) hs' ?_
  · rw [← coe_wordUnit', hc]
    congr 1
    ext x y
    simp [D, diamondMatrix]
  · rw [map_start_vecMul, start_mod]
    funext j
    have h : (diamondIntegral.map (Int.castRingHom RR)).map CanonicalField.reduce = diamondMod := by
      ext x y
      simp [diamondMod]
    rw [h, diamond_action, Pi.smul_apply, smul_eq_mul]

/-! ### The homomorphism to `S₄ × C₂` -/

/-- The label in `S₄ × C₂` of an automorphism of `X_{Δ₆₃}(63)`. -/
def labelOf (u : CoverAut) : Target := label ((Equiv.ofBijective aut aut_bijective).symm u)

theorem labelOf_aut (i : Fin 96) : labelOf (aut i) = label i := by
  rw [labelOf]
  exact congrArg label ((Equiv.ofBijective aut aut_bijective).symm_apply_apply i)

theorem labelOf_gen_mul (a : Fin 2) (u : CoverAut) : labelOf (gen a * u) = genLabel a * labelOf u := by
  obtain ⟨i, rfl⟩ := aut_bijective.2 u
  rw [gen_mul_aut, labelOf_aut, labelOf_aut, label_mul]

theorem aut_tree (i : Fin 96) (h : i ≠ 0) : aut i = gen (letter i) * aut (parent i) := by
  rw [gen_mul_aut, mulTable_tree i h]

theorem labelOf_mul (u v : CoverAut) : labelOf (u * v) = labelOf u * labelOf v := by
  obtain ⟨i, rfl⟩ := aut_bijective.2 u
  induction i using (measure (fun i : Fin 96 => i.val)).wf.induction with
  | h i ih =>
    by_cases h : i = 0
    · subst h
      rw [aut_zero, one_mul, ← aut_zero, labelOf_aut, label_zero, one_mul]
    · rw [aut_tree i h, mul_assoc, labelOf_gen_mul, ih (parent i) (parent_lt i h),
        labelOf_gen_mul, mul_assoc]

/-- The labelling of the 96 automorphisms of `X_{Δ₆₃}(63)` is a homomorphism to `S₄ × C₂`. -/
def labelHom : CoverAut →* Target where
  toFun := labelOf
  map_one' := by rw [← aut_zero, labelOf_aut, label_zero]
  map_mul' := labelOf_mul

theorem labelHom_aut (i : Fin 96) : labelHom (aut i) = label i := labelOf_aut i

theorem labelHom_gen (a : Fin 2) : labelHom (gen a) = genLabel a := by
  fin_cases a <;> exact labelOf_aut _

theorem labelHom_eq_one_iff (u : CoverAut) : labelHom u = 1 ↔ u = 1 ∨ u = deck := by
  obtain ⟨i, rfl⟩ := aut_bijective.2 u
  rw [labelHom_aut, label_eq_one_iff, ← aut_zero, deck_eq_aut, aut_bijective.1.eq_iff,
    aut_bijective.1.eq_iff]

theorem labelHom_surjective : Function.Surjective labelHom := by
  have hcard : Fintype.card (Fin 48) = Fintype.card Target := by
    simp [Fintype.card_perm]
    rfl
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨label_section_injective, hcard⟩
  intro s
  obtain ⟨k, hk⟩ := hbij.2 s
  exact ⟨aut (labelSection k), (labelHom_aut _).trans hk⟩

/-- The labelling on the deck centralizer, which is the whole group. -/
def descLabel : descending →* Target := labelHom.comp descending.subtype

theorem descLabel_ker : descLabel.ker = descentHom.ker := by
  ext u
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  change labelHom u.val = 1 ↔ _
  rw [labelHom_eq_one_iff]
  constructor
  · rintro (h | h)
    · have hu : u = 1 := Subtype.ext h
      rw [hu, map_one]
    · exact descentHom_eq_of_lifts u 1 (fun x => by rw [h]; exact deck_over x)
  · intro h
    by_cases h1 : u.val = 1
    · exact Or.inl h1
    · refine Or.inr (eq_deck_of_over_id (fun x => ?_) h1)
      rw [descentHom_apply, h]
      rfl

theorem descLabel_surjective : Function.Surjective descLabel := by
  intro s
  obtain ⟨u, hu⟩ := labelHom_surjective s
  exact ⟨⟨u, Subgroup.mem_centralizer_singleton_iff.mpr (deck_central u)⟩, hu⟩

end BaseStructure

open BaseStructure

/-- The explicit isomorphism `Aut(X₀(63)) ≃* S₄ × C₂`: the image of an automorphism of `X₀(63)`
is the label of either of its two lifts to `X_{Δ₆₃}(63)`. -/
def baseAutEquiv : BaseAut ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2)) :=
  quotientDeckEquivBaseAut.symm.trans ((QuotientGroup.quotientMulEquivOfEq descLabel_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective descLabel descLabel_surjective))

/-- The isomorphism sends the descent of an automorphism `u` of `X_{Δ₆₃}(63)` to its label. -/
theorem baseAutEquiv_descentHom (u : descending) : baseAutEquiv (descentHom u) = labelHom u.val := by
  have h : descentHom u = quotientDeckEquivBaseAut (u : descending ⧸ descentHom.ker) := rfl
  rw [h, baseAutEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

/-- The descent to `X₀(63)` of an automorphism of `X_{Δ₆₃}(63)`; every automorphism of
`X_{Δ₆₃}(63)` descends because the deck involution is central. -/
def descend (u : CoverAut) : BaseAut :=
  descentHom ⟨u, Subgroup.mem_centralizer_singleton_iff.mpr (deck_central u)⟩

theorem baseAutEquiv_descend (u : CoverAut) : baseAutEquiv (descend u) = labelHom u :=
  baseAutEquiv_descentHom _

/-- Under `baseAutEquiv`, the descents of the automorphisms given by the two canonical generator
matrices go to `((1 2 3), c)` and `((0 1), 1)`, where `c` generates `C₂`. In particular they
generate `Aut(X₀(63))`. -/
theorem baseAutEquiv_descend_gen :
    baseAutEquiv (descend (gen 0)) = (Equiv.swap 1 3 * Equiv.swap 1 2, Multiplicative.ofAdd 1) ∧
    baseAutEquiv (descend (gen 1)) = (Equiv.swap 0 1, 1) := by
  rw [baseAutEquiv_descend, baseAutEquiv_descend, labelHom_gen, labelHom_gen, genLabel_zero,
    genLabel_one]
  exact ⟨rfl, rfl⟩

/-- The central involution of `Aut(X₀(63)) ≅ S₄ × C₂` is the descent of the word `6`
(equivalently of the word `28`, which differs from it by the deck involution). -/
theorem baseAutEquiv_descend_center :
    baseAutEquiv (descend (aut 6)) = (1, Multiplicative.ofAdd 1) := by
  rw [baseAutEquiv_descend, labelHom_aut, label_six]

/-- **Proposition 9.1.** `Aut(X₀(63)) ≅ S₄ × C₂`. -/
theorem baseAut_mulEquiv : Nonempty (BaseAut ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) :=
  ⟨baseAutEquiv⟩

end

end Paper60.Level63
