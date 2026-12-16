import CheckCyclotomicDiamondTwist
import CheckFiniteFourierDefinition
import CheckNonCMTwistBlocks

set_option autoImplicit false

/-! Corollary 3.4 on the arithmetic Fourier field, after identifying the non-CM
summands and detecting automorphisms on their Tate space. -/

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Algebra ℤ_[p] k]

local notation "Fa" => xHFunctionFieldBar N Δ
local notation "J" => JH N Δ
local notation "W" => k ⊗[ℤ_[p]] TateModule p J
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "D" => arithmeticDiamond N Δ

private abbrev fieldAutomorphismTate : (Fa ≃ₐ[ℚbar] Fa) →* Module.End k W :=
  (Module.End.baseChangeHom ℤ_[p] k (TateModule p J)).toMonoidHom.comp
    (TateModule.rep p J (Fa ≃ₐ[ℚbar] Fa))

omit [NeZero N] in
private theorem act_eq_fieldAutomorphismTate (a : Fa ≃ₐ[ℚbar] Fa) :
    act a = fieldAutomorphismTate N Δ p k a⁻¹ := rfl

omit [NeZero N] in
theorem act_mul_rev (a b : Fa ≃ₐ[ℚbar] Fa) : act (a * b) = act b * act a := by
  simp only [act_eq_fieldAutomorphismTate, mul_inv_rev, map_mul]

omit [NeZero N] in
private theorem act_one : act (1 : Fa ≃ₐ[ℚbar] Fa) = 1 := by
  simp only [act_eq_fieldAutomorphismTate, inv_one, map_one]

theorem act_diamond (d : (ZMod N)ˣ) :
    act (D d) = (JH.tateEnd N Δ p (diamondHBar N Δ d⁻¹)).baseChange k := by
  unfold intermediateJacobianAutTate
  rw [← map_inv]
  rfl

theorem act_inverse_diamond_apply (d : (ZMod N)ˣ) (x : W) :
    act (D d) (act ((D d)⁻¹) x) = x := by
  change (act (D d) * act ((D d)⁻¹)) x = x
  rw [← act_mul_rev, inv_mul_cancel, act_one]
  rfl

omit [NeZero N] in
private theorem act_eq_on_detecting_subspace (M : Submodule k W)
    (hdetect : ∀ (c : Fa ≃ₐ[ℚbar] Fa), (∀ x ∈ M, act c x = x) → c = 1)
    (a b : Fa ≃ₐ[ℚbar] Fa) (h : ∀ x ∈ M, act a x = act b x) : a = b := by
  have hfix : b * a⁻¹ = 1 := by
    apply hdetect
    intro x hx
    rw [act_mul_rev]
    change act a⁻¹ (act b x) = x
    rw [← h x hx]
    change (act a⁻¹ * act a) x = x
    rw [← act_mul_rev, mul_inv_cancel, act_one]
    rfl
  exact eq_of_mul_inv_eq_one hfix |>.symm

/-- A single diamond identity on a detecting subspace suffices to
identify one prescribed Galois conjugate of the curve automorphism. -/
theorem fourierAut_diamond_of_tate
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (M : Submodule k W) (a : Fa ≃ₐ[ℚbar] Fa)
    (hdetect : ∀ (b : Fa ≃ₐ[ℚbar] Fa), (∀ x ∈ M, act b x = x) → b = 1)
    (hDstable : ∀ (d : (ZMod N)ˣ) x, x ∈ M → act (D d) x ∈ M)
    (d : (ZMod N)ˣ) (s : Gal) (hs : levelCyclotomicCharacter N κ s = d ^ 2)
    (hdiamond : ∀ x ∈ M, act (D d) (act a x) = act (arithmeticAutGaloisConj N Δ s a) (act (D d) x)) :
    cyclotomicDiamondConj N Δ κ s a = D d * a * (D d)⁻¹ := by
  have hq : (D d)⁻¹ * a * D d = arithmeticAutGaloisConj N Δ s a := by
    apply act_eq_on_detecting_subspace N Δ p k M hdetect
    intro x hx
    let y := act ((D d)⁻¹) x
    have hy : y ∈ M := by
      change act ((D d)⁻¹) x ∈ M
      rw [← map_inv]
      exact hDstable d⁻¹ x hx
    have he := hdiamond y hy
    rw [show act (D d) y = x from act_inverse_diamond_apply N Δ p k d x] at he
    simpa only [act_mul_rev, mul_apply_eq_comp] using he
  rw [cyclotomicDiamondConj, hs, map_pow, ← hq]
  simp only [pow_two]
  group

/-- Detecting the non-CM restriction promotes the two restricted Tate identities to
effective cyclotomic descent and the positive diamond conjugation for the twisted action. -/
theorem fourierAut_cyclotomic_descends_and_diamond_of_tate
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (M : Submodule k W) (a : Fa ≃ₐ[ℚbar] Fa)
    (hdetect : ∀ (b : Fa ≃ₐ[ℚbar] Fa), (∀ x ∈ M, act b x = x) → b = 1)
    (hDstable : ∀ (d : (ZMod N)ˣ) x, x ∈ M → act (D d) x ∈ M)
    (hfix : ∀ (s : Gal), levelCyclotomicCharacter N κ s = 1 →
      ∀ x ∈ M, act (arithmeticAutGaloisConj N Δ s a) x = act a x)
    (hdiamond : ∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
      ∀ x ∈ M, act (D d) (act a x) = act (arithmeticAutGaloisConj N Δ s a) (act (D d) x)) :
    FourierAutDescendsToCyclotomic N κ Δ a ∧
      (∀ s : Gal, levelCyclotomicCharacter N κ s = 1 → arithmeticAutGaloisConj N Δ s a = a) ∧
      (∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
        cyclotomicDiamondConj N Δ κ s a = D d * a * (D d)⁻¹) := by
  have hGal (s : Gal) (hs : levelCyclotomicCharacter N κ s = 1) :
      arithmeticAutGaloisConj N Δ s a = a :=
    act_eq_on_detecting_subspace N Δ p k M hdetect _ _ (hfix s hs)
  refine ⟨fourierAut_descendsToCyclotomic_of_invariant N κ Δ a hGal, hGal, ?_⟩
  exact fun d s hs => fourierAut_diamond_of_tate N Δ p k κ M a hdetect hDstable
    d s hs (hdiamond d s hs)

variable [IsAlgClosed k]
variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]

/-- Newform data on the actual Jacobian Tate module needed by the proof of
Corollary 3.4. The index includes oldform multiplicities. -/
structure PrimitiveJacobianRealization (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (I : Type*) (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (C : Type*) where
  representations : ∀ i, Representation k Gal (V i)
  dimension_two : ∀ i, Module.finrank k (V i) = 2
  irreducible_restriction : ∀ (L : FiniteGaloisIntermediateField ℚ ℚbar) i,
    Representation.IsIrreducible ((representations i).comp L.toIntermediateField.fixingSubgroup.subtype)
  commonDeterminantFactor : Gal → kˣ
  diamondEigenvalue : I → (ZMod N)ˣ → k
  determinant : ∀ i g, LinearMap.det (representations i g) =
    (commonDeterminantFactor g : k) * diamondEigenvalue i (levelCyclotomicCharacter N κ g)
  embedding : (∀ i, V i) →ₗ[k] W
  embedding_injective : Function.Injective embedding
  map_galois : ∀ g x, (JH.tateGaloisRep N Δ p g).baseChange k (embedding x) =
    embedding (finiteSumRepresentation representations g x)
  map_diamond : ∀ d x, (JH.tateEnd N Δ p (diamondHBar N Δ d⁻¹)).baseChange k (embedding x) =
    embedding (diagonalOperator (fun i => diamondEigenvalue i d) x)
  cmProjection : W →ₗ[k] (C → k)
  ker_cmProjection : LinearMap.ker cmProjection = LinearMap.range embedding
  cm_characters : ∀ L : FiniteGaloisIntermediateField ℚ ℚbar,
    ∃ (L' : FiniteGaloisIntermediateField ℚ ℚbar) (_ :
      L'.toIntermediateField.fixingSubgroup ≤ L.toIntermediateField.fixingSubgroup)
      (χ : C → L'.toIntermediateField.fixingSubgroup →* kˣ),
      ∀ (g : L'.toIntermediateField.fixingSubgroup) (x : W) (j : C),
        cmProjection ((JH.tateGaloisRep N Δ p g).baseChange k x) j = (χ j g : k) * cmProjection x j

/-- The extra conductor assertion is needed for arbitrary lifts of
cyclotomic labels. Actual squares of Galois elements use only the parent. -/
structure NonCMJacobianRealization (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (I : Type*) (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (C : Type*)
    extends PrimitiveJacobianRealization N Δ p k κ I V C where
  twist_factors : ∀ i j (χ : Gal →* kˣ),
    Nonempty ((scalarTwist (representations i) χ).Equiv (representations j)) →
      (levelCyclotomicCharacter N κ).ker ≤ χ.ker

/-- Parts (a) and (b) of Proposition 3.2 before using faithfulness.
The diamond operator here acts on Tate, hence the inverse label in the
coefficient convention. -/
theorem tate_invariance_and_diamond_on_nonCM
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) {C : Type*}
    (R : NonCMJacobianRealization N Δ p k κ I V C)
    (a : Fa ≃ₐ[ℚbar] Fa) :
    (∀ s : Gal, levelCyclotomicCharacter N κ s = 1 → ∀ y,
      act (arithmeticAutGaloisConj N Δ s a) (R.embedding y) = act a (R.embedding y)) ∧
    (∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 → ∀ y,
      act (D d) (act a (R.embedding y)) =
        act (arithmeticAutGaloisConj N Δ s a) (act (D d) (R.embedding y))) := by
  obtain ⟨L, hL, ha⟩ := exists_finiteGalois_fourierAut_definition N Δ κ a
  obtain ⟨L', hLL', χ, hP⟩ := R.cm_characters L
  let H := L'.toIntermediateField.fixingSubgroup
  have : H.Normal := inferInstanceAs L'.toIntermediateField.fixingSubgroup.Normal
  have : ∀ i, Representation.IsIrreducible ((R.representations i).comp H.subtype) :=
    R.irreducible_restriction L'
  have ha' (g : H) : arithmeticAutGaloisConj N Δ g a = a := ha g (hLL' g.property)
  have hstable := intermediateJacobianAutTate_preserves_range_of_character_quotient
    N Δ p k R.representations H R.dimension_two R.embedding (fun g => R.map_galois g)
    R.cmProjection R.ker_cmProjection χ hP a ha'
  obtain ⟨hinv, hdiam⟩ := intermediateJacobianAutTate_galois_diamond_on_realization
    N Δ p k R.representations H (levelCyclotomicCharacter N κ) (levelCyclotomicCharacter_surjective N κ)
    (hLL'.trans hL) R.dimension_two R.commonDeterminantFactor R.diamondEigenvalue
    R.determinant (fun i j ψ _ => R.twist_factors i j ψ) R.embedding R.embedding_injective
    R.map_galois R.map_diamond a ha' hstable
  exact ⟨hinv, fun d s hs y => by simpa only [act_diamond] using hdiam d s hs y⟩

/-- Corollary 3.4 from a realization of the non-CM summands in the intermediate
Jacobian Tate module. The CM quotient may split into characters after enlarging
the finite Galois field of definition of the automorphism. -/
theorem fourierAut_cyclotomic_descends_and_diamond_of_newformRealization
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) {C : Type*}
    (R : NonCMJacobianRealization N Δ p k κ I V C)
    (hdetect : ∀ (b : Fa ≃ₐ[ℚbar] Fa),
      (∀ x ∈ LinearMap.range R.embedding, act b x = x) → b = 1)
    (a : Fa ≃ₐ[ℚbar] Fa) :
    FourierAutDescendsToCyclotomic N κ Δ a ∧
      (∀ s : Gal, levelCyclotomicCharacter N κ s = 1 → arithmeticAutGaloisConj N Δ s a = a) ∧
      (∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
        cyclotomicDiamondConj N Δ κ s a = D d * a * (D d)⁻¹) := by
  obtain ⟨hinv, hdiam⟩ := tate_invariance_and_diamond_on_nonCM N Δ p k κ R a
  refine fourierAut_cyclotomic_descends_and_diamond_of_tate N Δ p k κ
    (LinearMap.range R.embedding) a hdetect ?_ ?_ ?_
  · rintro d _ ⟨y, rfl⟩
    rw [act_diamond, R.map_diamond]
    exact ⟨_, rfl⟩
  · rintro g hg _ ⟨y, rfl⟩
    exact hinv g hg y
  · rintro d g hg _ ⟨y, rfl⟩
    exact hdiam d g hg y

#print axioms tate_invariance_and_diamond_on_nonCM
#print axioms fourierAut_diamond_of_tate
#print axioms fourierAut_cyclotomic_descends_and_diamond_of_tate
#print axioms fourierAut_cyclotomic_descends_and_diamond_of_newformRealization

end
end Paper60.OggPort
