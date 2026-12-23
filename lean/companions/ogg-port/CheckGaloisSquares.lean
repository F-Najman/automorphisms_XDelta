import CheckSectionThreeCMRank

/-! # The square relation independently of twist conductors

For the application of Eichler–Shimura we only use the square of a
particular Frobenius element. Work over the finite quotient on which the
automorphism is defined and the complementary quotient splits into
characters. Every twist coming from Schur's lemma already factors through
this quotient. A conductor bound is still needed for the stronger assertion
about *all* lifts of the square of a cyclotomic label. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open TauCeti.RiemannSurface
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k]
variable {I C : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "D" => arithmeticDiamond N Δ
local notation "W" => k ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "g" => Paper60.Analytic.genus (gammaDelta N Δ)

omit [CharZero k] in
/-- Proposition 3.2(b) for an actual square on the strongly irreducible
part. This form has no size assumption on the complementary quotient. -/
theorem tate_diamond_square_on_range
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization N Δ p k κ I V C)
    (a : Fa ≃ₐ[ℚbar] Fa) (s : Gal) :
    let d := levelCyclotomicCharacter N κ s
    let A := intermediateJacobianAutTate N Δ p k
    ∀ x ∈ LinearMap.range R.embedding,
      A (D d) (A a x) = A (arithmeticAutGaloisConj N Δ (s * s) a) (A (D d) x) := by
  obtain ⟨L, hL, ha⟩ := exists_finiteGalois_fourierAut_definition N Δ κ a
  obtain ⟨L', hLL', χ, hP⟩ := R.cm_characters L
  let H := L'.toIntermediateField.fixingSubgroup
  have : H.Normal := inferInstanceAs L'.toIntermediateField.fixingSubgroup.Normal
  have : ∀ i, Representation.IsIrreducible ((R.representations i).comp H.subtype) :=
    R.irreducible_restriction L'
  have ha' (t : H) : arithmeticAutGaloisConj N Δ t a = a := ha t (hLL' t.property)
  have hstable := intermediateJacobianAutTate_preserves_range_of_character_quotient
    N Δ p k R.representations H R.dimension_two R.embedding (fun t => R.map_galois t)
    R.cmProjection R.ker_cmProjection χ hP a ha'
  let q := QuotientGroup.mk' H
  let r := QuotientGroup.lift H (levelCyclotomicCharacter N κ) (hLL'.trans hL)
  have hker : q.ker = H := QuotientGroup.ker_mk' H
  have hd := (intermediateJacobianAutTate_galois_diamond_via_quotient N Δ p k
    R.representations H r q (QuotientGroup.mk'_surjective H) hker.ge R.dimension_two
    R.commonDeterminantFactor R.diamondEigenvalue R.determinant
    (fun _ _ _ hχ _ => hker.le.trans hχ) R.embedding R.embedding_injective
    R.map_galois R.map_diamond a ha' hstable).2 (q s) (s * s) (by rw [map_mul, pow_two])
  dsimp only
  rintro _ ⟨y, rfl⟩
  rw [act_diamond]
  exact hd y

omit [CharZero k] in
/-- The determinant comparison for an actual square on the Fourier field. -/
theorem fourierAut_diamond_square_of_detection
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization N Δ p k κ I V C)
    (hdetect : ∀ b : Fa ≃ₐ[ℚbar] Fa,
      (∀ x ∈ LinearMap.range R.embedding, intermediateJacobianAutTate N Δ p k b x = x) → b = 1)
    (a : Fa ≃ₐ[ℚbar] Fa) (s : Gal) :
    let d := levelCyclotomicCharacter N κ s
    cyclotomicDiamondConj N Δ κ (s * s) a = D d * a * (D d)⁻¹ := by
  refine fourierAut_diamond_of_tate N Δ p k κ (LinearMap.range R.embedding) a hdetect ?_
    (levelCyclotomicCharacter N κ s) (s * s) (by rw [map_mul, pow_two]) ?_
  · rintro d _ ⟨y, rfl⟩
    rw [act_diamond, R.map_diamond]
    exact ⟨_, rfl⟩
  · exact tate_diamond_square_on_range N Δ p k κ R a s

/-- Count character coordinates directly, including multiplicities.
No identification with an isogeny factor of the Jacobian is necessary. -/
theorem fourierAut_diamond_square [Fintype C]
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization N Δ p k κ I V C)
    (hsmall : Fintype.card C < g - 1) (a : Fa ≃ₐ[ℚbar] Fa) (s : Gal) :
    let d := levelCyclotomicCharacter N κ s
    cyclotomicDiamondConj N Δ κ (s * s) a = D d * a * (D d)⁻¹ := by
  let : FiniteDimensional k W := finite_arithmeticJacobianTate N Δ p k IsAlgClosed.lift
  have hdim := LinearMap.finrank_range_add_finrank_ker R.cmProjection
  rw [R.ker_cmProjection, finrank_arithmeticJacobianTate_eq_twice_analyticGenus N Δ p k] at hdim
  have hc : Module.finrank k (C → k) = Fintype.card C := by simp
  have hb : Module.finrank k (LinearMap.range R.cmProjection) ≤ Fintype.card C :=
    hc ▸ (Submodule.finrank_le (LinearMap.range R.cmProjection))
  apply fourierAut_diamond_square_of_detection N Δ p k κ R _ a s
  intro b hb'
  apply arithmeticAut_eq_one_of_fixed_tate_rank N Δ p k IsAlgClosed.lift _
    (LinearMap.range R.embedding) _ b hb'
  all_goals rw [genus_complexFourierField_eq_analyticGenus N Δ]; omega

variable (ℓ r : ℕ) [Fact ℓ.Prime] [Fact r.Prime]

local instance : CompactSpace (Analytic.Curve (gammaDelta N Δ)) :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Proposition 3.5 at any actual good Frobenius, in the positive
diamond normalization. The auxiliary primes p and r are independent. -/
theorem markedAnalyticHeckePicard_at_frobenius [Fintype C]
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ r)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (x₀ : Analytic.Curve (gammaDelta N Δ))
    (R : PrimitiveJacobianRealization N Δ p k κ I V C)
    (hsmall : Fintype.card C < g - 1)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (s : Gal) (hF : A.IsFrobeniusAt s ℓ)
    (a : Fa ≃ₐ[ℚbar] Fa) (u : Analytic.Aut (gammaDelta N Δ))
    (hu : AnalyticAutDescends N Δ ι u a) :
    ∃ v : Analytic.Aut (gammaDelta N Δ), AnalyticAutDescends N Δ ι v
      (cyclotomicDiamondConj N Δ κ s a) ∧
      let T := markedAnalyticHeckePicard N Δ ℓ hg (goodPrimeDiamondRepresentative N ℓ hg)
      T.comp (analyticBiholomorphPicZero u) = (analyticBiholomorphPicZero v).comp T := by
  have hd := fourierAut_diamond_square N Δ p k κ R hsmall a s
  dsimp only at hd
  rw [levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA s hF] at hd
  obtain ⟨v, hv⟩ := exists_analyticAutDescends N Δ ι (cyclotomicDiamondConj N Δ κ s a)
  exact ⟨v, hv, markedAnalyticHeckePicard_twisted_of_cyclotomicConj N Δ r ℓ hg hs hne
    (goodPrimeDiamondRepresentative N ℓ hg) (goodPrimeDiamondRepresentative_label N ℓ hg)
    κ ι x₀ A hA s hF a u v hu hv hd⟩

#print axioms tate_diamond_square_on_range
#print axioms fourierAut_diamond_square_of_detection
#print axioms fourierAut_diamond_square
#print axioms markedAnalyticHeckePicard_at_frobenius

end
end Paper60.OggPort
