import CMVanishing

/-! It suffices to realize integer multiples of the good prime Hecke actions,
outside any finite exceptional set. No diamond morphisms are required. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false
namespace Paper60.CMComparison

open Paper60.OggPort Paper60.SectionSeven AlgebraicCurve ModularCurve
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)
local notation "compPt" => NeronModelInfra.schemeHomOverComp

open Paper60.OggHecke Paper60.CMBridgeWork.DimensionBridge
open CongruenceSubgroup ModularFormClass HeckeRing.GL2

variable {X : Scheme.{0}} {f : X ⟶ base} {L : RelativeGroupLaw Qbar f}
    {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {E : JacobianPoints Δ L} {u v : AddMonoid.End (JH N Δ)}

namespace JacobianPoints

def UpToMultiple (E : JacobianPoints Δ L) (u : AddMonoid.End (JH N Δ)) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ E.Algebraic (n • u)

omit [NeZero N] in
theorem Algebraic.nsmul (h : E.Algebraic u) (n : ℕ) : E.Algebraic (n • u) := by
  simpa only [natCast_zsmul] using h.zsmul (n : ℤ)

omit [NeZero N] in
theorem UpToMultiple.add (hu : E.UpToMultiple u) (hv : E.UpToMultiple v) :
    E.UpToMultiple (u + v) := by
  obtain ⟨c, hc, h⟩ := hu
  obtain ⟨d, hd, k⟩ := hv
  refine ⟨c*d, mul_ne_zero hc hd, ?_⟩
  rw [nsmul_add]
  simpa only [← mul_nsmul, Nat.mul_comm d c] using (h.nsmul d).add (k.nsmul c)

omit [NeZero N] in
theorem UpToMultiple.mul (hu : E.UpToMultiple u) (hv : E.UpToMultiple v) :
    E.UpToMultiple (u * v) := by
  obtain ⟨c, hc, h⟩ := hu
  obtain ⟨d, hd, k⟩ := hv
  refine ⟨c*d, mul_ne_zero hc hd, ?_⟩
  have he : c • u * (d • v) = (c*d) • (u * v) := by
    ext x
    change c • u (d • v x) = (c*d) • u (v x)
    rw [map_nsmul, mul_smul]
  rw [← he]
  exact h.mul k

end JacobianPoints

omit [NeZero N] in
theorem Evaluates.nsmul {Q : PolynomialAt N} (hu : Evaluates Δ Q u) (n : ℕ) :
    Evaluates Δ (n • Q) (n • u) := by
  induction n with
  | zero =>
    simpa only [zero_nsmul, map_zero, zero_zsmul] using Evaluates.constant (Δ := Δ) 0
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add hu

abbrev GoodIndex (N : ℕ) (S : Set ℕ) := {q : ℕ // q.Prime ∧ ¬ q ∣ N ∧ q ∉ S}

def asGood {S : Set ℕ} (j : GoodIndex N S) : GoodHeckeGen N ∅ :=
  .inl ⟨j.val, j.property.1, j.property.2.1, Set.notMem_empty _⟩

omit [NeZero N] in
theorem weak_evaluation {S : Set ℕ} (h : ∀ j : GoodIndex N S, E.UpToMultiple (generator Δ (asGood j)))
    (Q : MvPolynomial (GoodIndex N S) ℤ) :
    ∃ u, Evaluates Δ (MvPolynomial.rename asGood Q) u ∧ E.UpToMultiple u := by
  induction Q using MvPolynomial.induction_on with
  | C m =>
    rw [MvPolynomial.rename_C]
    exact ⟨_, .constant m, 1, one_ne_zero, by rw [one_nsmul]; exact E.alg_id.zsmul _⟩
  | add A B hA hB =>
    obtain ⟨u, hu, au⟩ := hA
    obtain ⟨v, hv, av⟩ := hB
    rw [map_add]
    exact ⟨_, hu.add hv, au.add av⟩
  | mul_X A j hA =>
    obtain ⟨u, hu, au⟩ := hA
    rw [map_mul, MvPolynomial.rename_X]
    exact ⟨_, .step _ hu, (h j).mul au⟩

#print axioms weak_evaluation

section Packets
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters N Δ ∅ p K
variable (P : (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) →
  IntermediateTatePrimitivePacket (M := N) (H := Δ) (S := ∅) (p := p) (k := PadicAlgCl p)
    Set.finite_empty a)
local instance : Finite I := finite_intermediateTateEigencharacters
noncomputable local instance : Fintype I := Fintype.ofFinite _

theorem good_polynomial {S : Set ℕ} (hS : S.Finite)
    (H : ∀ j : GoodIndex N S, E.UpToMultiple (generator Δ (asGood j))) (hp : ¬ p ∣ N) (τ : K ≃+* ℂ)
    (hτ : ∀ (a : I) (j : GoodHeckeGen N ∅),
      primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form j = τ (a.val j)) :
    ∃ (m : ℤ) (Q : PolynomialAt N) (u : AddMonoid.End (JH N Δ)), m ≠ 0 ∧
      Evaluates Δ Q u ∧ E.Algebraic u ∧
      ∀ a : I, MvPolynomial.eval₂Hom (Int.castRingHom K) a.val Q =
        if (P a).HasQuadraticSelfTwist then (m : K) else 0 := by
  let x (a : I) (j : GoodIndex N S) := primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form (asGood j)
  let s := Finset.univ.filter fun a : I => (P a).HasQuadraticSelfTwist
  let t := Finset.univ.filter fun a : I => ¬ (P a).HasQuadraticSelfTwist
  have lab (a : I) : (P a).HasQuadraticSelfTwist ↔ HasQuadraticDirichletSelfTwist (P a).form :=
    ((P a).selfTwist_iff_imaginary hp).trans
      (hasQuadraticDirichletSelfTwist_iff_hasImaginaryTwist
        (P a).isPrimitive.isEigenformWith).symm
  have sep : ∀ a ∈ s, ∀ b ∈ t, ∃ j, x a j = 0 ∧ x b j ≠ 0 := by
    intro a ha b hb
    obtain ⟨ℓ, ha', hb'⟩ := Audit.exists_good_prime_separating_cm
      (ε := (P a).nebentypus) (δ := (P b).nebentypus)
      (P a).level_dvd (P b).level_dvd (P a).form (P b).form
      ((lab a).mp (Finset.mem_filter.mp ha).2)
      (mt (lab b).mpr (Finset.mem_filter.mp hb).2) S hS
    exact ⟨ℓ, ha', hb'⟩
  have hint : ∀ j, ∃ q : Polynomial ℤ, q ≠ 0 ∧
      ∀ b ∈ t, q.eval₂ (Int.castRingHom ℂ) (x b j) = 0 := by
    intro j
    obtain ⟨q, hq, _, hann⟩ := TateComparison.exists_monic_annihilating_polynomial
      N Δ ∅ p (heckeDiamondInputsHAll N Δ) (asGood j)
    refine ⟨q, hq.ne_zero, ?_⟩
    intro b _
    obtain ⟨v, hv, he⟩ := exists_cuspHeckeEigenvector_of_primitivePacket
      N Δ ∅ (P b).level_dvd (P b).isPrimitive (P b).trivialOnSubgroup
    -- As in CheckNewformMultiplicity, apply the annihilator to one nonzero eigenvector.
    let T := cuspHeckeGenerator N Δ ∅ (asGood j)
    let V := CuspForm (CohCarrier.GammaH N Δ) 2
    have han : Polynomial.aeval T (q.map (algebraMap ℤ ℂ)) = 0 := by
      rw [← Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℂ (Module.End ℂ V)).symm]
      exact hann
    have h := Module.End.aeval_apply_of_mem_apply_eq_smul (p := q.map (algebraMap ℤ ℂ)) (he (asGood j))
    rw [han, LinearMap.zero_apply] at h
    exact (Polynomial.eval_map_algebraMap _ _).symm.trans ((smul_eq_zero.mp h.symm).resolve_right hv)
  obtain ⟨m, Q, hm, hs, ht⟩ := Audit.integral_projector_on_eigenvalues x s t sep hint
  obtain ⟨u, hu, n, hn, halg⟩ := weak_evaluation H Q
  refine ⟨n • m, _, _, by rw [nsmul_eq_mul]; exact mul_ne_zero (by exact_mod_cast hn) hm,
    hu.nsmul n, halg, fun a => ?_⟩
  have ev : τ.toRingHom.comp ((MvPolynomial.eval₂Hom (Int.castRingHom K) a.val).comp
      (MvPolynomial.rename (asGood (N := N) (S := S))).toRingHom) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (x a) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
      exact (hτ a (asGood j)).symm
  apply τ.injective
  rw [map_nsmul, map_nsmul]
  have he := DFunLike.congr_fun ev Q
  change τ (MvPolynomial.eval₂Hom (Int.castRingHom K) a.val (MvPolynomial.rename asGood Q)) = _ at he
  rw [he]
  split
  next h => rw [hs a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), map_intCast, nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  next h => rw [ht a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), map_zero, smul_zero]


end Packets


open Paper60.IndependentWork.HeckeInclusion TauCeti
theorem exists_algebraic_cm (S : Set ℕ) (hS : S.Finite)
    (H : ∀ j : GoodIndex N S, E.UpToMultiple (generator Δ (asGood j))) :
    ∃ A : CMOperator Δ, E.Algebraic A.op := by
  obtain ⟨p,hp',hprime⟩ := Nat.exists_infinite_primes (N + 1)
  let hp'': Fact p.Prime := ⟨hprime⟩
  have hp : ¬ p ∣ N := fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (NeZero.pos N) h)) hp'
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)
  obtain ⟨P, hP⟩ := exists_packets_common_embedding Δ τ
  obtain ⟨m, Q, u, hm, hu, halg, evalQ⟩ := good_polynomial P hS H hp τ hP
  refine ⟨⟨m, Q, u, hm, hu, ?_, p, hp'', hp, P, evalQ, ?_⟩, halg⟩
  · obtain ⟨e, he, hc⟩ := exists_classicalIndex_equiv P hp τ hP
    intro v
    obtain ⟨i, rfl⟩ := e.surjective v
    have ev : τ.toRingHom.comp (MvPolynomial.eval₂Hom
        (Int.castRingHom (PadicAlgCl p)) i.1.val) =
        MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (classicalIndexSystem (e i).val) := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro j
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
        exact (he i j).symm
    rw [← ev, RingHom.comp_apply, evalQ]
    have lab := ((P i.1).selfTwist_iff_imaginary hp).trans (hc i)
    by_cases h : (e i).val ∈ compatibleCMIndices Δ <;> simp [lab, h]

  · rw [← card_selfTwistCopies_eq_cm P hp τ hP]
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.refl _) ?_
    intro i
    have hn : (m : PadicAlgCl p) ≠ 0 := by exact_mod_cast hm
    simp [evalQ, hn]

theorem geometric_cm_of_good_primes {ℓ : ℕ} [Fact ℓ.Prime] (M : GoodReduction.Models N Δ ℓ)
    (S : Set ℕ) (hS : S.Finite)
    (H : ∀ j : GoodIndex N S, (fourierPoints M).UpToMultiple (generator Δ (asGood j))) :
    ∃ (A : CMOperator Δ) (C : Factor (fourierPoints M) A.op)
      (D : Factor (fourierPoints M) (complement A.scale A.op)),
      SmoothOfRelativeDimension (Module.finrank ℂ (cmSubspaceDelta N Δ)) C.b ∧
      Nonempty (RealizesCM Δ C.law) ∧ C.NoMaps D ∧ D.NoMaps C := by
  obtain ⟨A,hA⟩ := exists_algebraic_cm S hS H
  exact ⟨A,fourier_geometric_cm M A hA⟩

#print axioms geometric_cm_of_good_primes

/-- If the cusp space is entirely CM or has no CM part, the arithmetic
endomorphism is already a scalar, so there is no correspondence hypothesis. -/
theorem algebraic_pure (E : JacobianPoints Δ L) (A : CMOperator Δ)
    (hc : Module.finrank ℂ (cmSubspaceDelta N Δ) = 0 ∨
      Module.finrank ℂ (cmSubspaceDelta N Δ) = Module.finrank ℂ (PeriodSpace Δ)) :
    E.Algebraic A.op := by
  have hfd := finiteDimensional_intermediateCuspForms N Δ
  obtain ⟨ι, hi⟩ := exists_marking Δ
  rcases hc with h0 | hfull
  · have ht : A.tangent = 0 := LinearMap.range_eq_bot.mp
      (Submodule.finrank_eq_zero.mp (A.tangent_dimension.trans h0))
    have hu : A.op = 0 := by
      apply AddMonoidHom.ext
      intro x
      apply hi.inj
      obtain ⟨z, hz⟩ := (periods Δ).mkQ_surjective (ι x)
      change ι (A.op x) = ι 0
      rw [hi.apply A.evaluation x z hz.symm]
      change (periods Δ).mkQ (A.tangent z) = ι 0
      rw [ht, LinearMap.zero_apply, map_zero, map_zero]
    rw [hu]
    exact E.alg_zero
  · have hr : LinearMap.range A.tangent = ⊤ :=
      Submodule.eq_top_of_finrank_eq (A.tangent_dimension.trans hfull)
    have ht (z : PeriodSpace Δ) : A.tangent z = A.scale • z := by
      obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.mp hr z
      exact A.absorb A w
    have hu : A.op = A.scale • (1 : AddMonoid.End (JH N Δ)) := by
      apply AddMonoidHom.ext
      intro x
      apply hi.inj
      obtain ⟨z, hz⟩ := (periods Δ).mkQ_surjective (ι x)
      change ι (A.op x) = ι (A.scale • x)
      rw [hi.apply A.evaluation x z hz.symm, map_zsmul, ← hz]
      exact (congrArg (periods Δ).mkQ (ht z)).trans (map_zsmul _ _ _)
    rw [hu]
    exact E.alg_id.zsmul A.scale

theorem fourier_geometric_cm_pure {ℓ : ℕ} [Fact ℓ.Prime] (M : GoodReduction.Models N Δ ℓ)
    (A : CMOperator Δ)
    (hc : Module.finrank ℂ (cmSubspaceDelta N Δ) = 0 ∨
      Module.finrank ℂ (cmSubspaceDelta N Δ) = Module.finrank ℂ (PeriodSpace Δ)) :
    ∃ (C : Factor (fourierPoints M) A.op)
      (D : Factor (fourierPoints M) (complement A.scale A.op)),
      SmoothOfRelativeDimension (Module.finrank ℂ (cmSubspaceDelta N Δ)) C.b ∧
      Nonempty (RealizesCM Δ C.law) ∧ C.NoMaps D ∧ D.NoMaps C :=
  fourier_geometric_cm M A (algebraic_pure _ _ hc)

#print axioms fourier_geometric_cm_pure

end
end Paper60.CMComparison
