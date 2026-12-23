import CheckPacketCMBasis
import CheckFLTNewformHeckeCharacters

/-! A separation lemma for the CM comparison in Paper 60.
The excluded primes can contain the auxiliary characteristic and any finite omissions. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Paper60.Audit
open Paper60.OggPort Paper60.OggHecke HeckeRing.GL2 ModularFormClass
open Paper60.CMBridgeWork.DimensionBridge
open AlgebraicCurve ModularCurve Paper60 CongruenceSubgroup
open scoped Classical

/-- At some good Hecke generator, the CM character vanishes and the non-CM character does not. -/
theorem exists_good_prime_separating_cm
    {N M R : ℕ} [NeZero N] (hM : M ∣ N) (hR : R ∣ N)
    {ε : DirichletCharacter ℂ M} {δ : DirichletCharacter ℂ R}
    (F : CuspForm (Gamma1 M) 2) (G : CuspForm (Gamma1 R) 2)
    (hF : HasQuadraticDirichletSelfTwist F) (hG : ¬ HasQuadraticDirichletSelfTwist G)
    (S : Set ℕ) (hS : S.Finite) :
    ∃ ℓ : {q : ℕ // q.Prime ∧ ¬ q ∣ N ∧ q ∉ S},
      primitivePacket N S hM ε F (.inl ℓ) = 0 ∧
      primitivePacket N S hR δ G (.inl ℓ) ≠ 0 := by
  classical
  obtain ⟨m, hm, ψ, B, hψ, hψ₂, hfix⟩ := hF
  by_contra hn
  apply hG
  refine ⟨m, hm, ψ, B ∪ N.primeFactors ∪ hS.toFinset, hψ, hψ₂, ?_⟩
  intro q hq _ hqm hqB
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, not_or] at hqB
  have hnq : ¬ q ∣ N := fun h => hqB.1.2 (Nat.mem_primeFactors.mpr ⟨hq, h, NeZero.ne N⟩)
  have hc := (hq.coprime_iff_not_dvd.mpr hnq).coprime_dvd_right hM
  by_cases h : ψ (q : ZMod m) = 1
  · rw [h, one_mul]
  have hz : qCoeff F q = 0 := by
    by_contra hne
    exact h (mul_right_cancel₀ hne ((hfix q hq hc hqm hqB.1.1).trans (one_mul _).symm))
  have hz' : qCoeff G q = 0 := by
    by_contra hne
    exact hn ⟨⟨q, hq, hnq, hqB.2⟩, hz, hne⟩
  rw [hz', mul_zero]

#check exists_good_prime_separating_cm
#print axioms exists_good_prime_separating_cm

open Polynomial

/-- Drop the full power of X from the common annihilator at a separating prime. -/
theorem single_detector {K ι : Type*} [Field K] (x y : ι → K) (j : ι)
    (hx : x j = 0) (hy : y j ≠ 0)
    (p : Polynomial ℤ) (hp : p ≠ 0) (hpy : p.eval₂ (Int.castRingHom K) (y j) = 0) :
    ∃ (m : ℤ) (Q : MvPolynomial ι ℤ), m ≠ 0 ∧
      MvPolynomial.eval₂Hom (Int.castRingHom K) x Q = (m : K) ∧
      MvPolynomial.eval₂Hom (Int.castRingHom K) y Q = 0 := by
  obtain ⟨q, he, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [dvd_iff_isRoot, IsRoot, ← coeff_zero_eq_eval_zero] at hn
  simp only [map_zero, sub_zero] at he
  let k := p.rootMultiplicity 0
  have he' : p = X ^ k * q := he
  rw [he', eval₂_mul, eval₂_pow, eval₂_X] at hpy
  refine ⟨q.coeff 0, q.eval₂ MvPolynomial.C (MvPolynomial.X j), hn, ?_, ?_⟩
  · rw [hom_eval₂, MvPolynomial.eval₂Hom_X', hx, eval₂_at_zero]
    simp
  · rw [hom_eval₂, MvPolynomial.eval₂Hom_X']
    have hv : (MvPolynomial.eval₂Hom (Int.castRingHom K) y).comp
        (MvPolynomial.C : ℤ →+* MvPolynomial ι ℤ) = Int.castRingHom K :=
      RingHom.ext (fun _ => MvPolynomial.eval₂Hom_C _ _ _)
    rw [hv]
    exact (mul_eq_zero.mp hpy).resolve_left (pow_ne_zero _ hy)

#check single_detector
#print axioms single_detector

/-- Simultaneous integral separation, also when either class is empty. -/
theorem integral_projector_on_eigenvalues {K ι α : Type*} [Field K]
    (x : α → ι → K) (s t : Finset α)
    (hsep : ∀ a ∈ s, ∀ b ∈ t, ∃ j, x a j = 0 ∧ x b j ≠ 0)
    (hint : ∀ j, ∃ p : Polynomial ℤ, p ≠ 0 ∧
      ∀ b ∈ t, p.eval₂ (Int.castRingHom K) (x b j) = 0) :
    ∃ (m : ℤ) (Q : MvPolynomial ι ℤ), m ≠ 0 ∧
      (∀ a ∈ s, MvPolynomial.eval₂Hom (Int.castRingHom K) (x a) Q = (m : K)) ∧
      (∀ b ∈ t, MvPolynomial.eval₂Hom (Int.castRingHom K) (x b) Q = 0) := by
  classical
  have row (a : α) (ha : a ∈ s) :
      ∃ (m : ℤ) (Q : MvPolynomial ι ℤ), m ≠ 0 ∧
        MvPolynomial.eval₂Hom (Int.castRingHom K) (x a) Q = (m : K) ∧
        (∀ b ∈ t, MvPolynomial.eval₂Hom (Int.castRingHom K) (x b) Q = 0) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, 1, one_ne_zero, by simp, by simp⟩
    | @insert b t _ ih =>
      obtain ⟨j, hx, hy⟩ := hsep a ha b (Finset.mem_insert_self _ _)
      obtain ⟨p, hp, hall⟩ := hint j
      obtain ⟨n, R, hn, hRa, hRb⟩ := single_detector _ _ j hx hy p hp
        (hall b (Finset.mem_insert_self _ _))
      obtain ⟨m, Q, hm, hQa, hQt⟩ := ih
        (fun c hc d hd => hsep c hc d (Finset.mem_insert_of_mem hd))
        (fun k => by
          obtain ⟨q, hq, hqt⟩ := hint k
          exact ⟨q, hq, fun c hc => hqt c (Finset.mem_insert_of_mem hc)⟩)
      refine ⟨m*n, Q*R, mul_ne_zero hm hn, by rw [map_mul, hQa, hRa, Int.cast_mul], ?_⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [map_mul, hRb, mul_zero]
      · rw [map_mul, hQt c hc, zero_mul]
  clear hsep
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, one_ne_zero, by simp, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨n, R, hn, hRa, hRt⟩ := row a (Finset.mem_insert_self _ _)
    obtain ⟨m, Q, hm, hQs, hQt⟩ := ih (fun c hc => row c (Finset.mem_insert_of_mem hc))
    refine ⟨m*n, (m : MvPolynomial ι ℤ)*R + (n : MvPolynomial ι ℤ)*Q - Q*R,
      mul_ne_zero hm hn, ?_, ?_⟩
    · intro c hc
      simp only [map_sub, map_add, map_mul, map_intCast, Int.cast_mul]
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [hRa]; ring
      · rw [hQs c hc]; ring
    · intro b hb
      simp only [map_sub, map_add, map_mul, hRt b hb, hQt b hb, mul_zero, add_zero, sub_zero]

#check integral_projector_on_eigenvalues
#print axioms integral_projector_on_eigenvalues

section Packets
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters N Δ ∅ p K
variable (P : (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) →
  IntermediateTatePrimitivePacket (M := N) (H := Δ) (S := ∅) (p := p) (k := PadicAlgCl p)
    Set.finite_empty a)
local instance : Finite I := finite_intermediateTateEigencharacters
noncomputable local instance : Fintype I := Fintype.ofFinite _

/-- On the simultaneous characters of the intermediate Tate module, a single integral
Hecke polynomial has value m on the CM packets and zero on the others. -/
theorem cm_packet_polynomial (hp : ¬ p ∣ N) (τ : K ≃+* ℂ)
    (hτ : ∀ (a : I) (j : GoodHeckeGen N ∅),
      primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form j = τ (a.val j)) :
    ∃ (m : ℤ) (Q : MvPolynomial (GoodHeckeGen N ∅) ℤ), m ≠ 0 ∧
      ∀ a : I, MvPolynomial.eval₂Hom (Int.castRingHom K) a.val Q =
        if (P a).HasQuadraticSelfTwist then (m : K) else 0 := by
  let x (a : I) := primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form
  let s := Finset.univ.filter fun a : I => (P a).HasQuadraticSelfTwist
  let t := Finset.univ.filter fun a : I => ¬ (P a).HasQuadraticSelfTwist
  have lab (a : I) : (P a).HasQuadraticSelfTwist ↔ HasQuadraticDirichletSelfTwist (P a).form :=
    ((P a).selfTwist_iff_imaginary hp).trans
      (hasQuadraticDirichletSelfTwist_iff_hasImaginaryTwist
        (P a).isPrimitive.isEigenformWith).symm
  have sep : ∀ a ∈ s, ∀ b ∈ t, ∃ j, x a j = 0 ∧ x b j ≠ 0 := by
    intro a ha b hb
    obtain ⟨ℓ, ha', hb'⟩ := exists_good_prime_separating_cm
      (ε := (P a).nebentypus) (δ := (P b).nebentypus)
      (P a).level_dvd (P b).level_dvd (P a).form (P b).form
      ((lab a).mp (Finset.mem_filter.mp ha).2)
      (mt (lab b).mpr (Finset.mem_filter.mp hb).2) ∅ Set.finite_empty
    exact ⟨.inl ℓ, ha', hb'⟩
  have hint : ∀ j, ∃ q : Polynomial ℤ, q ≠ 0 ∧
      ∀ b ∈ t, q.eval₂ (Int.castRingHom ℂ) (x b j) = 0 := by
    intro j
    obtain ⟨q, hq, _, hann⟩ := TateComparison.exists_monic_annihilating_polynomial
      N Δ ∅ p (heckeDiamondInputsHAll N Δ) j
    refine ⟨q, hq.ne_zero, ?_⟩
    intro b _
    obtain ⟨v, hv, he⟩ := exists_cuspHeckeEigenvector_of_primitivePacket
      N Δ ∅ (P b).level_dvd (P b).isPrimitive (P b).trivialOnSubgroup
    -- As in CheckNewformMultiplicity, apply the annihilator to one nonzero eigenvector.
    let T := cuspHeckeGenerator N Δ ∅ j
    let V := CuspForm (CohCarrier.GammaH N Δ) 2
    have han : Polynomial.aeval T (q.map (algebraMap ℤ ℂ)) = 0 := by
      rw [← Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℂ (Module.End ℂ V)).symm]
      exact hann
    have h := Module.End.aeval_apply_of_mem_apply_eq_smul (p := q.map (algebraMap ℤ ℂ)) (he j)
    rw [han, LinearMap.zero_apply] at h
    exact (Polynomial.eval_map_algebraMap _ _).symm.trans ((smul_eq_zero.mp h.symm).resolve_right hv)
  obtain ⟨m, Q, hm, hs, ht⟩ := integral_projector_on_eigenvalues x s t sep hint
  refine ⟨m, Q, hm, fun a => ?_⟩
  have ev : τ.toRingHom.comp (MvPolynomial.eval₂Hom (Int.castRingHom K) a.val) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (x a) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp
    · intro j
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact (hτ a j).symm
  apply τ.injective
  change (τ.toRingHom.comp (MvPolynomial.eval₂Hom (Int.castRingHom K) a.val)) Q = _
  rw [ev]
  split
  next h => rw [hs a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), map_intCast]
  next h => rw [ht a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), map_zero]

#check cm_packet_polynomial
#print axioms cm_packet_polynomial

/-- The nonzero support counted with oldform multiplicities has exactly the CM dimension.
This is a spectral count. It makes no claim about the dimension of an abelian subvariety. -/
theorem exists_cm_polynomial_with_count (Δ : Subgroup (ZMod N)ˣ) (hp : ¬ p ∣ N)
    (τ : PadicAlgCl p ≃+* ℂ) :
    ∃ (P : (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) →
        IntermediateTatePrimitivePacket (M := N) (H := Δ) (S := ∅) (p := p) (k := PadicAlgCl p)
          Set.finite_empty a)
      (m : ℤ) (Q : MvPolynomial (GoodHeckeGen N ∅) ℤ), m ≠ 0 ∧
        (∀ a, MvPolynomial.eval₂Hom (Int.castRingHom (PadicAlgCl p)) a.val Q =
          if (P a).HasQuadraticSelfTwist then (m : PadicAlgCl p) else 0) ∧
        Nat.card {i : (Σ a, Fin (P a).copies) //
          MvPolynomial.eval₂Hom (Int.castRingHom (PadicAlgCl p)) i.1.val Q ≠ 0} =
            Module.finrank ℂ (Paper60.SectionSeven.cmSubspaceDelta N Δ) := by
  obtain ⟨P, hP⟩ := exists_packets_common_embedding Δ τ
  obtain ⟨m, Q, hm, evalQ⟩ := cm_packet_polynomial P hp τ hP
  refine ⟨P, m, Q, hm, evalQ, ?_⟩
  rw [← card_selfTwistCopies_eq_cm P hp τ hP]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) ?_
  intro i
  have hn : (m : PadicAlgCl p) ≠ 0 := by exact_mod_cast hm
  simp [evalQ, hn]

end Packets

#check exists_cm_polynomial_with_count
#print axioms exists_cm_polynomial_with_count


end Paper60.Audit
