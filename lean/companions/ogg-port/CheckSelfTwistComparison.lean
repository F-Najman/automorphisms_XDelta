import CheckGeneralSelfTwistPacket
import CheckPrimitiveNewformRepresentationCMCharacter
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Polynomial Representation ModularFormClass
open TauCeti TauCeti.Multiquadratic
open scoped TensorProduct

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

section Primitive

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
variable {ε : DirichletCharacter ℂ N} {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
  (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
  (htriv : ∀ u : (ZMod N)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)

local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)
variable (f : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)).range →+* k)
local notation "a" => intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv f
local notation "E" => heckeEigenspace (intermediateGoodTateOperator N H S p k) (Subtype.val a)
local notation "ρ" => intermediateTateEigenrepresentation N H S p k a

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
local instance : AddCommGroup E := Submodule.addCommGroup _
local instance : Module.Free k E := Module.Free.of_divisionRing _ _

include H hg hS htriv f


local instance : Module.Finite k E := Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective

/-- An arithmetic self-twist from an identity on the specialized traces of
a native primitive packet. The inverse diamond factor cancels. -/
theorem primitiveTate_equiv_scalarTwist_of_trace
    (hc : Continuous (algebraMap ℤ_[p] k)) (hi : (ρ).IsIrreducible)
    (χ : Gal →* kˣ) (hχc : Continuous χ) (hχ₂ : ∀ s, χ s ^ 2 = 1)
    (B : Finset ℕ)
    (hfix : ∀ q : ℕ, ∀ hq : q.Prime, ∀ hqN : ¬ q ∣ N, ∀ hqS : q ∉ S, q ∉ B →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime q →
        ∀ s : Gal, A.IsFrobeniusAt s q →
          let t := (specializedPrimitivePrimeValues N S k f hq hqN hqS).1
          t = (χ s : k) * t) : Nonempty ((ρ).Equiv (scalarTwist ρ χ)) := by
  classical
  have hdiv : (N / N).divisors.card = 1 := by simp [Nat.div_self (NeZero.pos N)]
  have hdim := finrank_intermediateTateEigenspace_of_primitivePacket N H S p k hS
    (dvd_refl N) hg htriv f
  rw [hdiv, mul_one] at hdim
  change Module.finrank k E = 2 at hdim
  let : (ρ).IsIrreducible := hi
  let b := Module.finBasisOfFinrankEq k E hdim
  have hb : Continuous (fun s : Gal => LinearMap.toMatrix b b (ρ s)) :=
    continuous_intermediateTateEigenmatrix N H p k hc S a b
  let B₀ := insert p (B ∪ hS.toFinset ∪ N.primeFactors)
  refine Nonempty.map (fun e : (scalarTwist ρ χ).Equiv ρ => e.symm) ?_
  refine nonempty_equiv_scalarTwist_of_quadratic_on_dense ρ ρ χ hdim b b
    hb hb (Units.continuous_val.comp hχc) (dense_goodFrobeniusConjugates B₀) ?_
  rintro γ ⟨q, A, s, β, hq, hqB₀, hA, hs, rfl⟩
  apply representation_quadratic_of_conjugate (scalarTwist ρ χ) ρ s β
  simp only [B₀, Finset.mem_insert, Finset.mem_union, not_or] at hqB₀
  obtain ⟨hqp, ⟨⟨hqB, hqS₀⟩, hqL⟩⟩ := hqB₀
  have hqS : q ∉ S := fun h => hqS₀ (hS.mem_toFinset.mpr h)
  have hqN' : ¬ q ∣ N := fun h => hqL (Nat.mem_primeFactors.mpr ⟨hq, h, NeZero.ne N⟩)
  let t := (specializedPrimitivePrimeValues N S k f hq hqN' hqS).1
  let δ := (specializedPrimitivePrimeValues N S k f hq hqN' hqS).2
  have hpoly := intermediateTateEigenrepresentation_charpoly_frobenius_of_primitivePacket
    N H S p k (dvd_refl N) hg hS htriv f hq hqS hqN' hqp A hA s hs
  change LinearMap.charpoly (ρ s) =
    (X ^ 2 - C (t / δ) * X + C ((q : k) / δ)) ^ (N / N).divisors.card at hpoly
  rw [hdiv, pow_one] at hpoly
  obtain ⟨ht, hdetF⟩ := trace_det_of_rankTwo_charpoly (ρ s) _ _ hdim hpoly
  have htχ : t = (χ s : k) * t := hfix q hq hqN' hqS hqB A hA s hs
  have htr : LinearMap.trace k E (scalarTwist ρ χ s) = LinearMap.trace k E (ρ s) := by
    rw [scalarTwist_apply, map_smul, smul_eq_mul, ht, ← mul_div_assoc, ← htχ]
  have hdχ : (χ s : k) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg (fun u : kˣ => (u : k)) (hχ₂ s)
  have hdet : LinearMap.det (scalarTwist ρ χ s) = LinearMap.det (ρ s) := by
    rw [scalarTwist_apply, LinearMap.det_smul, hdim, hdχ, one_mul]
  rw [htr, hdet, ht, hdetF]
  have hCH := LinearMap.aeval_self_charpoly (ρ s)
  rw [hpoly] at hCH
  simpa only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul] using hCH

end Primitive

namespace IntermediateTatePrimitivePacket

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] {hS : S.Finite}
variable {a : IntermediateTateEigencharacters M H S p k}
  (P : IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)

/-- On an ordinarily irreducible primitive constituent, cofinite
classical quadratic self-twist identities determine arithmetic self-twists. -/
theorem hasQuadraticSelfTwist_of_hasQuadraticDirichletSelfTwist
    (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : Representation.IsIrreducible (V := P.Space) P.rep)
    (h : HasQuadraticDirichletSelfTwist P.form) : P.HasQuadraticSelfTwist := by
  classical
  obtain ⟨m, hm, ψ, B, hprim, hsq, hfix⟩ := h
  let : NeZero m := ⟨by omega⟩
  obtain ⟨d, ⟨hd, hdm, hval⟩, _⟩ :=
    (MulChar.isQuadratic_iff_sq_eq_one.mpr hsq).existsUnique_isFundamentalDiscr_apply_eq
  have he : d.natAbs = m := hdm.trans hprim
  subst m
  let κ : CyclotomicField d.natAbs ℚ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let χ := kroneckerGaloisCharacter k d hd.emod_four_eq_zero_or_one hd.ne_zero κ
  let ψk := fundamentalDiscriminantCharCast k d hd
  have hχk : ψk.toUnitHom.comp (levelCyclotomicCharacter d.natAbs κ) = χ := by
    change ψk.toUnitHom.comp _ =
      (kroneckerChar k d hd.emod_four_eq_zero_or_one hd.ne_zero).toUnitHom.comp _
    rw [show ψk = kroneckerChar k d hd.emod_four_eq_zero_or_one hd.ne_zero from
      fundamentalDiscriminantCharCast_eq_kroneckerChar hd hd.emod_four_eq_zero_or_one]
  have hχ₁ : χ ≠ 1 := by
    intro he
    have hψ₁ := (dirichletCharacter_eq_one_iff_galoisCharacter_eq_one χ κ ψk hχk).mpr he
    have hψc := DirichletCharacter.eq_one_iff_conductor_eq_one.mp hψ₁
    have hlevel : ψk.conductor = d.natAbs := isPrimitive_fundamentalDiscriminantCharCast hd
    omega
  have hχ₂ := kroneckerGaloisCharacter_sq k d hd.emod_four_eq_zero_or_one hd.ne_zero κ
  have hχc : Continuous χ := hχk ▸ continuous_comp_levelCyclotomicCharacter d.natAbs κ ψk.toUnitHom
  refine ⟨χ, hχc, hχ₁, hχ₂, ?_⟩

  refine primitiveTate_equiv_scalarTwist_of_trace P.level
    (H.map (ZMod.unitsMap P.level_dvd)) (oldformLowerOmissions M S) p k
    P.isPrimitive (oldformLowerOmissions_finite M hS) P.lowerTrivial
    (primitivePacket_specializationAtLowerLevel S P.level_dvd P.nebentypus P.form P.specialization)
    hc hi χ hχc hχ₂ (B ∪ d.natAbs.primeFactors) ?_
  intro q hq hqL' hqS hB A hA s hs
  obtain ⟨hqB, hqd⟩ := not_or.mp (mt Finset.mem_union.mpr hB)
  have hqd' : ¬ q ∣ d.natAbs := fun h => hqd (Nat.mem_primeFactors.mpr ⟨hq, h, Int.natAbs_ne_zero.mpr hd.ne_zero⟩)
  apply specializedPrimitivePrimeValues_trace_twist_of_kronecker_vanishing
    k d hd.emod_four_eq_zero_or_one hd.ne_zero κ P.level (oldformLowerOmissions M S)
    _ hq hqL' hqd' hqS A hA s hs
  intro hsign
  have hqdm := hq.coprime_iff_not_dvd.mpr hqd'
  have hv := hval (q : ℤ) (Nat.isCoprime_iff_coprime.mpr hqdm)
  rw [fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_intCast, hsign] at hv
  have hv' : ψ (q : ZMod d.natAbs) = (-1 : ℂ) := by simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_one] using hv
  have hcoeff := hfix q hq (hq.coprime_iff_not_dvd.mpr hqL') hqdm hqB
  rw [hv', neg_one_mul] at hcoeff
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp hcoeff.symm)

/-- Arithmetic quadratic self-twists and classical quadratic self-twists
detect the same irreducible primitive Tate constituents. -/
theorem hasQuadraticSelfTwist_iff_hasQuadraticDirichletSelfTwist
    (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : Representation.IsIrreducible (V := P.Space) P.rep) :
    P.HasQuadraticSelfTwist ↔ HasQuadraticDirichletSelfTwist P.form :=
  ⟨P.hasQuadraticDirichletSelfTwist_of_hasQuadraticSelfTwist,
    P.hasQuadraticSelfTwist_of_hasQuadraticDirichletSelfTwist hc hi⟩

#print axioms primitiveTate_equiv_scalarTwist_of_trace
#print axioms hasQuadraticSelfTwist_of_hasQuadraticDirichletSelfTwist
#print axioms hasQuadraticSelfTwist_iff_hasQuadraticDirichletSelfTwist

end IntermediateTatePrimitivePacket
end
end Paper60.OggPort
