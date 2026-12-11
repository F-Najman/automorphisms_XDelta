import CheckOldformPacketSpecialization
import CheckOldformRepresentationComparison
import CheckIntermediateTateContinuity
import CheckPrimitiveNewformRepresentation
import CheckCyclotomicDescent

/-! The exact oldform multiplicity as a Galois representation, for each
primitive Tate block whose irreducibility is available. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Polynomial
open scoped TensorProduct

noncomputable section

set_option linter.style.haveILetI false
set_option maxHeartbeats 1800000

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

/-- All conjugates of Frobenius at primes good for the level and the Tate
prime, with the specified primes omitted from the Hecke algebra. -/
def oldformGoodFrobenius (M p : ℕ) (S : Set ℕ) : Set Gal :=
  {u | ∃ (q : ℕ) (A : ValuationSubring (AlgebraicClosure ℚ)) (s v : Gal),
    q.Prime ∧ q ∉ S ∧ ¬ q ∣ M ∧ q ≠ p ∧ A.LiesOverPrime q ∧ A.IsFrobeniusAt s q ∧ u = v * s * v⁻¹}

variable {M L : ℕ} [NeZero M] [NeZero L] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

variable (hL : L ∣ M) {ε : DirichletCharacter ℂ L} {g : CuspForm (CongruenceSubgroup.Gamma1 L) 2}
variable (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
variable (htriv : ∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1)
variable (ϕ : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)).range →+* k)

local notation "H₀" => H.map (ZMod.unitsMap hL)
local notation "S₀" => oldformLowerOmissions M S
local notation "a₀" => oldformLowerEigencharacter H S p k hL hg hS htriv ϕ
local notation "a" => intermediateTateEigencharacter_of_primitivePacket M H S p k hS hL hg htriv ϕ
local notation "U" => heckeEigenspace (intermediateGoodTateOperator L H₀ S₀ p k) (Subtype.val a₀)
local notation "W" => heckeEigenspace (intermediateGoodTateOperator M H S p k) (Subtype.val a)
local notation "ρ" => intermediateTateEigenrepresentation L H₀ S₀ p k a₀
local notation "σ" => intermediateTateEigenrepresentation M H S p k a

local instance : AddCommGroup U := Submodule.addCommGroup _
local instance : AddCommGroup W := Submodule.addCommGroup _
local instance : Module.Free k U := Module.Free.of_divisionRing k U
local instance : Module.Free k W := Module.Free.of_divisionRing k W

include H hL hg hS htriv ϕ

/-- Frobenius on the higher-level block satisfies the characteristic
quadratic of the primitive rank-two Tate block over the same specialization. -/
theorem oldformTate_frobeniusSatisfiesPrimitiveQuadratic
    {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) (hqM : ¬ q ∣ M) (hqp : q ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q)
    (s : Gal) (hs : A.IsFrobeniusAt s q) :
    σ s ^ 2 - LinearMap.trace k U (ρ s) • σ s +
      LinearMap.det (A := k) (M := U) (ρ s) • (1 : Module.End k W) = 0 := by
  letI : Module.Finite ℤ_[p] (TateModule p (JH L H₀)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH L p H₀).1
  letI : FiniteDimensional k U := inferInstance
  have hqL : ¬ q ∣ L := fun hd => hqM (hd.trans hL)
  have hqS₀ : q ∉ S₀ := fun h =>
    h.elim hqS (fun h => hqM (Nat.dvd_of_mem_primeFactors h))
  have hcop := (hq.coprime_iff_not_dvd).mpr hqM
  let t₁ := (Subtype.val a) (.inl ⟨q, hq, hqM, hqS⟩)
  let d₁ := (Subtype.val a) (.inr (ZMod.unitOfCoprime q hcop))
  let t₀ := (Subtype.val a₀) (.inl ⟨q, hq, hqL, hqS₀⟩)
  let d₀ := (Subtype.val a₀) (.inr (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqL)))
  have ht : t₀ = t₁ := oldformLowerEigencharacter_apply H S p k hL hg hS htriv ϕ (.inl ⟨q, hq, hqM, hqS⟩)
  have hd : d₀ = d₁ := by
    have hh := oldformLowerEigencharacter_apply H S p k hL hg hS htriv ϕ (.inr (ZMod.unitOfCoprime q hcop))
    rwa [oldformLowerGenerator_primeDiamond] at hh
  have hdim : Module.finrank k U = 2 := oldformLowerEigencharacter_finrank H S p k hL hg hS htriv ϕ
  have hchar := intermediateTateEigenrepresentation_charpoly_frobenius L H₀ S₀ p k a₀ 1
    (by simpa only [mul_one] using hdim) hq hqS₀ hqL hqp A hA s hs
  change LinearMap.charpoly (R := k) (M := U) (ρ s) =
    (X ^ 2 - C (t₀ / d₀) * X + C ((q : k) / d₀)) ^ 1 at hchar
  rw [pow_one, ht, hd] at hchar
  obtain ⟨htr, hdet⟩ := trace_det_of_rankTwo_charpoly (ρ s) (t₁ / d₁) ((q : k) / d₁) hdim hchar
  rw [htr, hdet]
  have hQ := intermediateTateEigenrepresentation_aeval_frobenius M H S p k a
    hq hqS hqM hqp A hA s hs
  change aeval (σ s) (X ^ 2 - C (t₁ / d₁) * X + C ((q : k) / d₁) : k[X]) = 0 at hQ
  simpa only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using hQ

/-- The determinant of the primitive rank-two constituent, stated at the
ambient level with the inverse native diamond used in the paper. -/
theorem oldformPrimitiveTate_det_eq_positiveDiamond
    (κ : CyclotomicField M ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (s : Gal) :
    let d := levelCyclotomicCharacter M κ s
    LinearMap.det (A := k) (M := U) (ρ s) =
      algebraMap ℤ_[p] k (↑(cyclotomicCharacter (AlgebraicClosure ℚ) p s.toRingEquiv) : ℤ_[p]) *
        (Subtype.val a) (.inr d⁻¹) := by
  let d := levelCyclotomicCharacter M κ s
  let c := (d : ZMod M).val
  have hc : c.Coprime M := ZMod.val_coe_unit_coprime d
  let z := κ (levelCyclotomicRoot M)
  letI : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  have hz : IsPrimitiveRoot z M :=
    (IsCyclotomicExtension.zeta_spec M ℚ (CyclotomicField M ℚ)).map_of_injective κ.injective
  have hs : s z = z ^ c := (levelCyclotomicCharacter_eq_iff M κ s d).mp rfl
  have hpowers (ζ : AlgebraicClosure ℚ) (hζ : ζ ^ L = 1) : s ζ = ζ ^ c := by
    obtain ⟨m, hm⟩ := hL
    have hζM : ζ ^ M = 1 := by rw [hm, pow_mul, hζ, one_pow]
    obtain ⟨j, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hζM
    rw [map_pow, hs, ← pow_mul, ← pow_mul, Nat.mul_comm c j]
  have hD : ZMod.unitOfCoprime c (hc.coprime_dvd_right hL) = ZMod.unitsMap hL d := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, ZMod.unitsMap_val, ← ZMod.natCast_zmod_val (d : ZMod M),
      ZMod.cast_natCast hL]
  have heig : (Subtype.val a₀) (.inr (ZMod.unitOfCoprime c (hc.coprime_dvd_right hL))) =
      (Subtype.val a) (.inr d) := by
    rw [hD]
    exact oldformLowerEigencharacter_apply H S p k hL hg hS htriv ϕ (.inr d)
  have hu : Module.finrank k U = 2 := oldformLowerEigencharacter_finrank H S p k hL hg hS htriv ϕ
  have hdet := intermediateTateEigenrepresentation_det_eq_cyclotomic_div_diamond L H₀ S₀ p k
    a₀ hu s c (hc.coprime_dvd_right hL) hpowers
  change LinearMap.det (A := k) (M := U) (ρ s) =
    algebraMap ℤ_[p] k (↑(cyclotomicCharacter (AlgebraicClosure ℚ) p s.toRingEquiv) : ℤ_[p]) /
      (Subtype.val a₀) (.inr (ZMod.unitOfCoprime c (hc.coprime_dvd_right hL))) at hdet
  have hinv : (Subtype.val a) (.inr d⁻¹) = ((Subtype.val a) (.inr d))⁻¹ :=
    primitivePacketDiamondCharacter_inv M S k hL ϕ d
  rw [heig, div_eq_mul_inv, ← hinv] at hdet
  exact hdet

variable [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]

/-- Once the primitive Tate representation is irreducible, the actual higher
level block consists of exactly one Galois-equivariant copy for each divisor
of the level ratio. Density is supplied by the Chebotarev companion. -/
theorem exists_equivariant_oldform_copies_of_primitive_irreducible_of_dense
    (hIrr : Representation.IsIrreducible ρ) (hcont : Continuous (algebraMap ℤ_[p] k)) (hdense : Dense (oldformGoodFrobenius M p S)) :
    ∃ e : W ≃ₗ[k] (Fin (M / L).divisors.card → U), ∀ s w i, e (σ s w) i = ρ s (e w i) := by
  letI : Module.Finite ℤ_[p] (TateModule p (JH L H₀)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH L p H₀).1
  letI : Module.Finite ℤ_[p] (TateModule p (JH M H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  letI : FiniteDimensional k U := inferInstance
  letI : FiniteDimensional k W := inferInstance
  letI : Representation.IsIrreducible ρ := hIrr
  have hu : Module.finrank k U = 2 := oldformLowerEigencharacter_finrank H S p k hL hg hS htriv ϕ
  have hw : Module.finrank k W = 2 * (M / L).divisors.card :=
    finrank_intermediateTateEigenspace_of_primitivePacket M H S p k hS hL hg htriv ϕ
  let b := Module.finBasisOfFinrankEq k U hu
  let c := Module.finBasis k W
  refine exists_equivariant_copies_of_quadratic_on_dense ρ σ hw b c
    (continuous_intermediateTateEigenmatrix L H₀ p k hcont S₀ a₀ b)
    (continuous_intermediateTateEigenmatrix M H p k hcont S a c)
    hdense ?_
  rintro _ ⟨q, A, s, v, hq, hqS, hqM, hqp, hA, hs, rfl⟩
  apply representation_quadratic_of_conjugate ρ σ s v
  exact oldformTate_frobeniusSatisfiesPrimitiveQuadratic H S p k hL hg hS htriv ϕ hq hqS hqM hqp A hA s hs

#print axioms oldformTate_frobeniusSatisfiesPrimitiveQuadratic
#print axioms oldformPrimitiveTate_det_eq_positiveDiamond
#print axioms exists_equivariant_oldform_copies_of_primitive_irreducible_of_dense

end
end Paper60.OggPort
