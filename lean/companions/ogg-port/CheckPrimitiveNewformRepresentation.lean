import CheckPrimitiveNewformRepresentationPairing
import CheckNewformQuotient
import CheckQuadraticSimilitude

/-! # Characteristic polynomials of arithmetic newform blocks -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Polynomial
open scoped TensorProduct

noncomputable section

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "V" => TateModule p (JH M H)
local notation "W" => k ⊗[ℤ_[p]] V
local notation "T" => intermediateGoodTateOperator M H S p k
local notation "ρ" => intermediateTateRepresentation M H p k
local notation "I" => IntermediateTateEigencharacters M H S p k

local instance : Module.Finite ℤ_[p] V :=
  (moduleFinite_and_free_padicInt_tateModule_jH M p H).1

local instance (a : I) : AddCommGroup (heckeEigenspace T a.val) :=
  Submodule.addCommGroup _

local instance (a : I) : Module.Free k (heckeEigenspace T a.val) :=
  Module.Free.of_divisionRing k (heckeEigenspace T a.val)

local instance (a : I) : Module.Finite k (heckeEigenspace T a.val) :=
  Module.Finite.of_injective (heckeEigenspace T a.val).subtype Subtype.val_injective

omit [NeZero M] [CharZero k] [IsAlgClosed k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] in
private theorem eq_bot_of_zero_pairing
    (a : I) (B : LinearMap.BilinForm k (heckeEigenspace T a.val)) (hB : B.SeparatingLeft)
    (hzero : ∀ x y, B x y = 0) : heckeEigenspace T a.val = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  exact congrArg Subtype.val (hB ⟨x, hx⟩ (hzero ⟨x, hx⟩))

private theorem frobeniusPairing_normalized
    (a : I) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : Gal) (hσ : A.IsFrobeniusAt σ ℓ) :
    let E := heckeEigenspace T a.val
    let F := intermediateTateEigenrepresentation M H S p k a σ
    let d := a.val (.inr (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))
    ∃ B : LinearMap.BilinForm k E, B.SeparatingLeft ∧ d ≠ 0 ∧
      ∀ x y, B (F x) (F y) = ((ℓ : k) / d) * B x y := by
  let E := heckeEigenspace T a.val
  let F : Module.End k E := intermediateTateEigenrepresentation M H S p k a σ
  let d := a.val (.inr (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))
  obtain ⟨B, _, hN, hB, _⟩ := exists_intermediateTateEigenrepresentation_frobeniusPairing M H S p k a
  have hpair : ∀ x y, d * B (F x) (F y) = (ℓ : k) * B x y := hB ℓ hℓ hℓM hℓp A hA σ hσ
  have hℓ₀ : (ℓ : k) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hd : d ≠ 0 := by
    intro hz
    refine a.property (eq_bot_of_zero_pairing M H S p k a B hN.1 fun x y => ?_)
    have h := hpair x y
    rw [hz, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hℓ₀
  have hsim : ∀ x y, B (F x) (F y) = ((ℓ : k) / d) * B x y := by
    intro x y
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hd).mpr ((mul_comm _ _).trans (hpair x y))
  exact ⟨B, hN.1, hd, hsim⟩

/-- The arithmetic Frobenius action on each Tate block is annihilated by
the quadratic with Hecke and residue-characteristic coefficients divided
by the native diamond eigenvalue. -/
theorem intermediateTateEigenrepresentation_aeval_frobenius
    (a : I) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : Gal) (hσ : A.IsFrobeniusAt σ ℓ) :
    let E := heckeEigenspace T a.val
    let F := intermediateTateEigenrepresentation M H S p k a σ
    let d := a.val (.inr (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))
    let t := a.val (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩)
    aeval (A := Module.End k E) F (X ^ 2 - C (t / d) * X + C ((ℓ : k) / d) : k[X]) = 0 := by
  let E := heckeEigenspace T a.val
  let F : Module.End k E := intermediateTateEigenrepresentation M H S p k a σ
  let d := a.val (.inr (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))
  let t := a.val (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩)
  obtain ⟨_, _, hd, _⟩ := frobeniusPairing_normalized M H S p k a hℓ hℓM hℓp A hA σ hσ
  apply LinearMap.ext
  intro x
  have hx : d • F (F x) - t • F x + ℓ • x = 0 :=
    intermediateTateEigenrepresentation_frobeniusQuadratic M H S p k a hℓ hℓS hℓM hℓp A hA σ hσ x
  rw [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, pow_two]
  change F (F x) - (t / d) • F x + ((ℓ : k) / d) • x = 0
  have h := congrArg (fun y : E => d⁻¹ • y) hx
  have hd' : d ≠ 0 := hd
  simp only [smul_sub, smul_add, ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_zero] at h
  rw [inv_mul_cancel₀ hd', one_smul] at h
  simpa only [div_eq_mul_inv, mul_comm d⁻¹] using h

set_option maxHeartbeats 600000 in
/-- The arithmetic Frobenius polynomial on a block of dimension `2 * m`.
Both coefficients are divided by the native diamond eigenvalue. -/
theorem intermediateTateEigenrepresentation_charpoly_frobenius
    (a : I) (m : ℕ) (hdim : Module.finrank k (heckeEigenspace T a.val) = 2 * m)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : Gal) (hσ : A.IsFrobeniusAt σ ℓ) :
    let F := intermediateTateEigenrepresentation M H S p k a σ
    let d := a.val (.inr (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))
    let t := a.val (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩)
    LinearMap.charpoly (R := k) (M := heckeEigenspace T a.val) F = (X ^ 2 - C (t / d) * X + C ((ℓ : k) / d)) ^ m := by
  let E := heckeEigenspace T a.val
  let F : Module.End k E := intermediateTateEigenrepresentation M H S p k a σ
  let d := a.val (.inr (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))
  let t := a.val (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩)
  obtain ⟨B, hB, hd, hsim⟩ := frobeniusPairing_normalized M H S p k a hℓ hℓM hℓp A hA σ hσ
  have hℓ₀ : (ℓ : k) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hQ := intermediateTateEigenrepresentation_aeval_frobenius M H S p k a hℓ hℓS hℓM hℓp A hA σ hσ
  exact charpoly_eq_quadratic_pow_of_similitude F B (t / d) ((ℓ : k) / d) m
    (div_ne_zero hℓ₀ hd) hdim hsim hB hQ

/-- In rank two the global determinant is the (p)-adic cyclotomic character
divided by the native diamond at the finite cyclotomic label. -/
theorem intermediateTateEigenrepresentation_det_eq_cyclotomic_div_diamond
    (a : I) (hdim : Module.finrank k (heckeEigenspace T a.val) = 2)
    (γ : Gal) (c : ℕ) (hc : c.Coprime M)
    (hγ : ∀ ζ : AlgebraicClosure ℚ, ζ ^ M = 1 → γ ζ = ζ ^ c) :
    let F := intermediateTateEigenrepresentation M H S p k a γ
    let d := a.val (.inr (ZMod.unitOfCoprime c hc))
    LinearMap.det (A := k) (M := heckeEigenspace T a.val) F =
      algebraMap ℤ_[p] k (↑(cyclotomicCharacter (AlgebraicClosure ℚ) p γ.toRingEquiv) : ℤ_[p]) / d := by
  let E := heckeEigenspace T a.val
  let F : Module.End k E := intermediateTateEigenrepresentation M H S p k a γ
  let d := a.val (.inr (ZMod.unitOfCoprime c hc))
  let z := algebraMap ℤ_[p] k (↑(cyclotomicCharacter (AlgebraicClosure ℚ) p γ.toRingEquiv) : ℤ_[p])
  obtain ⟨B, hAlt, hN, _, hB⟩ :=
    exists_intermediateTateEigenrepresentation_frobeniusPairing M H S p k a
  have hpair : ∀ x y, d * B (F x) (F y) = z * B x y := hB γ c hc hγ
  have hz : z ≠ 0 :=
    ((cyclotomicCharacter (AlgebraicClosure ℚ) p γ.toRingEquiv).isUnit.map (algebraMap ℤ_[p] k)).ne_zero
  have hd : d ≠ 0 := by
    intro hd
    refine a.property (eq_bot_of_zero_pairing M H S p k a B hN.1 fun x y => ?_)
    have h := hpair x y
    rw [hd, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hz
  have hsim : ∀ x y, B (F x) (F y) = z / d * B x y := by
    intro x y
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hd).mpr ((mul_comm _ _).trans (hpair x y))
  exact det_eq_of_rankTwo_alternating_similitude F B (z / d) hdim hAlt hN.1 hsim

variable {L : ℕ} (hL : L ∣ M) {ε : DirichletCharacter ℂ L}
variable {g : CuspForm (CongruenceSubgroup.Gamma1 L) 2}
variable (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
variable (htriv : ∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1)

local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)

set_option maxHeartbeats 600000 in
/-- Frobenius on the actual oldform block cut out by a specialized primitive
packet. The exponent is the number of divisors of the level ratio. -/
theorem intermediateTateEigenrepresentation_charpoly_frobenius_of_primitivePacket
    (f : (ev).range →+* k)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : Gal) (hσ : A.IsFrobeniusAt σ ℓ) :
    let a := intermediateTateEigencharacter_of_primitivePacket M H S p k hS hL hg htriv f
    let F := intermediateTateEigenrepresentation M H S p k a σ
    let d := a.val (.inr (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)))
    let t := a.val (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩)
    LinearMap.charpoly (R := k) (M := heckeEigenspace T a.val) F = (X ^ 2 - C (t / d) * X + C ((ℓ : k) / d)) ^ (M / L).divisors.card := by
  let a := intermediateTateEigencharacter_of_primitivePacket M H S p k hS hL hg htriv f
  have hdim : Module.finrank k (heckeEigenspace T a.val) = 2 * (M / L).divisors.card :=
    finrank_intermediateTateEigenspace_of_primitivePacket M H S p k hS hL hg htriv f
  exact intermediateTateEigenrepresentation_charpoly_frobenius M H S p k a
    (M / L).divisors.card hdim hℓ hℓS hℓM hℓp A hA σ hσ


omit [NeZero M] [Fact p.Prime] [CharZero k] [IsAlgClosed k]
    [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] in
/-- The good diamond values of a specialized primitive packet form a character
of the units modulo the ambient level. -/
def primitivePacketDiamondCharacter (f : (ev).range →+* k) : (ZMod M)ˣ →* k where
  toFun d := f ((ev).rangeRestrict (MvPolynomial.X (.inr d)))
  map_one' := by
    rw [← map_one f]
    apply congrArg f
    apply Subtype.ext
    change (ev) (MvPolynomial.X (.inr 1)) = 1
    rw [MvPolynomial.eval₂Hom_X']
    exact map_one (DirichletCharacter.changeLevel hL ε)
  map_mul' d e := by
    rw [← map_mul f]
    apply congrArg f
    apply Subtype.ext
    change (ev) (MvPolynomial.X (.inr (d * e))) =
      (ev) (MvPolynomial.X (.inr d)) * (ev) (MvPolynomial.X (.inr e))
    simp only [MvPolynomial.eval₂Hom_X', primitivePacket, Units.val_mul, map_mul]

omit [NeZero M] [Fact p.Prime] [CharZero k] [IsAlgClosed k] [Algebra ℤ_[p] k] [Algebra ℚ_[p] k]
    [IsScalarTower ℤ_[p] ℚ_[p] k] in
theorem primitivePacketDiamondCharacter_inv (f : (ev).range →+* k) (d : (ZMod M)ˣ) :
    primitivePacketDiamondCharacter M S k hL f d⁻¹ =
      (primitivePacketDiamondCharacter M S k hL f d)⁻¹ := by
  let χ := primitivePacketDiamondCharacter M S k hL f
  have h : χ d⁻¹ * χ d = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact inv_eq_of_mul_eq_one_left h |>.symm

set_option maxHeartbeats 600000 in
/-- The same polynomial written using the positive geometric diamond label.
The normalized Hecke coefficient is the native Hecke eigenvalue multiplied
by the eigenvalue at the inverse native diamond. -/
theorem intermediateTateEigenrepresentation_charpoly_frobenius_inverseDiamond
    (f : (ev).range →+* k)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) (hℓM : ¬ ℓ ∣ M) (hℓp : ℓ ≠ p)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (γ : Gal) (hγ : A.IsFrobeniusAt γ ℓ) :
    let a := intermediateTateEigencharacter_of_primitivePacket M H S p k hS hL hg htriv f
    let F := intermediateTateEigenrepresentation M H S p k a γ
    let u := ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)
    let d := a.val (.inr u⁻¹)
    let t := a.val (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩)
    LinearMap.charpoly (R := k) (M := heckeEigenspace T a.val) F =
      (X ^ 2 - C (t * d) * X + C ((ℓ : k) * d)) ^ (M / L).divisors.card := by
  let a := intermediateTateEigencharacter_of_primitivePacket M H S p k hS hL hg htriv f
  let F := intermediateTateEigenrepresentation M H S p k a γ
  let u := ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)
  let t := a.val (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩)
  have hu : a.val (.inr u⁻¹) = (a.val (.inr u))⁻¹ :=
    primitivePacketDiamondCharacter_inv M S k hL f u
  change LinearMap.charpoly (R := k) (M := heckeEigenspace T a.val) F =
    (X ^ 2 - C (t * a.val (.inr u⁻¹)) * X + C ((ℓ : k) * a.val (.inr u⁻¹))) ^
      (M / L).divisors.card
  simpa only [hu, ← div_eq_mul_inv] using
    intermediateTateEigenrepresentation_charpoly_frobenius_of_primitivePacket M H S p k hL hg hS htriv
      f hℓ hℓS hℓM hℓp A hA γ hγ

#print axioms primitivePacketDiamondCharacter
#print axioms primitivePacketDiamondCharacter_inv
#print axioms intermediateTateEigenrepresentation_det_eq_cyclotomic_div_diamond
#print axioms intermediateTateEigenrepresentation_charpoly_frobenius_inverseDiamond
#print axioms intermediateTateEigenrepresentation_aeval_frobenius
#print axioms intermediateTateEigenrepresentation_charpoly_frobenius
#print axioms intermediateTateEigenrepresentation_charpoly_frobenius_of_primitivePacket

end

end Paper60.OggPort
