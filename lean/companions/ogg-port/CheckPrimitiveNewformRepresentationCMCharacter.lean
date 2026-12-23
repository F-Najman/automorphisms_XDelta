import CheckPrimitiveNewformRepresentationTwist
import CheckCyclotomicDescent
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-! # The quadratic Kronecker character on the arithmetic primitive Tate representation -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke TauCeti ModularFormClass
open scoped Topology TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

/-- Pulling a function back from the finite cyclotomic labels gives a
continuous function on the absolute Galois group. -/
theorem continuous_comp_levelCyclotomicCharacter
    (m : ℕ) [NeZero m] (κ : CyclotomicField m ℚ →ₐ[ℚ] ℚbar)
    {Y : Type*} [TopologicalSpace Y] (f : (ZMod m)ˣ → Y) :
    Continuous (fun γ : Gal => f (levelCyclotomicCharacter m κ γ)) := by
  let F := κ.fieldRange
  let : FiniteDimensional ℚ F :=
    FiniteDimensional.of_injective κ.equivFieldRange.symm.toLinearMap
      κ.equivFieldRange.symm.injective
  have hsub : F.fixingSubgroup ≤ (levelCyclotomicCharacter m κ).ker := by
    intro γ hγ
    apply levelCyclotomicCharacter_eq_one_of_fixes_root m κ γ
    exact (IntermediateField.mem_fixingSubgroup_iff F γ).mp hγ _
      ⟨levelCyclotomicRoot m, rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro γ
  have hu : ∀ᶠ τ in 𝓝 γ, γ⁻¹ * τ ∈ F.fixingSubgroup := by
    have hc : Continuous (fun τ : Gal => γ⁻¹ * τ) := continuous_const.mul continuous_id
    exact ((IntermediateField.fixingSubgroup_isOpen F).preimage hc).mem_nhds
      (by change γ⁻¹ * γ ∈ F.fixingSubgroup; rw [inv_mul_cancel]; exact F.fixingSubgroup.one_mem)
  apply (continuousAt_const (y := f (levelCyclotomicCharacter m κ γ))).congr_of_eventuallyEq
  filter_upwards [hu] with τ hτ
  have h := hsub hτ
  change levelCyclotomicCharacter m κ (γ⁻¹ * τ) = 1 at h
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  exact congrArg f h.symm

variable (k : Type) [Field k] (D : ℤ)
variable (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0)

/-- The Kronecker Dirichlet character evaluated on the finite cyclotomic
action, with unit-valued range. -/
def kroneckerGaloisCharacter (κ : CyclotomicField D.natAbs ℚ →ₐ[ℚ] ℚbar) : Gal →* kˣ :=
  let _ : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD₀⟩
  (Units.map (kroneckerChar k D hD hD₀).toMonoidHom).comp (levelCyclotomicCharacter D.natAbs κ)

variable (κ : CyclotomicField D.natAbs ℚ →ₐ[ℚ] ℚbar)

/-- The Kronecker Galois character is continuous in the Krull topology. -/
theorem continuous_kroneckerGaloisCharacter [TopologicalSpace k] :
    Continuous (fun γ : Gal => (kroneckerGaloisCharacter k D hD hD₀ κ γ : k)) := by
  let : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD₀⟩
  exact continuous_comp_levelCyclotomicCharacter D.natAbs κ
    (fun u => kroneckerChar k D hD hD₀ (u : ZMod D.natAbs))

/-- The pullback Kronecker character has order dividing two. -/
theorem kroneckerGaloisCharacter_sq (γ : Gal) :
    kroneckerGaloisCharacter k D hD hD₀ κ γ ^ 2 = 1 := by
  let : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD₀⟩
  let u := levelCyclotomicCharacter D.natAbs κ γ
  apply Units.ext
  change kroneckerChar k D hD hD₀ (u : ZMod D.natAbs) ^ 2 = 1
  rcases kroneckerChar_isQuadratic (R := k) hD hD₀ (u : ZMod D.natAbs) with h | h | h
  · exact ((u.isUnit.map (kroneckerChar k D hD hD₀)).ne_zero h).elim
  · rw [h, one_pow]
  · rw [h, neg_one_sq]

/-- At every prime away from the discriminant, the character on arithmetic
Frobenius is the Kronecker symbol. -/
theorem kroneckerGaloisCharacter_frobenius
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓD : ¬ ℓ ∣ D.natAbs)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ) (γ : Gal) (hγ : A.IsFrobeniusAt γ ℓ) :
    (kroneckerGaloisCharacter k D hD hD₀ κ γ : k) = (kroneckerSym D (ℓ : ℤ) : k) := by
  let : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD₀⟩
  let : Fact ℓ.Prime := ⟨hℓ⟩
  change kroneckerChar k D hD hD₀ (↑(levelCyclotomicCharacter D.natAbs κ γ) : ZMod D.natAbs) = _
  rw [levelCyclotomicCharacter_of_isFrobeniusAt D.natAbs κ hℓD A hA γ hγ,
    primeDiamond, ZMod.coe_unitOfCoprime]
  exact kroneckerChar_natCast hD hD₀ ℓ

/-- A negative discriminant gives a nontrivial character over a field of
characteristic zero. -/
theorem kroneckerGaloisCharacter_ne_one_of_neg [CharZero k] (hneg : D < 0) :
    kroneckerGaloisCharacter k D hD hD₀ κ ≠ 1 := by
  let : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD₀⟩
  obtain ⟨γ, hγ⟩ := levelCyclotomicCharacter_surjective D.natAbs κ (-1)
  intro h
  have hh := DFunLike.congr_fun h γ
  have he : kroneckerChar k D hD hD₀
      (↑(levelCyclotomicCharacter D.natAbs κ γ) : ZMod D.natAbs) = 1 :=
    congrArg (fun u : kˣ => (u : k)) hh
  rw [hγ, Units.val_neg, Units.val_one, kroneckerChar_neg_one,
    Int.sign_eq_neg_one_of_neg hneg, Int.cast_neg, Int.cast_one] at he
  exact one_ne_zero (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp he.symm))

/-- The good-prime trace of a specialized primitive packet has the Kronecker
self-twist at every prime where the inert coefficient vanishes. -/
theorem specializedPrimitivePrimeValues_trace_twist_of_kronecker_vanishing
    [CharZero k] (M : ℕ) (S : Set ℕ)
    {ε : DirichletCharacter ℂ M} {g : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (f : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S (dvd_refl M) ε g)).range →+* k)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) (hℓD : ¬ ℓ ∣ D.natAbs) (hℓS : ℓ ∉ S)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ) (γ : Gal) (hγ : A.IsFrobeniusAt γ ℓ)
    (hCM : kroneckerSym D (ℓ : ℤ) = -1 → qCoeff g ℓ = 0) :
    let t := (specializedPrimitivePrimeValues M S k f hℓ hℓM hℓS).1
    t = (kroneckerGaloisCharacter k D hD hD₀ κ γ : k) * t := by
  let χ := kroneckerGaloisCharacter k D hD hD₀ κ
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S (dvd_refl M) ε g)
  let t := (specializedPrimitivePrimeValues M S k f hℓ hℓM hℓS).1
  change t = (χ γ : k) * t
  have hsq : (χ γ : k) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : kˣ => (u : k)) (kroneckerGaloisCharacter_sq k D hD hD₀ κ γ)
  rcases sq_eq_one_iff.mp hsq with h | h
  · rw [h, one_mul]
  · have hfrob := kroneckerGaloisCharacter_frobenius k D hD hD₀ κ hℓ hℓD A hA γ hγ
    have hinert : kroneckerSym D (ℓ : ℤ) = -1 :=
      Int.cast_injective (by simpa only [Int.cast_neg, Int.cast_one] using hfrob.symm.trans h)
    have ht : t = 0 := by
      change f (ev.rangeRestrict (MvPolynomial.X (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩))) = 0
      rw [← map_zero f]
      apply congrArg f
      apply Subtype.ext
      change ev (MvPolynomial.X (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩)) = 0
      rw [MvPolynomial.eval₂Hom_X']
      exact hCM hinert
    rw [ht, mul_zero]

section Primitive

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime]
variable {ε : DirichletCharacter ℂ M} {g : CuspForm (CongruenceSubgroup.Gamma1 M) 2}

local notation "F" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters M H S p F
local notation "E" => fun a : I => heckeEigenspace (intermediateGoodTateOperator M H S p F) a.val
local notation "ρ" => intermediateTateEigenrepresentation M H S p F
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S (dvd_refl M) ε g)

set_option maxHeartbeats 850000 in
/-- Vanishing of the Fourier coefficients at good inert primes gives the
quadratic self-twist on the actual classically normalized primitive Tate
block, and splits it into two characters over the kernel of the Kronecker
Galois character. -/
theorem exists_character_coordinates_of_primitivePacket_kroneckerCM
    (hneg : D < 0)
    (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
    (htriv : ∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl M) ε (u : ZMod M) = 1)
    (f : (ev).range →+* F)
    (hIrr : ∀ a : I, (∀ j, a.val j = f ((ev).rangeRestrict (conjugatePrimitivePacketPolynomial M S j))) →
      (ρ a).IsIrreducible)
    (hCM : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M → kroneckerSym D (ℓ : ℤ) = -1 → qCoeff g ℓ = 0) :
    let χ := kroneckerGaloisCharacter F D hD hD₀ κ
    ∃ a : I, Module.finrank F (E a) = 2 ∧
      (∀ j, a.val j = f ((ev).rangeRestrict (conjugatePrimitivePacketPolynomial M S j))) ∧
      ∃ (e : E a ≃ₗ[F] (Fin 2 → F)) (φ : Fin 2 → χ.ker →* Fˣ),
        ∀ (γ : χ.ker) (x : E a) (i : Fin 2), e (ρ a γ x) i = (φ i γ : F) * e x i := by
  classical
  let χ := kroneckerGaloisCharacter F D hD hD₀ κ
  let B := hS.toFinset ∪ M.primeFactors ∪ D.natAbs.primeFactors ∪ {p}
  have hgood (ℓ : ℕ) (hℓ : ℓ.Prime) (hB : ℓ ∉ B) :
      ¬ ℓ ∣ M ∧ ¬ ℓ ∣ D.natAbs ∧ ℓ ∉ S ∧ ℓ ≠ p := by
    simp only [B, Finset.mem_union, Finset.mem_singleton] at hB
    refine ⟨fun h => hB (Or.inl (Or.inl (Or.inr (Nat.mem_primeFactors.mpr ⟨hℓ, h, NeZero.ne M⟩)))),
      fun h => hB (Or.inl (Or.inr (Nat.mem_primeFactors.mpr ⟨hℓ, h, Int.natAbs_ne_zero.mpr hD₀⟩))),
      fun h => hB (Or.inl (Or.inl (Or.inl (hS.mem_toFinset.mpr h)))), fun h => hB (Or.inr h)⟩
  refine exists_character_coordinates_of_primitivePacket_quadraticSelfTwist
    M H S p hg hS htriv f hIrr χ
    (continuous_kroneckerGaloisCharacter F D hD hD₀ κ)
    (kroneckerGaloisCharacter_ne_one_of_neg F D hD hD₀ κ hneg)
    (kroneckerGaloisCharacter_sq F D hD hD₀ κ) B
    (fun ℓ hℓ hB => ⟨(hgood ℓ hℓ hB).1, (hgood ℓ hℓ hB).2.2⟩) ?_
  intro ℓ hℓ hB A hA γ hγ
  obtain ⟨hℓM, hℓD, hℓS, _⟩ := hgood ℓ hℓ hB
  exact specializedPrimitivePrimeValues_trace_twist_of_kronecker_vanishing
    F D hD hD₀ κ M S f hℓ hℓM hℓD hℓS A hA γ hγ (hCM ℓ hℓ hℓM)

end Primitive

#print axioms continuous_comp_levelCyclotomicCharacter
#print axioms kroneckerGaloisCharacter
#print axioms continuous_kroneckerGaloisCharacter
#print axioms kroneckerGaloisCharacter_sq
#print axioms kroneckerGaloisCharacter_frobenius
#print axioms kroneckerGaloisCharacter_ne_one_of_neg
#print axioms specializedPrimitivePrimeValues_trace_twist_of_kronecker_vanishing
#print axioms exists_character_coordinates_of_primitivePacket_kroneckerCM

end

end Paper60.OggPort
