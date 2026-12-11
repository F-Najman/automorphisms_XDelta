import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option autoImplicit false

namespace Paper60.OggPort

open scoped IntermediateField

/-- Only finitely many rational primes represent any prescribed nonzero square
class in a number field. -/
theorem finite_primes_isSquare_mul (K : Type*) [Field K] [NumberField K] {b : K} (hb : b ≠ 0) :
    {ℓ : ℕ | ℓ.Prime ∧ IsSquare (b * (ℓ : K))}.Finite := by
  classical
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) b) zero_lt_two
  let L := IntermediateField.adjoin K ({r} : Set (AlgebraicClosure K))
  let : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral (R := K) x
  let : FiniteDimensional ℚ L := Module.Finite.trans K L
  let u : L := ⟨r, IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  have hu : u ^ 2 = algebraMap K L b := Subtype.ext hr
  have hb' : algebraMap K L b ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hb
  let I := {ℓ : ℕ // ℓ.Prime ∧ IsSquare (b * (ℓ : K))}
  let w (i : I) := i.property.2.choose
  have hw (i : I) : b * (i.val : K) = w i ^ 2 := by
    simpa [w, pow_two] using i.property.2.choose_spec
  let root (i : I) : L := algebraMap K L (w i) / u
  refine TauCeti.Multiquadratic.finite_of_forall_not_isSquare_prod (K := ℚ)
    (d := fun i : I => (i.val : ℚ)) (root := root) ?_
    (TauCeti.Multiquadratic.not_isSquare_prod_primes_of_injective Subtype.val
      (fun i : I => i.property.1) Subtype.val_injective)
  intro i
  simp only [root, div_pow, ← map_pow, ← hw, map_mul, map_natCast, hu]
  rw [mul_div_cancel_left₀ _ hb']


/-- If the quantities `a²/(dℓ)` belong to a finite set and the factors
`d` take finitely many nonzero values, only finitely many of the prime
indices can have a nonzero coefficient `a`. -/
theorem finite_nonzero_prime_coefficients_of_finite_ratios
    (K : Type*) [Field K] [NumberField K] (P : Set ℕ) (a d : ℕ → K)
    (hprime : ∀ ℓ ∈ P, ℓ.Prime) (hd : ∀ ℓ ∈ P, d ℓ ≠ 0)
    (D B : Set K) (hD : D.Finite) (hB : B.Finite) (hdmem : ∀ ℓ ∈ P, d ℓ ∈ D)
    (hbmem : ∀ ℓ ∈ P, a ℓ ^ 2 / (d ℓ * (ℓ : K)) ∈ B) :
    {ℓ ∈ P | a ℓ ≠ 0}.Finite := by
  classical
  let C := (fun z : K × K => z.1 * z.2) '' (B ×ˢ D)
  have hC : (C \ {0}).Finite := ((hB.prod hD).image _).subset Set.sdiff_subset
  have hf := hC.biUnion (t := fun b => {ℓ : ℕ | ℓ.Prime ∧ IsSquare (b * (ℓ : K))})
    (fun b hb => finite_primes_isSquare_mul K (b := b) hb.2)
  apply hf.subset
  rintro ℓ ⟨hℓ, ha⟩
  let t := a ℓ ^ 2 / (d ℓ * (ℓ : K))
  have hl : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr (hprime ℓ hℓ).ne_zero
  have ht : t ≠ 0 := div_ne_zero (pow_ne_zero _ ha) (mul_ne_zero (hd ℓ hℓ) hl)
  have htD : t * d ℓ ∈ C := ⟨(t, d ℓ), ⟨hbmem ℓ hℓ, hdmem ℓ hℓ⟩, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨t * d ℓ, ⟨htD, mul_ne_zero ht (hd ℓ hℓ)⟩, hprime ℓ hℓ, a ℓ, ?_⟩
  change a ℓ ^ 2 / (d ℓ * (ℓ : K)) * d ℓ * (ℓ : K) = a ℓ * a ℓ
  rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (hd ℓ hℓ) hl), pow_two]

#print axioms finite_primes_isSquare_mul
#print axioms finite_nonzero_prime_coefficients_of_finite_ratios

end Paper60.OggPort
