import CheckArithmeticTateGenusRank
import CheckGoodReduction
import CheckSpecializationAction
import Theorems.Thm_AlgebraicCurve_Pic0_finrank_rationalTateModule_eq_two_mul_genusFF_of_charZero
import Theorems.Thm_ValuationSubring_exists_liesOverPrime_algebraicClosure_rat

/-! Section 8. Specialization of geometric automorphisms of intermediate modular curves.

The generic and special curves are represented by their respective function fields.
The action on Picard classes here is the field action. The existing arithmetic Tate
action uses its inverse, which accounts for the inverse in the kernel argument. -/

set_option autoImplicit false

namespace Paper60.Specialization

open AlgebraicCurve ModularCurve IsLocalRing Paper60.OggPort Paper60.OggHecke
open scoped TensorProduct

local notation "ℚbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Γ" => CohCarrier.GammaH N Δ
local notation "g" => Analytic.genus (gammaDelta N Δ)

/-- The genus used in the FLT specialization theorems agrees with the analytic
genus used in the individual Table 1 rows. Both compute half the Tate rank. -/
theorem genusFF_eq_analyticGenus : genusFF ℚbar Fa = g := by
  obtain ⟨x, hx, hfin⟩ := (intermediateFourierFieldGenerators N Δ).1
  have : IsCurveOver ℚbar Fa := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have : Algebra.EssFiniteType ℚbar Fa :=
    essFiniteType_of_transcendental_of_finiteDimensional hx hfin
  have h : 2 * genusFF ℚbar Fa = 2 * g :=
    (Pic0.finrank_rationalTateModule_eq_two_mul_genusFF_of_charZero ℚbar Fa 2).symm.trans
      (finrank_arithmeticJacobianTate_eq_twice_analyticGenus N Δ 2 ℚ_[2])
  omega

variable {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N)
  (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)

local notation "k" => ResidueField A
local notation "Fs" => qExpFunctionFieldC k Γ

include hℓ hA in
/-- The good fibre over the algebraically closed residue field has genus
equal to the characteristic-zero analytic genus. -/
theorem residue_genusFF_eq_analyticGenus : genusFF k Fs = g := by
  have : IsAlgClosed k := ValuationSubring.isAlgClosed_residueField A
  have : CharP k ℓ := ValuationSubring.charP_residueField_of_liesOverPrime ℓ A hA
  exact (genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd N Δ hℓ k).trans
    (genusFF_eq_analyticGenus N Δ)

include hℓ hA in
/-- Trivial action after reduction implies trivial action on the prime-to-ℓ
Tate modules, and this detects the automorphism in genus at least two. -/
theorem eq_one_of_reduction_fixed (hg : 2 ≤ g) (σ : Fa ≃ₐ[ℚbar] Fa)
    (hfix : ∀ z : JH N Δ, reductionQExpModL A Γ (σ • z) = reductionQExpModL A Γ z) :
    σ = 1 := by
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (ℓ + 1)
  have : Fact p.Prime := ⟨hpr⟩
  have hprime : ℓ.Prime := Fact.out
  have hnp : ¬ ℓ ∣ p := by
    intro hd
    exact (by omega : ℓ ≠ p) ((Nat.prime_dvd_prime_iff_eq hprime hpr).mp hd)
  let U := JH.tateEnd N Δ p (DistribSMul.toAddMonoidHom (JH N Δ) σ⁻¹)
  have hu (v : TateModule p (JH N Δ)) : U v = v := by
    apply Subtype.ext
    funext j
    let x := (v : ℕ → JH N Δ) j
    change σ⁻¹ • x = x
    have hx : p ^ j • x = 0 := by
      simpa only [natCast_zsmul] using TateModule.torsion v j
    apply OggAudit.reductionQExpModL_gammaH_injOn_nsmul_eq_zero N Δ hℓ A hA (p ^ j)
      (fun hd => hnp (hprime.dvd_of_dvd_pow hd))
    · let b := DistribSMul.toAddMonoidHom (JH N Δ) σ⁻¹
      exact (map_nsmul b (p ^ j) x).symm.trans ((congrArg b hx).trans (map_zero b))
    · exact hx
    · simpa only [smul_inv_smul] using (hfix (σ⁻¹ • x)).symm
  let ι : ℚbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply arithmeticAut_eq_one_of_fixed_tate_rank N Δ p ℚ_[p] ι _ ⊤ _ σ
  · intro v hv
    clear hv
    change U.baseChange ℚ_[p] v = v
    induction v using TensorProduct.inductionOn with
    | tmul a v => rw [LinearMap.baseChange_tmul, hu]
    | add x y hx hy => rw [map_add, hx, hy]
  · rwa [genus_complexFourierField_eq_analyticGenus]
  · rw [finrank_top, finrank_arithmeticJacobianTate_eq_twice_analyticGenus,
      genus_complexFourierField_eq_analyticGenus]
    omega

include hℓ hA in
/-- Any specialization compatible with the action on the actual Jacobian
has trivial kernel. -/
theorem injective_of_picard (hg : 2 ≤ g) (ρ : (Fa ≃ₐ[ℚbar] Fa) →* (Fs ≃ₐ[k] Fs))
    (hρ : ∀ σ (z : JH N Δ), reductionQExpModL A Γ (σ • z) = ρ σ • reductionQExpModL A Γ z) :
    Function.Injective ρ := by
  refine (injective_iff_map_eq_one ρ).mpr fun σ hσ => ?_
  apply eq_one_of_reduction_fixed N Δ hℓ A hA hg σ
  intro z
  refine (hρ σ z).trans ?_
  rw [hσ, one_smul]

/-- Section 8, good-prime injectivity. This is the actual specialization
homomorphism on automorphisms, with no extension hypothesis on the automorphisms.
Only coprimality with the level is needed. -/
theorem specialization_injective (hg : 2 ≤ g) :
    Function.Injective (specialization N Δ hℓ A hA
      (by rw [genusFF_eq_analyticGenus]; omega)) :=
  injective_of_picard N Δ hℓ A hA hg _ (specialization_pic0 N Δ hℓ A hA _)

include hℓ hA in
/-- The geometric automorphism group order divides the order on the
geometric good fibre. This version does not require an explicit enumeration. -/
theorem aut_card_dvd_residue (hg : 2 ≤ g) :
    Nat.card (Fa ≃ₐ[ℚbar] Fa) ∣ Nat.card (Fs ≃ₐ[k] Fs) :=
  Subgroup.card_dvd_of_injective _ (specialization_injective N Δ hℓ A hA hg)

include hℓ hA in
/-- An upper bound from any finite list covering the special-fibre automorphisms.
Repetitions in the list are permitted. -/
theorem aut_card_le_of_cover (hg : 2 ≤ g) {ι : Type*} [Finite ι]
    (enumerate : ι → (Fs ≃ₐ[k] Fs)) (h : Function.Surjective enumerate) :
    Nat.card (Fa ≃ₐ[ℚbar] Fa) ≤ Nat.card ι := by
  let : Finite (Fs ≃ₐ[k] Fs) := Finite.of_surjective _ h
  exact (Nat.card_le_card_of_injective _ (specialization_injective N Δ hℓ A hA hg)).trans
    (Nat.card_le_card_of_surjective _ h)

#print axioms specialization_injective
#print axioms aut_card_dvd_residue
#print axioms aut_card_le_of_cover

#print axioms genusFF_eq_analyticGenus
#print axioms residue_genusFF_eq_analyticGenus
#print axioms eq_one_of_reduction_fixed
#print axioms injective_of_picard

end Paper60.Specialization
