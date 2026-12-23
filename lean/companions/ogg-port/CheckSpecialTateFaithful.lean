import CheckSpecialFinite
import Theorems.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero
import Theorems.Thm_ModularCurve_abelJacobiCard_genusFF_qExpFunctionFieldC
import Theorems.Thm_AlgebraicCurve_Pic0_exists_injective_linearMap_rationalTateModule_fixedField_range_eq_iInf_ker_and_comp_eq
import Theorems.Thm_TateModule_finrank_le_of_forall_proj_mem_of_card_le_pow
import Theorems.Thm_TateModule_finite_free_finrank_eq_of_natCard_torsionBy_pow_eq

/-! Section 8. The invariant rational Tate module is the rational Tate
module of the quotient curve. The prime-to-characteristic torsion bound
on that curve and Riemann–Hurwitz bound the fixed rank by genus plus one,
including for wildly ramified quotients. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.Specialization

open AlgebraicCurve ModularCurve

section Curve

variable {K F : Type} [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]

/-- The torsion estimate on a general curve suffices for the upper bound. -/
theorem finrank_tate_le [IsAlgClosed K] (hp : (p : K) ≠ 0) (hF : TauCeti.IsFunctionField K F) :
    Module.finrank ℚ_[p] (RationalTateModule p (Pic0 K F)) ≤ 2 * genusFF K F := by
  have : IsCurveOver K F := by
    obtain ⟨x, ht, _⟩ := hF
    exact isCurveOver_of_isAlgClosed_of_transcendental x ht
  have hc (n : ℕ) := Pic0.finite_and_card_torsion_le_of_natCast_ne_zero K F hF (p ^ n)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (by rw [Nat.cast_pow]; exact pow_ne_zero _ hp)
  classical
  let S (n : ℕ) : Set (Pic0 K F) := {c | p ^ n • c = 0}
  have hS (n : ℕ) : (S n).Finite := (hc n).1
  let B (n : ℕ) := (hS n).toFinset
  rw [← finrank_top]
  refine TateModule.finrank_le_of_forall_proj_mem_of_card_le_pow p _ _ _ B ?_ ?_
  · intro n
    change (hS n).toFinset.card ≤ _
    rw [← Set.ncard_eq_toFinset_card _ (hS n), ← Nat.card_coe_set_eq, pow_mul]
    exact (hc n).2
  · intro x _ n
    rw [Set.Finite.mem_toFinset]
    change p ^ n • TateModule.proj p (Pic0 K F) n x = 0
    simpa only [natCast_zsmul] using TateModule.torsionBy_proj n x

/-- The expected prime-power torsion count gives the rank of the rational
Tate module over the original coefficient field. -/
theorem finrank_tate_of_abelJacobiCard (he : AbelJacobiCard K F p (genusFF K F)) :
    Module.Finite ℚ_[p] (RationalTateModule p (Pic0 K F)) ∧
      Module.finrank ℚ_[p] (RationalTateModule p (Pic0 K F)) = 2 * genusFF K F := by
  obtain ⟨hfin, _, _, hr⟩ := TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq p
    (Pic0 K F) (2 * genusFF K F) (fun n => by
      rw [← pow_mul, Nat.mul_comm n]
      exact he n)
  exact ⟨inferInstance, hr⟩

variable [IsAlgClosed K]

local notation "J" => Pic0 K F
local notation "G" => F ≃ₐ[K] F
local notation "V" => RationalTateModule p J
local notation "ρ" => rationalGaloisRep p J (G)

/-- The dimension of a fixed subspace for a nonidentity finite-order
automorphism is at most the genus plus one. -/
theorem finrank_fixed_tate_le (hp : (p : K) ≠ 0) (hF : TauCeti.IsFunctionField K F)
    (σ : G) [Finite (Subgroup.zpowers σ)] (hne : σ ≠ 1) :
    Module.finrank ℚ_[p] (ρ σ - 1).ker ≤ genusFF K F + 1 := by
  let H := Subgroup.zpowers σ
  let E := IntermediateField.fixedField H
  have hE : TauCeti.IsFunctionField K E := hF.fixedField H
  have : IsCurveOver K F := by
    obtain ⟨x, ht, _⟩ := hF
    exact isCurveOver_of_isAlgClosed_of_transcendental x ht
  have : IsCurveOver K E := by
    obtain ⟨x, ht, _⟩ := hE
    exact isCurveOver_of_isAlgClosed_of_transcendental x ht
  obtain ⟨Φ, hi, he, _⟩ :=
    Pic0.exists_injective_linearMap_rationalTateModule_fixedField_range_eq_iInf_ker_and_comp_eq H p
  have hle : (ρ σ - 1).ker ≤ LinearMap.range Φ := by
    rw [he]
    intro x hx
    have hσ : ρ σ x = x := sub_eq_zero.mp hx
    let T : Subgroup (G) :=
      { carrier := {τ | ρ τ x = x}
        one_mem' := by simp
        mul_mem' := fun {τ υ} hτ hυ => by
          change ρ τ x = x at hτ
          change ρ υ x = x at hυ
          change ρ (τ * υ) x = x
          rw [map_mul, mul_apply_eq_comp, hυ, hτ]
        inv_mem' := fun {τ} hτ => by
          change ρ τ x = x at hτ
          change ρ τ⁻¹ x = x
          calc
            _ = ρ τ⁻¹ (ρ τ x) := congrArg (ρ τ⁻¹) hτ.symm
            _ = x := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl }
    have hHT : H ≤ T := Subgroup.zpowers_le.mpr hσ
    rw [Submodule.mem_iInf]
    intro τ
    exact sub_eq_zero.mpr (hHT τ.2)
  have hc : 2 ≤ Nat.card H := by
    have : Nontrivial H := ⟨⟨⟨σ, Subgroup.mem_zpowers σ⟩, 1, fun h => hne (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr this
  have hgen : 2 * genusFF K E ≤ genusFF K F + 1 := by
    rw [genusFF_eq_genus hF, genusFF_eq_genus hE]
    exact twice_genus_fixedField_le hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed H hc
  have heq : (ρ σ - 1).ker = LinearMap.range Φ := le_antisymm hle (by
    rw [he]
    exact iInf_le _ (⟨σ, Subgroup.mem_zpowers σ⟩ : H))
  rw [heq, ← (LinearEquiv.ofInjective Φ hi).finrank_eq]
  exact (finrank_tate_le p hp hE).trans hgen

/-- Faithfulness on a curve with the expected prime-power torsion count. -/
theorem tate_faithful_of_abelJacobiCard [Finite (G)] (hp : (p : K) ≠ 0)
    (hF : TauCeti.IsFunctionField K F) (hg : 2 ≤ genusFF K F)
    (hc : AbelJacobiCard K F p (genusFF K F)) :
    Function.Injective ρ := by
  refine (injective_iff_map_eq_one ρ).mpr fun σ hσ => ?_
  by_contra hne
  have he := finrank_fixed_tate_le p hp hF σ hne
  rw [hσ, sub_self, LinearMap.ker_zero, finrank_top, (finrank_tate_of_abelJacobiCard p hc).2] at he
  omega

end Curve

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
  (K : Type) [Field K] [IsAlgClosed K] [CharP K ℓ] (p : ℕ) [Fact p.Prime] (hp : (p : K) ≠ 0)

local notation "Γ" => CohCarrier.GammaH N Δ
local notation "X" => qExpFunctionFieldC K Γ

include hℓ hg hp in
/-- The actual prime-to-characteristic rational Tate representation on the
geometric special fibre is faithful. -/
theorem special_tate_faithful [Finite (X ≃ₐ[K] X)] :
    Function.Injective (rationalGaloisRep p (Pic0 K X) (X ≃ₐ[K] X)) := by
  have : (Γ).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_GammaH N Δ)
  obtain ⟨x, _, ht, hf⟩ := exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
    K _ (translation_mem_GammaH N Δ)
  have hF : TauCeti.IsFunctionField K X := ⟨x, ht, hf⟩
  apply tate_faithful_of_abelJacobiCard p hp hF
  · change 2 ≤ genusFF K (xHFunctionFieldC K N Δ)
    rwa [genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd N Δ hℓ K,
      genusFF_eq_analyticGenus]
  · exact abelJacobiCard_genusFF_qExpFunctionFieldC K Γ hF p hp

include hℓ hg hp in
/-- At sufficiently large good primes, the Weierstrass-gap argument
discharges the finiteness hypothesis. -/
theorem special_tate_faithful_of_large (hlarge : 2 * Analytic.genus (gammaDelta N Δ) ≤ ℓ) :
    Function.Injective (rationalGaloisRep p (Pic0 K X) (X ≃ₐ[K] X)) := by
  have : Finite (X ≃ₐ[K] X) := finite_special_aut N Δ hℓ hg hlarge K
  exact special_tate_faithful N Δ hℓ hg K p hp

#print axioms finrank_tate_le
#print axioms finrank_tate_of_abelJacobiCard
#print axioms finrank_fixed_tate_le
#print axioms tate_faithful_of_abelJacobiCard
#print axioms special_tate_faithful
#print axioms special_tate_faithful_of_large

end Paper60.Specialization
