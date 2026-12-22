import CheckSpecialTateFaithful
import CheckTatePeriodLattice
import Theorems.Thm_AlgebraicCurve_Pic0_finrank_rationalTateModule_eq_two_mul_genusFF_of_charZero

/-! # Paper 60, Lemma 3.3, the fixed Tate module

The fixed-rank bound for a finite-order automorphism applies to every
nonidentity automorphism in genus at least two in characteristic zero.
Here we compare it with the Tate module of an arbitrary pointwise fixed
subgroup. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Fixed
open Paper60.OggHecke Paper60.Specialization ModularCurve AlgebraicCurve
open scoped TensorProduct

noncomputable section

variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]

/-- Every subgroup fixed pointwise has rational Tate module of dimension at
most the genus plus one. The auxiliary prime is unrestricted. -/
theorem fixed_tate_bound (hF : TauCeti.IsFunctionField K F) (hg : 2 ≤ genusFF K F)
    (σ : F ≃ₐ[K] F) (hne : σ ≠ 1) (U : AddSubgroup (Pic0 K F))
    (hfix : ∀ x ∈ U, σ • x = x) (p : ℕ) [Fact p.Prime] :
    Module.finrank ℚ_[p] (RationalTateModule p U) ≤ genusFF K F + 1 := by
  have : Finite (F ≃ₐ[K] F) := by
    rw [genusFF_eq_genus hF] at hg
    exact TauCeti.finite_algEquiv_of_two_le_genus hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed
      (fun _ => Nat.cast_injective.injOn) hg
  have hrank := finrank_fixed_tate_le p (by exact_mod_cast (Fact.out : p.Prime).ne_zero :
    (p : K) ≠ 0) hF σ hne
  have : IsCurveOver K F := by
    obtain ⟨x, ht, _⟩ := hF
    exact isCurveOver_of_isAlgClosed_of_transcendental x ht
  have : Algebra.EssFiniteType K F := hF.essFiniteType
  have : Module.Finite ℚ_[p] (RationalTateModule p (Pic0 K F)) := by
    apply Module.finite_of_finrank_pos
    rw [Pic0.finrank_rationalTateModule_eq_two_mul_genusFF_of_charZero]
    omega
  let i := PeriodTate.tateMap p U.subtype
  let j := i.baseChange ℚ_[p]
  have hi : Function.Injective i := PeriodTate.tateMap_injective _ Subtype.val_injective
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[p]) i hi
  let ρ := rationalGaloisRep p (Pic0 K F) (F ≃ₐ[K] F)
  have he (z : TateModule p U) :
      TateModule.rep p (Pic0 K F) (F ≃ₐ[K] F) σ (i z) = i z :=
    Subtype.ext (funext fun n => hfix _ ((z : ℕ → U) n).property)
  have hf (x : RationalTateModule p U) : ρ σ (j x) = j x := by
    induction x using TensorProduct.inductionOn with
    | tmul c z => simp only [j, ρ, LinearMap.baseChange_tmul, rationalGaloisRep_tmul, he]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hle : LinearMap.range j ≤ (ρ σ - 1).ker := by
    rintro _ ⟨x, rfl⟩
    exact sub_eq_zero.mpr (hf x)
  exact (LinearMap.finrank_range_of_inj hj).symm.le.trans
    ((Submodule.finrank_mono hle).trans hrank)

#print axioms fixed_tate_bound

end
end Paper60.Fixed
