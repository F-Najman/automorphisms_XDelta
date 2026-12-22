import CheckSpecialFinite
import Theorems.Thm_AlgebraicCurve_Pic0_exists_injective_linearMap_rationalTateModule_fixedField_range_eq_iInf_ker_and_comp_eq
import Theorems.Thm_AlgebraicCurve_Pic0_finrank_rationalTateModule_eq_two_mul_genusFF_of_charZero
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz

/-! The fixed Tate subspace determines a finite subgroup whose quotient has genus at least two. -/

set_option autoImplicit false

namespace Paper60.Forget.Rigidity

open AlgebraicCurve ModularCurve

variable {k F : Type} [Field k] [Field F] [Algebra k F]

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "G" => F ≃ₐ[k] F
local notation "V" => RationalTateModule ℓ (Pic0 k F)
local notation "ρ" => rationalGaloisRep ℓ (Pic0 k F) (G)

/-- The subspace fixed pointwise by a subgroup of the automorphism group. -/
noncomputable def fixedTateSubmodule (H : Subgroup G) : Submodule ℚ_[ℓ] (V) :=
  ⨅ g : H, LinearMap.ker (ρ (g : G) - 1)

@[simp] theorem mem_fixedTateSubmodule (H : Subgroup G) (x : V) :
    x ∈ fixedTateSubmodule ℓ H ↔ ∀ g ∈ H, ρ g x = x := by
  simp only [fixedTateSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    one_apply_eq_self, sub_eq_zero, Subtype.forall]

variable [IsAlgClosed k] [CharZero k]

/-- The dimension of a fixed Tate subspace is twice the genus of the fixed field. -/
theorem finrank_fixedTateSubmodule
    (hF : TauCeti.IsFunctionField k F) (H : Subgroup G) [Finite H] :
    Module.finrank ℚ_[ℓ] (fixedTateSubmodule ℓ H) =
      2 * genusFF k (IntermediateField.fixedField H) := by
  let E := IntermediateField.fixedField H
  have hE : TauCeti.IsFunctionField k E := hF.fixedField H
  have : IsCurveOver k F := by
    obtain ⟨t, ht, _⟩ := hF
    exact isCurveOver_of_isAlgClosed_of_transcendental t ht
  have : IsCurveOver k E := by
    obtain ⟨t, ht, _⟩ := hE
    exact isCurveOver_of_isAlgClosed_of_transcendental t ht
  have : Algebra.EssFiniteType k E := hE.essFiniteType
  obtain ⟨Φ, hi, hΦ, _⟩ :=
    Pic0.exists_injective_linearMap_rationalTateModule_fixedField_range_eq_iInf_ker_and_comp_eq H ℓ
  change LinearMap.range Φ = fixedTateSubmodule ℓ H at hΦ
  rw [← hΦ, ← (LinearEquiv.ofInjective Φ hi).finrank_eq]
  exact Pic0.finrank_rationalTateModule_eq_two_mul_genusFF_of_charZero k E ℓ

/-- Riemann–Hurwitz forces equality of nested fixed fields with the same genus at least two. -/
private theorem subgroup_eq_of_le_of_genusFF_fixedField_eq
    (hF : TauCeti.IsFunctionField k F) (H J : Subgroup G) [Finite H] [Finite J]
    (hle : H ≤ J) (hg : 2 ≤ genusFF k (IntermediateField.fixedField H))
    (heq : genusFF k (IntermediateField.fixedField H) =
      genusFF k (IntermediateField.fixedField J)) : H = J := by
  let E := IntermediateField.fixedField J
  let L := IntermediateField.fixedField H
  have hEL : E ≤ L := IntermediateField.fixedField_le hle
  let f : E →ₐ[k] L := IntermediateField.inclusion hEL
  let : Algebra E L := f.toRingHom.toAlgebra
  have : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq f.commutes
  have : IsScalarTower E L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite E L := Module.Finite.left E L F
  have : CharZero E := charZero_of_injective_ringHom (algebraMap k E).injective
  have hE : TauCeti.IsFunctionField k E := hF.fixedField J
  have hL : TauCeti.IsFunctionField k L := hF.fixedField H
  change 2 ≤ genusFF k L at hg
  change genusFF k L = genusFF k E at heq
  rw [Specialization.genusFF_eq_genus hL] at hg
  rw [Specialization.genusFF_eq_genus hL, Specialization.genusFF_eq_genus hE] at heq
  have hHurwitz := TauCeti.hurwitz_genus_formula hE hL
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  rw [Module.finrank_self, Nat.cast_one, one_mul, one_mul, ← heq] at hHurwitz
  have hdiff := TauCeti.Divisor.degree_different_nonneg k L hE
  have hd : Module.finrank E L = 1 := by
    by_contra hne
    have hfpos : 0 < Module.finrank E L := Module.finrank_pos
    have hdeg : (1 : ℤ) < Module.finrank E L := by
      exact_mod_cast (show 1 < Module.finrank E L by omega)
    have hgen : (0 : ℤ) < 2 * (TauCeti.genus k L : ℤ) - 2 := by omega
    have hm := mul_pos (sub_pos.mpr hdeg) hgen
    nlinarith only [hHurwitz, hdiff, hm]
  have : Module.Free E L := Module.Free.of_divisionRing E L
  have hsurj := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd).2
  have he : E = L := by
    refine le_antisymm hEL fun x hx => ?_
    obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
    have hxy : (y : F) = x := congrArg Subtype.val hy
    exact hxy ▸ y.property
  have := congrArg IntermediateField.fixingSubgroup he
  rw [IntermediateField.fixingSubgroup_fixedField_of_finite J,
    IntermediateField.fixingSubgroup_fixedField_of_finite H] at this
  exact this.symm

/-- If the quotient by `H` has genus at least two, only elements of `H` fix its
invariant Tate subspace pointwise. -/
theorem mem_of_fixes_fixedTateSubmodule [Finite G]
    (hF : TauCeti.IsFunctionField k F) (H : Subgroup G)
    (hg : 2 ≤ genusFF k (IntermediateField.fixedField H))
    (a : G) (ha : ∀ x : V, (∀ g ∈ H, ρ g x = x) → ρ a x = x) :
    a ∈ H := by
  let J : Subgroup G :=
    { carrier := {g | ∀ x ∈ fixedTateSubmodule ℓ H, ρ g x = x}
      one_mem' := by simp
      mul_mem' := fun {g g'} hg hg' x hx => by
        rw [map_mul, mul_apply_eq_comp, hg' x hx, hg x hx]
      inv_mem' := fun {g} hg x hx => by
        calc
          _ = ρ g⁻¹ (ρ g x) := congrArg (ρ g⁻¹) (hg x hx).symm
          _ = x := by
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
            rfl }
  have hHJ : H ≤ J := fun g hg x hx => (mem_fixedTateSubmodule ℓ H x).mp hx g hg
  have hV : fixedTateSubmodule ℓ H = fixedTateSubmodule ℓ J := by
    ext x
    simp only [mem_fixedTateSubmodule]
    exact ⟨fun hx g hg => hg x ((mem_fixedTateSubmodule ℓ H x).mpr hx),
      fun hx g hg => hx g (hHJ hg)⟩
  have hrH := finrank_fixedTateSubmodule ℓ hF H
  have hrJ := finrank_fixedTateSubmodule ℓ hF J
  rw [hV, hrJ] at hrH
  have he : H = J := subgroup_eq_of_le_of_genusFF_fixedField_eq hF H J hHJ hg (by omega)
  rw [he]
  exact fun x hx => ha x ((mem_fixedTateSubmodule ℓ H x).mp hx)

#print axioms finrank_fixedTateSubmodule
#print axioms mem_of_fixes_fixedTateSubmodule

end Paper60.Forget.Rigidity
