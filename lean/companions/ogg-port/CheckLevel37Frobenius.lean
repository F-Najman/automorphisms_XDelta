import CheckHeckeTranspose
import Paper60.ExceptionalLevels

/-! The inverse-diamond normalization with a nontrivial diamond at level 37. -/

set_option autoImplicit false

namespace Paper60.OggHecke

open ModularCurve

local notation "ℚbar" => AlgebraicClosure ℚ
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem goodPrime37 : ¬ 5 ∣ 37 := by decide

/-- The arithmetic diamond used by this test represents a nontrivial coset. -/
theorem primeDiamond_five_notMem_delta37 : primeDiamond goodPrime37 ∉ delta37 := by
  intro h
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h
  have h8 : unitEight37 ^ (12 : ℕ) = 1 := by decide
  have h5 : primeDiamond goodPrime37 ^ (12 : ℕ) ≠ 1 := by decide
  apply h5
  rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, h8, one_zpow]

/-- Arithmetic Frobenius at 5 on the 7-adic Tate module of the level-37 intermediate Jacobian. -/
theorem heckeTranspose37_frobenius
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime 5)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ 5) (x : TateModule 7 (JH 37 delta37)) :
    JH.tateEnd 37 delta37 7 (inverseDiamondHecke delta37 goodPrime37) x =
      JH.tateGaloisRep 37 delta37 7 σ x +
        5 • JH.tateEnd 37 delta37 7 (diamondHBar 37 delta37 (primeDiamond goodPrime37)⁻¹)
          (JH.tateGaloisRep 37 delta37 7 σ⁻¹ x) :=
  tate_inverseDiamondHecke_of_frobenius delta37 goodPrime37 7 (by decide) A hA σ hσ x

#print axioms primeDiamond_five_notMem_delta37
#print axioms heckeTranspose37_frobenius

end Paper60.OggHecke
