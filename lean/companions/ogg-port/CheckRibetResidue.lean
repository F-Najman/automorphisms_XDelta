import CheckRibetWeights
import Paper60.CMBridgeWork.RayArtin

/-! # Restriction of an arithmetic Frobenius to the centre of a valuation

Pull the maximal ideal of the valuation ring back to the ring of integers
along the embedding conjugated by `t⁻¹`. Its residue map intertwines the
restriction of `t s^m t⁻¹` with raising to `ℓ^m` whenever `s` is an
arithmetic Frobenius at `ℓ`. This realizes the prime used by ray reciprocity
inside every finite extension preserved by that conjugate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace Paper60.OggPort.Ribet
open NumberField Ideal
open scoped NumberField
noncomputable section
local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (K : Type) [Field K] [NumberField K] [Algebra K ℚbar]

private def toValuation (A : ValuationSubring ℚbar) (t : Gal) : 𝓞 K →+* A :=
  let φ : K →+* ℚbar := (t⁻¹).toRingEquiv.toRingHom.comp (algebraMap K ℚbar)
  (φ.comp (algebraMap (𝓞 K) K)).codRestrict A fun x ↦ by
    have h : IsIntegral ℤ (φ (x : K)) := IsIntegral.map φ.toIntAlgHom x.property
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (h.tower_top (A := A))
    change φ (x : K) ∈ A
    rw [← hy]
    exact y.property

/-- Prime selected by the conjugate of the valuation ring. -/
def center (K : Type) [Field K] [NumberField K] [Algebra K ℚbar] (A : ValuationSubring ℚbar) (t : Gal) : Ideal (𝓞 K) :=
  Ideal.comap (toValuation K A t) (IsLocalRing.maximalIdeal A)

theorem mem_center {K : Type} [Field K] [NumberField K] [Algebra K ℚbar]
    {A : ValuationSubring ℚbar} {t : Gal} {x : 𝓞 K} :
    x ∈ center K A t ↔ t⁻¹ (algebraMap K ℚbar (x : K)) ∈ A.nonunits :=
  (ValuationSubring.coe_mem_nonunits_iff (a := toValuation K A t x)).symm

theorem center_isPrime (A : ValuationSubring ℚbar) (t : Gal) : (center K A t).IsPrime :=
  Ideal.comap_isPrime _ _

theorem mem_center_natCast {A : ValuationSubring ℚbar} (t : Gal) {ℓ : ℕ}
    (hA : A.LiesOverPrime ℓ) : (ℓ : 𝓞 K) ∈ center K A t := by
  rw [mem_center]
  change t⁻¹ (algebraMap K ℚbar (algebraMap (𝓞 K) K ℓ)) ∈ A.nonunits
  rw [map_natCast, map_natCast, map_natCast]
  exact hA

variable {K} {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra L ℚbar]
    [IsScalarTower K L ℚbar] {A : ValuationSubring ℚbar} {s : Gal} {ℓ : ℕ}

theorem center_under (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra K ℚbar] [Algebra L ℚbar] [IsScalarTower K L ℚbar]
    (A : ValuationSubring ℚbar) (t : Gal) :
    (center L A t).under (𝓞 K) = center K A t := by
  ext x
  rw [Ideal.under_def, Ideal.mem_comap, mem_center, mem_center]
  change t⁻¹ (algebraMap L ℚbar (algebraMap K L (x : K))) ∈ A.nonunits ↔ _
  rw [← IsScalarTower.algebraMap_apply K L ℚbar]

private theorem frob_pow_residue (hs : A.IsFrobeniusAt s ℓ) (m : ℕ) (a : A) :
    IsLocalRing.residue A ((⟨s,hs.mem_decompositionSubgroup⟩ :
      A.decompositionSubgroup ℚ) ^ m • a) = (IsLocalRing.residue A a) ^ (ℓ ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, IsLocalRing.ResidueField.residue_smul, hs.smul_residue_eq, ih,
      pow_succ, pow_mul]

/-- Restricting the conjugated Frobenius power gives an arithmetic Frobenius
in the extension at the prime above the prescribed centre. -/
theorem isArithFrobAt_center (hs : A.IsFrobeniusAt s ℓ) (t : Gal) (m : ℕ)
    (θ : L ≃ₐ[K] L)
    (hθ : ∀ z, algebraMap L ℚbar (θ z) = (t * s ^ m * t⁻¹) (algebraMap L ℚbar z))
    {R : Ideal (𝓞 K)} (hR : center K A t = R) (hN : absNorm R = ℓ ^ m) :
    ∃ W : Ideal (𝓞 L), W.IsPrime ∧ W.LiesOver R ∧ IsArithFrobAt (𝓞 K) θ W := by
  have he := (center_under K L A t).trans hR
  refine ⟨center L A t, center_isPrime L A t, ⟨he.symm⟩, ?_⟩
  intro x
  rw [MulSemiringAction.toAlgHom_apply, he]
  have hc : Nat.card (𝓞 K ⧸ R) = ℓ ^ m := (Ideal.absNorm_apply R).symm.trans hN
  rw [hc]
  change toValuation L A t (θ • x - x ^ (ℓ ^ m)) ∈ IsLocalRing.maximalIdeal A
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, map_sub, map_pow, sub_eq_zero]
  have hx : toValuation L A t (θ • x) =
      (⟨s,hs.mem_decompositionSubgroup⟩ : A.decompositionSubgroup ℚ) ^ m •
        toValuation L A t x := by
    apply Subtype.ext
    change t⁻¹ (algebraMap L ℚbar (θ (x : L))) = (s ^ m) (t⁻¹ (algebraMap L ℚbar (x : L)))
    rw [hθ, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    exact t.symm_apply_apply _
  rw [hx, frob_pow_residue hs]

#print axioms mem_center
#print axioms center_isPrime
#print axioms mem_center_natCast
#print axioms center_under
#print axioms isArithFrobAt_center

end
end Paper60.OggPort.Ribet
