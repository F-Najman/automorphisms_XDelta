import CheckRibetExactLevel
import Theorems.Thm_CuspForm_IsPrimitiveForm_exists_galoisRepAdic_ordinaryLine_frobenius_sub_unitRoot_smul_mem_of_not_dvd

/-! # Propositions 6.1 and 6.3 for the actual weight-two CM newforms

The ordinary-line theorem is supplied here by the FLT proof for primitive
forms on Γ₁. The nebentypus need not be trivial.
-/

set_option autoImplicit false

namespace Paper60.OggPort.Ribet

open CMBridgeWork CMBridgeWork.IdealCharacters NumberField TauCeti CMThetaForms

theorem gammaOneOrdinaryLine : GammaOneOrdinaryLine :=
  @CuspForm.IsPrimitiveForm.exists_galoisRepAdic_ordinaryLine_frobenius_sub_unitRoot_smul_mem_of_not_dvd

theorem unitInertia : UnitInertia := gammaOneOrdinaryLine.unitInertia

theorem ordinary : OrdinaryInput := unitInertia.ordinary

theorem reciprocity : Reciprocity := ordinary.reciprocity

theorem ribetModulus : RibetModulus := reciprocity.modulus

/-- Proposition 6.1 including the exact level, induced nebentypus and
uniqueness of the primitive character in the converse. -/
theorem heckeRibet {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) {D : ℕ}
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) : HeckeRibet K σ D :=
  heckeRibet_iff_away.mpr ordinary.away K σ D hK hD

theorem count : DimensionBridge.RibetHeckeCount :=
  ordinary.away.heckeCount

theorem cm_upper {N : ℕ} [NeZero N]
    {χ : (ZMod N)ˣ →* ℂˣ} (he : DimensionBridge.IsEvenChar χ) :
    (Module.finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) ≤ DimensionBridge.B N χ :=
  reciprocity.cm_upper he

theorem sectionSeven (N : ℕ) [NeZero N] (hn : 200 < N)
    (hex : N ∉ Levels.exactLevels) (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ) + 1 <
      Analytic.genus (gammaDelta N Δ) :=
  reciprocity.sectionSeven N hn hex Δ hs

open DimensionBridge in
/-- Proposition 6.3 for cusp spaces with an even nebentypus, including the
exact contribution of each fundamental discriminant below minus four. -/
theorem proposition63 (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (hχ : DimensionBridge.IsEvenChar χ) :
    cmSubspace N χ ≤ actualSpace N χ ∧
    (Module.finrank ℂ (cmSubspace N χ) : ℤ) ≤ B N χ ∧
    ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) → D ∣ N → 4 < D →
      (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) =
        classNum D * ∏ p ∈ N.primeFactors, EFactor N D χ p :=
  DimensionBridge.result count N χ hχ

#print axioms gammaOneOrdinaryLine
#print axioms unitInertia
#print axioms ordinary
#print axioms reciprocity
#print axioms ribetModulus
#print axioms heckeRibet
#print axioms count
#print axioms cm_upper
#print axioms sectionSeven
#print axioms proposition63

end Paper60.OggPort.Ribet
