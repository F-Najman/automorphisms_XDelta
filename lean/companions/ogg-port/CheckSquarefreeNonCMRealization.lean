import CheckSquarefreeFullTateDecomposition
import CheckGoodFrobeniusDensity
import CheckSquarefreeTateRestriction
import CheckSectionThreeCMRank

/-! On the full diamond quotient at squarefree level the geometric rank-two
coordinates supply the non-CM realization, once restriction irreducibility
and the conductor bound are known for those exact primitive representations. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (M : ℕ) [NeZero M] (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
variable (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) (hS : S.Finite)

local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "I" => IntermediateTateEigencharacters M H₀ S p k
local notation "AmbientTate" => k ⊗[ℤ_[p]] TateModule p (JH M H₀)
local notation "ρ" => intermediateTateRepresentation M H₀ p k
local notation "T" => intermediateGoodTateOperator M H₀ S p k


/-- The irreducibility hypothesis in the squarefree realization reduces
for each actual primitive constituent to the exact Ribet Hecke-point theorem
at that constituent's level. -/
theorem squarefreeTopPrimitivePacket_irreducible_on_open_of_ribet
    {a : IntermediateTateEigencharacters M H₀ S p (PadicAlgCl p)}
    (P : IntermediateTatePrimitivePacket (M := M) (H := H₀) (S := S)
      (p := p) (k := PadicAlgCl p) hS a)
    (hM : Squarefree M) (hpM : ¬ p ∣ M)
    (hRibet : RibetIrreducibilityOfHeckePoint p P.level) (D : Subgroup Gal)
    (hD : IsOpen (D : Set Gal)) :
    letI : AddCommGroup P.Space := Submodule.addCommGroup _
    Representation.IsIrreducible (P.rep.comp D.subtype) := by
  have hε := P.nebentypus_eq_one_of_top
  let L : ℕ := P.level
  have hLM : L ∣ M := P.level_dvd
  let : NeZero L := IntermediateTatePrimitivePacket.instNeZeroLevel P
  have hSq : Squarefree L := hM.squarefree_of_dvd hLM
  have hpL : ¬ p ∣ L := fun h => hpM (h.trans hLM)
  let H := (H₀).map (ZMod.unitsMap hLM)
  let lowerS := oldformLowerOmissions M S
  let e := P.nebentypus
  let g := P.form
  let Sfin := oldformLowerOmissions_finite M hS
  have hbridge {ε : DirichletCharacter ℂ L} (hg : CuspForm.IsPrimitiveForm ε g)
      (htriv : ∀ u ∈ H, DirichletCharacter.changeLevel (dvd_refl L) ε (u : ZMod L) = 1)
      (ι : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
        (primitivePacket L lowerS (dvd_refl L) ε g)).range →+* PadicAlgCl p)
      (he : ε = 1) :
      let a := intermediateTateEigencharacter_of_primitivePacket L H lowerS p (PadicAlgCl p)
        Sfin (dvd_refl L) hg htriv ι
      let U := heckeEigenspace (intermediateGoodTateOperator L H lowerS p (PadicAlgCl p)) a.val
      letI : AddCommGroup U := Submodule.addCommGroup _
      Representation.IsIrreducible ((intermediateTateEigenrepresentation L H lowerS p
        (PadicAlgCl p) a).comp D.subtype) := by
    subst ε
    have hirr := irreducible_of_trivialPrimitivePacket_of_ribet L H lowerS p Sfin hg htriv ι hpL hRibet
    exact irreducible_on_open_subgroup_of_squarefree_primitiveTate L H lowerS p (PadicAlgCl p)
      hg Sfin htriv ι (continuous_padicInt_algebraMap_padicAlgCl p) hSq hirr D hD
  have htriv : ∀ u ∈ H, DirichletCharacter.changeLevel (dvd_refl L) e (u : ZMod L) = 1 := by
    change ∀ u ∈ H, DirichletCharacter.changeLevel (dvd_refl L) P.nebentypus (u : ZMod L) = 1
    rw [hε]
    intro u _
    rw [DirichletCharacter.changeLevel_self, MulChar.one_apply_coe]
  exact hbridge P.isPrimitive htriv
    (primitivePacket_specializationAtLowerLevel S hLM e g P.specialization) hε

#print axioms squarefreeTopPrimitivePacket_irreducible_on_open_of_ribet

variable (P : (a : IntermediateTateEigencharacters M (⊤ : Subgroup (ZMod M)ˣ) S p k) →
  IntermediateTatePrimitivePacket (M := M) (H := (⊤ : Subgroup (ZMod M)ˣ))
    (S := S) (p := p) (k := k) hS a)

local notation "J" => (Σ a : I, Fin (P a).copies)
local notation "CopySpace" => (fun i : J => (P i.1).Space)
local notation "CopyRep" => (fun i : J => (P i.1).rep)

/-- Assemble the all-non-CM squarefree case on the actual arithmetic Tate
module. The restriction and conductor hypotheses refer to the displayed
primitive representations at the precise lower levels. -/
def squarefreeTopNonCMJacobianRealization
    (e : AmbientTate ≃ₗ[k] (∀ i : J, CopySpace i))
    (hG : ∀ (s : Gal) (x : AmbientTate) (i : J), e (ρ s x) i = CopyRep i s (e x i))
    (hT : ∀ (d : (ZMod M)ˣ) (x : AmbientTate) (i : J), e (T (.inr d) x) i = i.1.val (.inr d) • (e x i : (P i.1).Space))
    (hirr : ∀ (L : FiniteGaloisIntermediateField ℚ ℚbar) (i : J),
      let Q := P i.1
      let U : Submodule k (k ⊗[ℤ_[p]] TateModule p
        (JH Q.level ((H₀).map (ZMod.unitsMap Q.level_dvd)))) := Q.Space
      letI : AddCommGroup ↥U := Submodule.addCommGroup U
      let B : Representation k Gal ↥U := Q.rep
      Representation.IsIrreducible (k := k) (G := L.toIntermediateField.fixingSubgroup)
        (V := ↥U) (B.comp L.toIntermediateField.fixingSubgroup.subtype))
    (htwist : ∀ (i j : J) (χ : Gal →* kˣ),
      Nonempty (Representation.Equiv (V := CopySpace i) (W := CopySpace j)
        (scalarTwist (V := CopySpace i) (CopyRep i) χ) (CopyRep j)) →
        (levelCyclotomicCharacter M κ).ker ≤ χ.ker) :
    NonCMJacobianRealization M H₀ p k κ J CopySpace Empty where
  representations := CopyRep
  dimension_two i := (P i.1).finrank_space
  irreducible_restriction := hirr
  commonDeterminantFactor s :=
    Units.map (algebraMap ℤ_[p] k).toMonoidHom (cyclotomicCharacter ℚbar p s.toRingEquiv)
  diamondEigenvalue i d := i.1.val (.inr d⁻¹)
  determinant i s := by
    have h := oldformPrimitiveTate_det_eq_positiveDiamond H₀ S p k (P i.1).level_dvd
      (P i.1).isPrimitive hS (P i.1).trivialOnSubgroup (P i.1).specialization κ s
    rw [(P i.1).eigencharacter_eq] at h
    exact h
  twist_factors := htwist
  embedding := e.symm.toLinearMap
  embedding_injective := e.symm.injective
  map_galois s x := by
    apply e.injective
    funext i
    change e (ρ s (e.symm x)) i = e (e.symm (finiteSumRepresentation CopyRep s x)) i
    rw [hG, e.apply_symm_apply, e.apply_symm_apply]
    rfl
  map_diamond d x := by
    apply e.injective
    funext i
    change e (T (.inr d⁻¹) (e.symm x)) i = e (e.symm
      (diagonalOperator (fun i : J => i.1.val (.inr d⁻¹)) x)) i
    rw [hT, e.apply_symm_apply, e.apply_symm_apply]
    rfl
  cmProjection := 0
  ker_cmProjection := by
    rw [LinearMap.ker_zero, LinearEquiv.range]
  cm_characters L := ⟨L, le_rfl, Empty.elim, fun _ _ i => i.elim⟩

#print axioms squarefreeTopNonCMJacobianRealization

end
end Paper60.OggPort
