import CheckOldformPacketSpecialization
import CheckOldformDegeneracyGeometry

/-! Each arithmetic degeneracy pullback carries a primitive rank-two Tate
eigenspace into its specified higher-level oldform block. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.OggJacobianAudit
open scoped TensorProduct

noncomputable section

variable {M L t : ℕ} [NeZero M] [NeZero L] [NeZero t]
variable (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

variable (h : L * t ∣ M) {ε : DirichletCharacter ℂ L} {g : CuspForm (CongruenceSubgroup.Gamma1 L) 2}
variable (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
variable (htriv : ∀ u : (ZMod M)ˣ, u ∈ H →
  DirichletCharacter.changeLevel ((dvd_mul_right L t).trans h) ε (u : ZMod M) = 1)
variable (ϕ : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
  (primitivePacket M S ((dvd_mul_right L t).trans h) ε g)).range →+* k)

local notation "hL" => dvd_trans (dvd_mul_right L t) h
local notation "H₀" => H.map (ZMod.unitsMap hL)
local notation "S₀" => oldformLowerOmissions M S
local notation "T₀" => intermediateGoodTateOperator L H₀ S₀ p k
local notation "T" => intermediateGoodTateOperator M H S p k
local notation "a₀" => oldformLowerEigencharacter H S p k hL hg hS htriv ϕ
local notation "a" => intermediateTateEigencharacter_of_primitivePacket M H S p k hS hL hg htriv ϕ

/-- Each of the two degeneracy maps associated to a divisor of the level
ratio gives an injective Galois intertwiner from the primitive packet block
to the ambient block. -/
theorem exists_intermediateOldformDegeneracyIntertwiner_over_pullback (hpS : p ∈ S) (i : Fin 2) :
    ∃ F : Representation.IntertwiningMap
      (intermediateTateEigenrepresentation L H₀ S₀ p k a₀)
      (intermediateTateEigenrepresentation M H S p k a), Function.Injective F ∧
        ∀ x : heckeEigenspace T₀ (Subtype.val a₀),
          baseChangedTateMap p k (intermediatePullback M H) (F x).val =
            oneDegeneracyTate L M t p k i
              (baseChangedTateMap p k (intermediatePullback L H₀) x.val) := by
  obtain ⟨D, hD, hPullback, hGal, hT, hDiamond⟩ :=
    exists_intermediateDegeneracyTate H₀ H p k h (fun u hu => ⟨u, hu, rfl⟩) i
  have hcomm (j : GoodHeckeGen M S) (x : k ⊗[ℤ_[p]] TateModule p (JH L H₀)) :
      D (T₀ (oldformLowerGenerator S hL j) x) = T j (D x) := by
    rcases j with q | u
    · exact hT ⟨q.val, q.property.1⟩ q.property.2.1
        (fun hh => q.property.2.2 (hh ▸ hpS)) x
    · let c := (u : ZMod M).val
      have hc : c.Coprime M := ZMod.val_coe_unit_coprime u
      have hu : ZMod.unitOfCoprime c hc = u := by
        apply Units.ext
        rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
      have hcu : ZMod.unitOfCoprime c (hc.coprime_dvd_right hL) = ZMod.unitsMap hL u := by
        apply Units.ext
        rw [ZMod.coe_unitOfCoprime, ZMod.unitsMap_val, ← ZMod.natCast_zmod_val (u : ZMod M),
          ZMod.cast_natCast hL]
      simpa only [oldformLowerGenerator, intermediateGoodTateOperator_diamond, hu, hcu] using
        hDiamond c hc x
  let U := heckeEigenspace T₀ (Subtype.val a₀)
  let W := heckeEigenspace T (Subtype.val a)
  have hmem (x : U) : D x.val ∈ W := by
    apply mem_heckeEigenspace_iff.mpr
    intro j
    rw [← hcomm, mem_heckeEigenspace_iff.mp x.property, map_smul,
      oldformLowerEigencharacter_apply]
  let F : U →ₗ[k] W := (D.comp U.subtype).codRestrict W hmem
  have hF : Function.Injective F := by
    intro x y heq
    exact Subtype.ext (hD (congrArg Subtype.val heq))
  refine ⟨F.intertwiningMap_of_isIntertwiningMap _ _ ?_, hF, fun x => hPullback x.val⟩
  intro s x
  apply Subtype.ext
  exact hGal s x.val

/-- An arithmetic degeneracy map gives an injection of Galois representations. -/
theorem exists_intermediateOldformDegeneracyIntertwiner (hpS : p ∈ S) (i : Fin 2) :
    ∃ F : Representation.IntertwiningMap
      (intermediateTateEigenrepresentation L H₀ S₀ p k a₀)
      (intermediateTateEigenrepresentation M H S p k a), Function.Injective F := by
  obtain ⟨F, hF, _⟩ :=
    exists_intermediateOldformDegeneracyIntertwiner_over_pullback H S p k h hg hS htriv ϕ hpS i
  exact ⟨F, hF⟩

#print axioms exists_intermediateOldformDegeneracyIntertwiner_over_pullback
#print axioms exists_intermediateOldformDegeneracyIntertwiner

end
end Paper60.OggPort
