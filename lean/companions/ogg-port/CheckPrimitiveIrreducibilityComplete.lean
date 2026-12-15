import CheckSquarefreeNonCMRealization
import Theorems.Thm_RibetIrr_irreducible_of_point_of_not_dvd

/-! Ribet irreducibility on the geometric Tate blocks, followed by restriction
to open subgroups and decomposition at squarefree level on X₀. -/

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

/-- The complete DVR and good Frobenius data used by the geometric comparison
have exactly the hypotheses of Ribet's theorem for a Γ₀ Hecke point. -/
theorem ribetIrreducibilityOfHeckePoint (p : ℕ) [Fact p.Prime] (N : ℕ) [NeZero N] :
    RibetIrreducibilityOfHeckePoint p N :=
  RibetIrr.irreducible_of_point_of_not_dvd p N

section Primitive

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (hS : S.Finite) {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
  (hg : CuspForm.IsPrimitiveForm 1 g)
local notation "Kₚ" => PadicAlgCl p
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) 1 g)

omit [NeZero N] in
private theorem trivialOnUnits (u : (ZMod N)ˣ) (_ : u ∈ H) :
    DirichletCharacter.changeLevel (dvd_refl N) (1 : DirichletCharacter ℂ N) (u : ZMod N) = 1 := by
  rw [DirichletCharacter.changeLevel_self, MulChar.one_apply_coe]

/-- At primitive level and trivial nebentypus, every specialization of the
actual eigenspace is irreducible away from the level. -/
theorem irreducible_of_trivialPrimitivePacket (ι : (ev).range →+* Kₚ) (hpN : ¬ p ∣ N) :
    let a := intermediateTateEigencharacter_of_primitivePacket N H S p Kₚ hS (dvd_refl N) hg
      (trivialOnUnits N H) ι
    let U := heckeEigenspace (intermediateGoodTateOperator N H S p Kₚ) a.val
    letI : AddCommGroup ↥U := Submodule.addCommGroup _
    Representation.IsIrreducible (V := ↥U) (intermediateTateEigenrepresentation N H S p Kₚ a) :=
  irreducible_of_trivialPrimitivePacket_of_ribet N H S p hS hg (trivialOnUnits N H) ι hpN
    (ribetIrreducibilityOfHeckePoint p N)

/-- The squarefree obstruction to quadratic self-twists upgrades this to
irreducibility after restriction to every open subgroup. -/
theorem irreducible_on_open_of_squarefree_trivialPrimitivePacket
    (ι : (ev).range →+* Kₚ) (hpN : ¬ p ∣ N) (hN : Squarefree N)
    (D : Subgroup Gal) (hD : IsOpen (D : Set Gal)) :
    let a := intermediateTateEigencharacter_of_primitivePacket N H S p Kₚ hS (dvd_refl N) hg
      (trivialOnUnits N H) ι
    let U := heckeEigenspace (intermediateGoodTateOperator N H S p Kₚ) a.val
    letI : AddCommGroup ↥U := Submodule.addCommGroup _
    Representation.IsIrreducible (V := ↥U)
      ((intermediateTateEigenrepresentation N H S p Kₚ a).comp D.subtype) :=
  irreducible_on_open_subgroup_of_squarefree_primitiveTate N H S p Kₚ hg hS (trivialOnUnits N H) ι
    (continuous_padicInt_algebraMap_padicAlgCl p) hN
    (irreducible_of_trivialPrimitivePacket N H S p hS hg ι hpN) D hD

end Primitive

section Coordinates

variable {M : ℕ} [NeZero M] {S : Set ℕ} {p : ℕ} [Fact p.Prime] {hS : S.Finite}
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "I" => IntermediateTateEigencharacters M H₀ S p k

/-- Coordinates exhibiting all good operators and the Galois action on the
oldform copies indexed by a choice of primitive packets. -/
def HasTopPrimitiveCoordinates
    (P : (a : I) → IntermediateTatePrimitivePacket (M := M) (H := H₀) (S := S)
      (p := p) (k := k) hS a) : Prop :=
  ∃ e : (k ⊗[ℤ_[p]] TateModule p (JH M H₀)) ≃ₗ[k]
        (∀ i : Σ a : I, Fin (P a).copies, (P i.1).Space),
    (∀ a, Module.finrank k (P a).Space = 2) ∧
    (∀ (s : Gal) x i, e (intermediateTateRepresentation M H₀ p k s x) i =
        (P i.1).rep s (e x i)) ∧
    ∀ j x i, e (intermediateGoodTateOperator M H₀ S p k j x) i = i.1.val j • e x i

theorem exists_topPrimitiveCoordinates
    (hS : S.Finite) (hpS : p ∈ S) (hM : Squarefree M) :
    ∃ (P : (a : I) → IntermediateTatePrimitivePacket (M := M) (H := H₀) (S := S)
      (p := p) (k := k) hS a), HasTopPrimitiveCoordinates P :=
  exists_squarefree_intermediateTatePrimitiveCoordinates hS hpS hM

variable (κ : CyclotomicField M ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
variable (P : (a : IntermediateTateEigencharacters M (⊤ : Subgroup (ZMod M)ˣ) S p k) →
    IntermediateTatePrimitivePacket (M := M) (H := (⊤ : Subgroup (ZMod M)ˣ)) (S := S)
    (p := p) (k := k) hS a)

/-- The twist condition on primitive constituents only, independently of
the number of times a block occurs as an oldform. -/
def TopTwistsFactor : Prop :=
  ∀ (a b : I) (χ : Gal →* kˣ),
    Nonempty (Representation.Equiv (V := (P a).Space) (W := (P b).Space)
      (scalarTwist (V := (P a).Space) (P a).rep χ) (P b).rep) →
        (levelCyclotomicCharacter M κ).ker ≤ χ.ker

/-- The non-CM realization for the family of primitive blocks with their
geometric oldform multiplicities and no CM summands. -/
def HasTopNonCMRealization : Prop :=
  Nonempty (NonCMJacobianRealization M H₀ p k κ (Σ a : I, Fin (P a).copies)
    (fun i => (P i.1).Space) Empty)

theorem hasTopNonCMRealization_of_coordinates (hP : HasTopPrimitiveCoordinates P)
    (htwist : TopTwistsFactor κ P)
    (hirr : ∀ a (D : Subgroup Gal), IsOpen (D : Set Gal) →
      letI : AddCommGroup (P a).Space := Submodule.addCommGroup _
      Representation.IsIrreducible ((P a).rep.comp D.subtype)) :
    HasTopNonCMRealization κ P :=
  hP.elim fun e he =>
    Nonempty.intro (squarefreeTopNonCMJacobianRealization M S p k κ hS P e he.2.1
      (fun d => he.2.2 (.inr d))
      (fun L i => hirr i.1 L.toIntermediateField.fixingSubgroup
        L.toIntermediateField.fixingSubgroup_isOpen)
      (fun i j => htwist i.1 j.1))

#print axioms hasTopNonCMRealization_of_coordinates

end Coordinates

variable (M : ℕ) [NeZero M] (S : Set ℕ) (p : ℕ) [Fact p.Prime] (hS : S.Finite)
local notation "Kₚ" => PadicAlgCl p
local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "I" => IntermediateTateEigencharacters M H₀ S p Kₚ
local notation "Packet" => IntermediateTatePrimitivePacket (M := M) (H := H₀) (S := S)
  (p := p) (k := Kₚ) hS

/-- Every primitive constituent of the squarefree X₀ Tate module is strongly
irreducible, including those arising from proper divisors of the level. -/
theorem squarefreeTopPrimitivePacket_irreducible_on_open
    {a : I} (P : Packet a) (hM : Squarefree M) (hpM : ¬ p ∣ M)
    (D : Subgroup Gal) (hD : IsOpen (D : Set Gal)) :
    letI : AddCommGroup P.Space := Submodule.addCommGroup _
    Representation.IsIrreducible (P.rep.comp D.subtype) :=
  squarefreeTopPrimitivePacket_irreducible_on_open_of_ribet M S p hS P hM hpM
    (ribetIrreducibilityOfHeckePoint p P.level) D hD

/-- In a single choice of coordinates for X₀(M), each rank-two oldform
copy is irreducible on every open subgroup. These coordinates retain the
actions of the absolute Galois group, good Hecke operators and diamonds. -/
theorem exists_squarefreeTop_stronglyIrreducibleCoordinates
    (hpS : p ∈ S) (hM : Squarefree M) (hpM : ¬ p ∣ M) :
    ∃ P : (a : I) → Packet a, HasTopPrimitiveCoordinates P ∧
      ∀ a (D : Subgroup Gal), IsOpen (D : Set Gal) →
        letI : AddCommGroup (P a).Space := Submodule.addCommGroup _
        Representation.IsIrreducible ((P a).rep.comp D.subtype) := by
  obtain ⟨P, hP⟩ := exists_topPrimitiveCoordinates (M := M) (k := Kₚ) hS hpS hM
  exact ⟨P, hP, fun a => squarefreeTopPrimitivePacket_irreducible_on_open M S p hS
    (P a) hM hpM⟩

/-- At squarefree level on X₀ the only extra input for this non-CM realization
is the conductor bound for twists between the chosen primitive blocks. No
irreducibility or equivariance hypothesis is needed beyond the coordinates. -/
theorem squarefreeTopNonCMJacobianRealization_of_twists
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)
    (hM : Squarefree M) (hpM : ¬ p ∣ M)
    (P : (a : I) → Packet a) (hP : HasTopPrimitiveCoordinates P)
    (htwist : TopTwistsFactor κ P) : HasTopNonCMRealization κ P :=
  hasTopNonCMRealization_of_coordinates κ P hP htwist
    (fun a => squarefreeTopPrimitivePacket_irreducible_on_open M S p hS (P a) hM hpM)

#print axioms squarefreeTopNonCMJacobianRealization_of_twists
#print axioms exists_topPrimitiveCoordinates
#print axioms ribetIrreducibilityOfHeckePoint
#print axioms irreducible_of_trivialPrimitivePacket
#print axioms irreducible_on_open_of_squarefree_trivialPrimitivePacket
#print axioms squarefreeTopPrimitivePacket_irreducible_on_open
#print axioms exists_squarefreeTop_stronglyIrreducibleCoordinates

end
end Paper60.OggPort
