import CheckGeneralSelfTwist
import CheckGeneralTateCoordinates

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Paper60.OggPort.IntermediateTatePrimitivePacket

open ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] {hS : S.Finite}
variable {a : IntermediateTateEigencharacters M H S p k}
  (P : IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)

omit [IsTopologicalRing k] in
/-- An arithmetic self-twist of the primitive constituent fixes the packet's
Fourier coefficients under the corresponding quadratic Dirichlet twist. -/
theorem hasQuadraticDirichletSelfTwist_of_hasQuadraticSelfTwist
    (h : P.HasQuadraticSelfTwist) : HasQuadraticDirichletSelfTwist P.form := by
  obtain ⟨χ, hc, hne, hsq, ⟨e⟩⟩ := h
  by_contra hn
  exact (primitiveTate_no_quadraticSelfTwist P.level
    (H.map (ZMod.unitsMap P.level_dvd)) (oldformLowerOmissions M S) p k
    P.isPrimitive (oldformLowerOmissions_finite M hS) P.lowerTrivial
    (primitivePacket_specializationAtLowerLevel S P.level_dvd P.nebentypus P.form P.specialization)
    hn χ hc hne hsq).false e

/-- Ordinary irreducibility and absence of a classical quadratic self-twist
imply irreducibility of the primitive constituent on every open subgroup. -/
theorem irreducibleOnOpen_of_no_quadraticDirichletSelfTwist
    (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : Representation.IsIrreducible (V := P.Space) P.rep)
    (hno : ¬ HasQuadraticDirichletSelfTwist P.form) (D : Subgroup Gal) (hd : IsOpen (D : Set Gal)) :
    Representation.IsIrreducible (V := P.Space) (P.rep.comp D.subtype) :=
  P.irreducibleOnOpen hc hi (fun h => hno (P.hasQuadraticDirichletSelfTwist_of_hasQuadraticSelfTwist h)) D hd

#print axioms irreducibleOnOpen_of_no_quadraticDirichletSelfTwist
#print axioms hasQuadraticDirichletSelfTwist_of_hasQuadraticSelfTwist

end
end Paper60.OggPort.IntermediateTatePrimitivePacket
