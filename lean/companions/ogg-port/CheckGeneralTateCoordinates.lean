import CheckPrimitiveIrreducibilityComplete
import CheckPrimitiveNewformRepresentationCMAssembly

/-! # Primitive coordinates with no restriction on the level ratio

Use density of good Frobenius elements on each oldform block. In particular
this works for the entire Tate module of X₀(M), even when a prime divides
both the primitive level and its complementary divisor. -/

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
variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] {hS : S.Finite}

local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "T" => intermediateGoodTateOperator M H S p k
local notation "Packet" =>
  IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k)

namespace IntermediateTatePrimitivePacket

variable {a : IntermediateTateEigencharacters M H S p k} (P : IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)

omit [IsAlgClosed k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] in
theorem lowerTrivial : ∀ u ∈ H.map (ZMod.unitsMap P.level_dvd),
    DirichletCharacter.changeLevel (dvd_refl P.level) P.nebentypus (u : ZMod P.level) = 1 := by
  rintro _ ⟨d, hd, rfl⟩
  simpa only [DirichletCharacter.changeLevel_self, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    ZMod.unitsMap_val] using P.trivialOnSubgroup d hd

/-- The arithmetic condition used to split off a potentially abelian block.
It is stated directly on the lower-level representation. -/
def HasQuadraticSelfTwist : Prop :=
  ∃ χ : Gal →* kˣ, Continuous χ ∧ χ ≠ 1 ∧ (∀ s, χ s ^ 2 = 1) ∧
    Nonempty (Representation.Equiv (V := P.Space) (W := P.Space) P.rep
      (scalarTwist (V := P.Space) P.rep χ))

/-- Absence of a quadratic self-twist promotes ordinary irreducibility to
irreducibility on every open subgroup of the absolute Galois group. -/
theorem irreducibleOnOpen (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : Representation.IsIrreducible (V := P.Space) P.rep)
    (h : ¬ P.HasQuadraticSelfTwist) (D : Subgroup Gal) (hd : IsOpen (D : Set Gal)) :
    Representation.IsIrreducible (V := P.Space) (P.rep.comp D.subtype) := by
  exact irreducible_on_open_subgroup_of_primitivePacket P.level
    (H.map (ZMod.unitsMap P.level_dvd)) (oldformLowerOmissions M S) p k hc
    (oldformLowerOmissions_finite M hS) P.isPrimitive P.lowerTrivial
    (primitivePacket_specializationAtLowerLevel S P.level_dvd P.nebentypus P.form P.specialization)
    hi (fun χ hχ hn h₂ => ⟨fun e => h ⟨χ, hχ, hn, h₂, ⟨e⟩⟩⟩) D hd

theorem copiedCoordinates (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : Representation.IsIrreducible (V := P.Space) P.rep) :
    ∃ e : heckeEigenspace T a.val ≃ₗ[k] (Fin P.copies → P.Space),
      ∀ s x i, e ((intermediateTateEigenrepresentation M H S p k a) s x) i =
        P.rep s (e x i) := by
  have move (b : I) (hb : intermediateTateEigencharacter_of_primitivePacket M H S p k
      hS P.level_dvd P.isPrimitive P.trivialOnSubgroup P.specialization = b) :
      ∃ e : heckeEigenspace T b.val ≃ₗ[k] (Fin P.copies → P.Space),
        ∀ s x i, e ((intermediateTateEigenrepresentation M H S p k b) s x) i =
          P.rep s (e x i) := by
    subst b
    exact exists_equivariant_oldform_copies_of_primitive_irreducible H S p k P.level_dvd
      P.isPrimitive hS P.trivialOnSubgroup P.specialization hi hc
  exact move a P.eigencharacter_eq

end IntermediateTatePrimitivePacket

/-- The whole intermediate Tate module, in simultaneous coordinates for Galois,
all the good Hecke operators and all diamonds, with the old multiplicities. -/
theorem primitiveCoordinates_of_irreducible (P : (a : I) → Packet hS a)
    (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : ∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep) :
    ∃ e : (k ⊗[ℤ_[p]] TateModule p (JH M H)) ≃ₗ[k]
        (∀ i : Σ a : I, Fin (P a).copies, (P i.1).Space),
      (∀ (s : Gal) x i, e (intermediateTateRepresentation M H p k s x) i =
        (P i.1).rep s (e x i)) ∧ ∀ j x i, e (T j x) i = i.1.val j • e x i :=
  exists_intermediateTateCopiedCoordinates M H S p k
    (V := fun a => (P a).Space) (fun a => (P a).copies) (fun a => (P a).rep)
    (fun a => (P a).copiedCoordinates hc (hi a))

omit [IsAlgClosed k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] in
theorem exists_primitivePackets (hS : S.Finite) :
    Nonempty ((a : I) → Packet hS a) := by
  have h (a : I) : Nonempty (Packet hS a) := by
    obtain ⟨L, hL, ε, g, hg, htriv, _, ϕ, _, hϕ⟩ :=
      exists_primitiveForm_exact_intermediateTate_multiplicity M H S p k hS a
    exact ⟨⟨L, hL, ε, g, hg, htriv, ϕ, Subtype.ext (funext hϕ)⟩⟩
  exact ⟨fun a => Classical.choice (h a)⟩

section Padic
local notation "Kₚ" => PadicAlgCl p
local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "I₀" => IntermediateTateEigencharacters M H₀ S p Kₚ
local notation "Packet₀" =>
  IntermediateTatePrimitivePacket (M := M) (H := H₀) (S := S) (p := p) (k := Kₚ)

/-- Ribet irreducibility applies to every lower-level packet contributing
to X₀(M), irrespective of square factors in M. -/
theorem topPacket_irreducible {a : I₀} (P : Packet₀ hS a) (hpM : ¬ p ∣ M) :
    Representation.IsIrreducible (V := P.Space) P.rep := by
  have bridge {ε : DirichletCharacter ℂ P.level} (hg : CuspForm.IsPrimitiveForm ε P.form)
      (ht : ∀ u ∈ (H₀).map (ZMod.unitsMap P.level_dvd),
        DirichletCharacter.changeLevel (dvd_refl P.level) ε (u : ZMod P.level) = 1)
      (ι : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket P.level
        (oldformLowerOmissions M S) (dvd_refl P.level) ε P.form)).range →+* Kₚ)
      (he : ε = 1) :
      let a := intermediateTateEigencharacter_of_primitivePacket P.level
        ((H₀).map (ZMod.unitsMap P.level_dvd)) (oldformLowerOmissions M S) p Kₚ
        (oldformLowerOmissions_finite M hS) (dvd_refl P.level) hg ht ι
      let U := heckeEigenspace (intermediateGoodTateOperator P.level
        ((H₀).map (ZMod.unitsMap P.level_dvd)) (oldformLowerOmissions M S) p Kₚ) a.val
      letI : AddCommGroup ↥U := Submodule.addCommGroup _
      Representation.IsIrreducible (V := ↥U) (intermediateTateEigenrepresentation P.level
        ((H₀).map (ZMod.unitsMap P.level_dvd)) (oldformLowerOmissions M S) p Kₚ a) := by
    subst ε
    exact irreducible_of_trivialPrimitivePacket P.level _ _ p (oldformLowerOmissions_finite M hS)
      hg ι (fun hp => hpM (hp.trans P.level_dvd))
  exact bridge P.isPrimitive P.lowerTrivial
    (primitivePacket_specializationAtLowerLevel S P.level_dvd P.nebentypus P.form P.specialization)
    P.nebentypus_eq_one_of_top

/-- Simultaneous primitive coordinates for every X₀(M) at every auxiliary
prime away from the level. There is no squarefreeness or CM hypothesis. -/
theorem exists_topPrimitiveCoordinates_allLevels (hS : S.Finite) (hpM : ¬ p ∣ M) :
    ∃ P : (a : I₀) → Packet₀ hS a, HasTopPrimitiveCoordinates P := by
  obtain ⟨P⟩ := exists_primitivePackets (M := M) (H := H₀) (p := p) (k := Kₚ) hS
  obtain ⟨e, he, ht⟩ := primitiveCoordinates_of_irreducible P
    (continuous_padicInt_algebraMap_padicAlgCl p) (fun a => topPacket_irreducible (P a) hpM)
  exact ⟨P, e, fun a => (P a).finrank_space, he, ht⟩
end Padic

#print axioms IntermediateTatePrimitivePacket.irreducibleOnOpen
#print axioms primitiveCoordinates_of_irreducible
#print axioms topPacket_irreducible
#print axioms exists_topPrimitiveCoordinates_allLevels

end
end Paper60.OggPort
