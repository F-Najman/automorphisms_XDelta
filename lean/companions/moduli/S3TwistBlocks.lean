import S3Twist

/-! The attached representations are semisimplifications of *all* classically normalized
native primitive Tate blocks. The forward implication and the trace criterion hold
on the native blocks themselves. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Paper60.Twist
noncomputable section

open Paper60.OggPort HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti Paper60.CMBridgeWork.DimensionBridge ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

local notation "Qb" => AlgebraicClosure ℚ
local notation "Gal" => (Qb ≃ₐ[ℚ] Qb)
variable {N R : ℕ} [NeZero N] [NeZero R] (F : Newform N 2) (G : Newform R 2)
  (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p)
local notation "k" => PadicAlgCl p

variable (H : Subgroup (ZMod N)ˣ) (S : Set ℕ)
local notation "I" => IntermediateTateEigencharacters N H S p k
local notation "ρ" => intermediateTateEigenrepresentation N H S p k
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
  (primitivePacket N S (dvd_refl N) F.dirichletLift F.toCuspForm)

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
local instance (a : I) : AddCommGroup (heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val) :=
  Submodule.addCommGroup _
local instance (a : I) : Module.Finite k
    (heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val) :=
  Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective

/-- At every auxiliary prime the chosen realization is a semisimplification of
every native classical block, independently of the subgroup and omitted primes.
All characteristic polynomials agree, including at the bad primes. -/
theorem semisimplifies_block (hS : S.Finite)
    (ht : ∀ u : (ZMod N)ˣ, u ∈ H → F.dirichletLift (u : ZMod N) = 1)
    (a : I) (ha : ∀ j, a.val j = ι ((ev) (conjugatePrimitivePacketPolynomial N S j))) :
    let τ := (realization F p ι).ρ
    τ.IsSemisimpleRepresentation ∧ (ρ a).character = τ.character ∧
      (∀ s, ((ρ a) s).charpoly = (τ s).charpoly) ∧
      ((ρ a).IsSemisimpleRepresentation → Nonempty ((ρ a).Equiv τ)) := by
  let A := realization F p ι
  obtain ⟨hd,hρ,hc⟩ := trace_of_block F p H S hS ht ι.toRingHom a ha
  have hh : SplitCoefficients F F (⊤ : Subgroup Gal) :=
    ⟨∅, fun _ _ _ _ _ _ _ _ => rfl⟩
  have he := character_of_split F F ι.toRingHom (ρ a) A.ρ ⊤ (by simp)
    hρ A.attached.goodTrace hc A.attached.continuous_character hh
  have he' : (ρ a).character = A.ρ.character := funext fun s => he s trivial
  exact ⟨A.attached.semisimple, he', charpoly_of_character_eq (ρ a) A.ρ hd A.attached.rank he',
    fun hs => equiv_of_character_eq (ρ a) A.ρ hd A.attached.rank hs A.attached.semisimple he'⟩

variable (H' : Subgroup (ZMod R)ˣ) (S' : Set ℕ)
local notation "I'" => IntermediateTateEigencharacters R H' S' p k
local notation "σ" => intermediateTateEigenrepresentation R H' S' p k
local notation "ev'" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
  (primitivePacket R S' (dvd_refl R) G.dirichletLift G.toCuspForm)

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH R H')) :=
  (moduleFinite_and_free_padicInt_tateModule_jH R p H').1
local instance (a : I') :
    AddCommGroup (heckeEigenspace (intermediateGoodTateOperator R H' S' p k) a.val) :=
  Submodule.addCommGroup _
local instance (a : I') : Module.Finite k
    (heckeEigenspace (intermediateGoodTateOperator R H' S' p k) a.val) :=
  Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective

/-- The raw Tate block version at unrestricted auxiliary prime. Equivalence of the
actual restrictions always implies a twist. The trace criterion is an equivalence
unconditionally. The actual blocks themselves have the two-way criterion when
they are semisimple. -/
theorem primitive_blocks (hS : S.Finite) (hS' : S'.Finite)
    (ht : ∀ u : (ZMod N)ˣ, u ∈ H → F.dirichletLift (u : ZMod N) = 1)
    (ht' : ∀ u : (ZMod R)ˣ, u ∈ H' → G.dirichletLift (u : ZMod R) = 1)
    (a : I) (b : I')
    (ha : ∀ j, a.val j = ι ((ev) (conjugatePrimitivePacketPolynomial N S j)))
    (hb : ∀ j, b.val j = ι ((ev') (conjugatePrimitivePacketPolynomial R S' j)))
    (hn : ¬ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d)
    (D : Subgroup Gal) [D.Normal] (hd : IsOpen (D : Set Gal)) :
    let E := Nonempty (Representation.Equiv ((ρ a).comp D.subtype) ((σ b).comp D.subtype))
    let P := IsTwist F G ι.toRingHom D
    (E → P) ∧ ((∀ s ∈ D, (ρ a).character s = (σ b).character s) ↔ P) ∧
      ((ρ a).IsSemisimpleRepresentation → (σ b).IsSemisimpleRepresentation → (E ↔ P)) := by
  obtain ⟨hr,hρ,hc⟩ := trace_of_block F p H S hS ht ι.toRingHom a ha
  obtain ⟨hr',hσ,hc'⟩ := trace_of_block G p H' S' hS' ht' ι.toRingHom b hb
  exact ⟨of_restrict_equiv F G D ι.toRingHom (ρ a) (σ b) hd hn hρ hσ,
    restriction_character_iff F G D ι.toRingHom (ρ a) (σ b) hd hn hρ hσ hc hc',
    restriction_equiv_iff F G D ι.toRingHom (ρ a) (σ b) hd hn hr hr' hρ hσ hc hc'⟩

#print axioms semisimplifies_block
#print axioms primitive_blocks

end
end Paper60.Twist

