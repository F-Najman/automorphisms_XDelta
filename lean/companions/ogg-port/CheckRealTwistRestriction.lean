import CheckRealTwistCM
import CheckPrimitiveDirichletTwistConverse

/-! # Lemma 3.1(a) for classically normalized primitive Tate blocks

The two newforms may have different levels, subgroups and sets of omitted
primes. Only the first newform must be non-CM. The conjugation in the
eigencharacters is essential for the paper's normalization of Frobenius.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Paper60.OggPort

open CongruenceSubgroup HeckeRing.GL2 ModularFormClass ModularCurve Paper60.OggHecke
open TauCeti Paper60.CMBridgeWork.DimensionBridge
open scoped TensorProduct ModularForm

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

variable {N R : ℕ} [NeZero N] [NeZero R] (H : Subgroup (ZMod N)ˣ)
  (S : Set ℕ) (p : ℕ) [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters N H S p k
local notation "ρ" => intermediateTateEigenrepresentation N H S p k

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
local instance (a : I) : AddCommGroup (heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val) :=
  Submodule.addCommGroup _

variable (F : Newform N 2)
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
  (primitivePacket N S (dvd_refl N) F.dirichletLift F.toCuspForm)

/-- The eigencharacter specifying the classical block exists and is unique,
including when we omit any finite set of Hecke primes. -/
theorem existsUnique_classical_primitiveTateBlock (hS : S.Finite)
    (ht : ∀ u : (ZMod N)ˣ, u ∈ H → F.dirichletLift (u : ZMod N) = 1)
    (ι : ℂ →+* k) :
    ∃! a : I, ∀ j, a.val j = ι ((ev) (conjugatePrimitivePacketPolynomial N S j)) := by
  have ht' (u : (ZMod N)ˣ) (hu : u ∈ H) :
      DirichletCharacter.changeLevel (dvd_refl N) F.dirichletLift (u : ZMod N) = 1 := by
    rw [DirichletCharacter.changeLevel_self, ht u hu]
  obtain ⟨a, _, _, _, ha, _⟩ :=
    exists_classicallyNormalized_primitiveTateQuotient N S H p k
      (flt_isPrimitiveForm_of_tauceti_newform F) hS ht' (ι.comp (ev).range.subtype)
  refine ⟨a, ha, fun b hb => Subtype.ext (funext fun j => ?_)⟩
  exact (hb j).trans (ha j).symm

/-- Irreducibility of the block with the classical Frobenius traces. -/
theorem irreducible_classical_primitiveTateBlock (hp : ¬ p ∣ N) (hS : S.Finite)
    (ht : ∀ u : (ZMod N)ˣ, u ∈ H → F.dirichletLift (u : ZMod N) = 1)
    (ι : ℂ →+* k) (a : I)
    (ha : ∀ j, a.val j = ι ((ev) (conjugatePrimitivePacketPolynomial N S j))) :
    Representation.IsIrreducible (ρ a) := by
  have hg := flt_isPrimitiveForm_of_tauceti_newform F
  obtain ⟨g, _, hq⟩ := CuspForm.exists_gamma1_apply_eq_conj_and_qCoeff_eq_conj N 2 F.toCuspForm
  have hg' := CuspForm.isPrimitiveForm_inv_of_qCoeff_eq_conj N 2 _ _ hg g hq
  have ht' (u : (ZMod N)ˣ) (hu : u ∈ H) :
      DirichletCharacter.changeLevel (dvd_refl N) F.dirichletLift⁻¹ (u : ZMod N) = 1 := by
    rw [DirichletCharacter.changeLevel_self, MulChar.inv_apply_eq_inv', ht u hu, inv_one]
  let e := MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
    (primitivePacket N S (dvd_refl N) F.dirichletLift⁻¹ g)
  let f := ι.comp e.range.subtype
  let b := intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg' ht' f
  have hb : b = a := by
    apply Subtype.ext
    funext j
    rw [ha]
    change ι (e (MvPolynomial.X j)) = _
    exact congrArg ι (eval_conjugatePrimitivePacketPolynomial N S hg hq j).symm
  rw [← hb]
  exact irreducible_of_primitivePacket N H S p hS hg' ht' f hp

/-- At every auxiliary prime away from the first level, the restriction
of a non-CM block to any open subgroup is absolutely irreducible. -/
theorem irreducible_classical_primitiveTateBlock_on_open (hp : ¬ p ∣ N) (hS : S.Finite)
    (ht : ∀ u : (ZMod N)ˣ, u ∈ H → F.dirichletLift (u : ZMod N) = 1)
    (ι : ℂ →+* k) (a : I)
    (ha : ∀ j, a.val j = ι ((ev) (conjugatePrimitivePacketPolynomial N S j)))
    (hn : ¬ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d)
    (D : Subgroup Gal) (hd : IsOpen (D : Set Gal)) :
    Representation.IsIrreducible ((ρ a).comp D.subtype) := by
  have ht' (u : (ZMod N)ˣ) (hu : u ∈ H) :
      DirichletCharacter.changeLevel (dvd_refl N) F.dirichletLift (u : ZMod N) = 1 := by
    rw [DirichletCharacter.changeLevel_self, ht u hu]
  exact irreducible_on_open_subgroup_of_classicallyNormalized_no_quadraticDirichletSelfTwist
    N H S p k (flt_isPrimitiveForm_of_tauceti_newform F) hS ht' (ι.comp (ev).range.subtype)
    a ha (continuous_padicInt_algebraMap_padicAlgCl p)
    (irreducible_classical_primitiveTateBlock H S p F hp hS ht ι a ha)
    (mt (newform_selfTwist_iff_cm F).mp hn) D hd

#print axioms existsUnique_classical_primitiveTateBlock
#print axioms irreducible_classical_primitiveTateBlock
#print axioms irreducible_classical_primitiveTateBlock_on_open

variable (H' : Subgroup (ZMod R)ˣ) (S' : Set ℕ) (G : Newform R 2)

local notation "I'" => IntermediateTateEigencharacters R H' S' p k
local notation "σ" => intermediateTateEigenrepresentation R H' S' p k
local notation "ev'" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
  (primitivePacket R S' (dvd_refl R) G.dirichletLift G.toCuspForm)

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH R H')) :=
  (moduleFinite_and_free_padicInt_tateModule_jH R p H').1
local instance (a : I') :
    AddCommGroup (heckeEigenspace (intermediateGoodTateOperator R H' S' p k) a.val) :=
  Submodule.addCommGroup _

private theorem eq_primitiveTwist_data {m L : ℕ} [NeZero m] [NeZero L]
    (ψ : DirichletCharacter ℂ m) (hN : N ∣ L) (hm : m ∣ L) (hR : R ∣ L)
    (hlevel : R = F.primitiveTwistLevel ψ)
    (heq : (⇑G.toCuspForm : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm) :
    DirichletCharacter.changeLevel hR G.dirichletLift =
        DirichletCharacter.changeLevel hN F.dirichletLift *
          (DirichletCharacter.changeLevel hm ψ) ^ 2 ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ.Coprime L → ℓ ∉ (∅ : Finset ℕ) →
        qCoeff G.toCuspForm ℓ = ψ (ℓ : ZMod m) * qCoeff F.toCuspForm ℓ := by
  subst R
  have he : G = F.primitiveTwist ψ := Newform.ext (DFunLike.coe_injective heq)
  subst G
  exact ⟨tauceti_primitiveTwist_dirichletLift_changeLevel F ψ hR hN hm,
    fun _ hℓ hcop _ => F.qExpansion_coeff_primitiveTwist ψ hℓ
      (hcop.coprime_dvd_right hN) (hcop.coprime_dvd_right hm)⟩

/-- Lemma 3.1(a). The classically normalized primitive Tate representations
agree on an open normal subgroup exactly when the second newform is the
primitive twist of the first by a character trivial on that subgroup. -/
theorem primitiveTateBlock_restrictEquiv_iff (hp : ¬ p ∣ N)
    (hS : S.Finite) (hS' : S'.Finite)
    (ht : ∀ u : (ZMod N)ˣ, u ∈ H → F.dirichletLift (u : ZMod N) = 1)
    (ht' : ∀ u : (ZMod R)ˣ, u ∈ H' → G.dirichletLift (u : ZMod R) = 1)
    (ι : ℂ ≃+* k) (a : I) (b : I')
    (ha : ∀ j, a.val j = ι ((ev) (conjugatePrimitivePacketPolynomial N S j)))
    (hb : ∀ j, b.val j = ι ((ev') (conjugatePrimitivePacketPolynomial R S' j)))
    (hn : ¬ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d)
    (D : Subgroup Gal) [D.Normal] (hd : IsOpen (D : Set Gal)) :
    Nonempty (Representation.Equiv ((ρ a).comp D.subtype) ((σ b).comp D.subtype)) ↔
      ∃ (m : ℕ) (hm : 0 < m),
        letI : NeZero m := ⟨hm.ne'⟩
        ∃ (κ : CyclotomicField m ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (ψ : DirichletCharacter ℂ m),
          ψ.IsPrimitive ∧ R = F.primitiveTwistLevel ψ ∧
          (⇑G.toCuspForm : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm ∧
          D ≤ (dirichletGaloisCharacter ψ ι.toRingHom κ).ker := by
  have hF := flt_isPrimitiveForm_of_tauceti_newform F
  have hG := flt_isPrimitiveForm_of_tauceti_newform G
  have htF (u : (ZMod N)ˣ) (hu : u ∈ H) :
      DirichletCharacter.changeLevel (dvd_refl N) F.dirichletLift (u : ZMod N) = 1 := by
    rw [DirichletCharacter.changeLevel_self, ht u hu]
  have htG (u : (ZMod R)ˣ) (hu : u ∈ H') :
      DirichletCharacter.changeLevel (dvd_refl R) G.dirichletLift (u : ZMod R) = 1 := by
    rw [DirichletCharacter.changeLevel_self, ht' u hu]
  constructor
  · intro h
    let := irreducible_classical_primitiveTateBlock_on_open H S p F hp hS ht
      ι.toRingHom a ha hn D hd
    obtain ⟨m, hm, κ, ψ, F', hψ, he, _, hlevel, heq, hker, _⟩ :=
      exists_primitiveDirichletTwist_of_primitiveTateBlock_restrictEquiv
        N H S p R H' S' hF hG hS hS' htF htG ι a b ha hb D hd h
    have hsame : F' = F := Newform.ext he
    subst F'
    exact ⟨m, hm, κ, ψ, hψ, hlevel, heq, hker⟩
  · rintro ⟨m, hm, κ, ψ, _, hlevel, heq, hker⟩
    let : NeZero m := ⟨hm.ne'⟩
    let L := N * m * R
    have hN : N ∣ L := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hmL : m ∣ L := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hR : R ∣ L := dvd_mul_left _ _
    obtain ⟨hχ, hcoeff⟩ := eq_primitiveTwist_data F G ψ hN hmL hR hlevel heq
    obtain ⟨a', b', _, _, ha', hb', e⟩ :=
      exists_restrictEquiv_of_flt_primitiveDirichletTwist N m R H H' S S' p
        hF hG hS hS' htF htG ι.toRingHom
        (irreducible_classical_primitiveTateBlock H S p F hp hS ht ι.toRingHom)
        ψ hN hmL hR hχ ∅ hcoeff κ D hker
    have ea : a' = a := Subtype.ext (funext fun j => (ha' j).trans (ha j).symm)
    have eb : b' = b := Subtype.ext (funext fun j => (hb' j).trans (hb j).symm)
    subst a'
    subst b'
    exact e

#print axioms primitiveTateBlock_restrictEquiv_iff

end
end Paper60.OggPort
