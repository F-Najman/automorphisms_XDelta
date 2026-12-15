import CheckRibetInertiaOrdinary

/-! # Inertia eigenvalue one and unramified quotients

A nonzero quotient fixed by inertia suffices for the eigenvalue test.
For the two-dimensional CM representation at a prime away from the
level, applying character selection to the dual gives the converse.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort.Ribet

open CMBridgeWork CMBridgeWork.RibetRestriction CMBridgeWork.CMThetaForms
open HeckeRing.GL2 ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

section Linear
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} {I : Subgroup G}

/-- There is a nonzero quotient of V on which I acts trivially. -/
def HasTrivialQuotient (ρ : Representation k G V) (I : Subgroup G) : Prop :=
  ∃ L : Submodule k V, L ≠ ⊤ ∧ ∀ s ∈ I, ∀ v : V, ρ s v - v ∈ L

variable [FiniteDimensional k V]

theorem HasTrivialQuotient.isRoot (h : HasTrivialQuotient ρ I) :
    ∀ s ∈ I, (ρ s).charpoly.IsRoot 1 := by
  obtain ⟨L,hL,h⟩ := h
  intro s hs
  rw [Polynomial.IsRoot, LinearMap.eval_charpoly, map_one]
  by_contra hn
  have hu := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  apply hL
  refine top_unique fun w _ ↦ ?_
  obtain ⟨v,rfl⟩ := ((Module.End.isUnit_iff _).mp hu).2 w
  simpa only [LinearMap.sub_apply, one_apply_eq_self, neg_sub] using L.neg_mem (h s hs v)

/-- In the CM situation the dual eigenline gives a common quotient
fixed by inertia, even when the representation is reducible. -/
theorem hasTrivialQuotient_of_isRoot [IsAlgClosed k]
    {H : Subgroup G} [H.Normal] (h₂ : Module.finrank k V = 2)
    (hz : VanishesOff ρ H) {t : G} (ht : t ∉ H) (hi : I ≤ H)
    (ho : ∀ s ∈ I, (ρ s).charpoly.IsRoot 1) :
    HasTrivialQuotient ρ I := by
  let b := Module.finBasisOfFinrankEq k V h₂
  have h₂' : Module.finrank k (Module.Dual k V) = 2 := by
    rw [Module.finrank_eq_card_basis b.dualBasis, Fintype.card_fin]
  have hz' : VanishesOff ρ.dual H := by
    intro s hs
    rw [Representation.dual_apply, LinearMap.trace_transpose']
    exact hz s⁻¹ (mt H.inv_mem_iff.mp hs)
  have ho' (s : G) (hs : s ∈ I) : (ρ.dual s).charpoly.IsRoot 1 := by
    rw [Representation.dual_apply, ← LinearMap.charpoly_toMatrix _ b.dualBasis,
      LinearMap.toMatrix_transpose, Matrix.charpoly_transpose, LinearMap.charpoly_toMatrix]
    exact ho _ (I.inv_mem hs)
  obtain ⟨χ,⟨l,hl,he⟩,hχ⟩ := exists_character_fixed h₂' hz' ht ho'
  refine ⟨l.ker, mt LinearMap.ker_eq_top.mp hl, fun s hs v ↦ ?_⟩
  let u : H := ⟨s⁻¹,hi (I.inv_mem hs)⟩
  have h := he u
  rw [hχ u (I.inv_mem hs), Units.val_one, one_smul] at h
  change ρ.dual s⁻¹ l = l at h
  rw [Representation.dual_apply, inv_inv, Module.Dual.transpose_apply] at h
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun h v

end Linear

section Native
variable {N D : ℕ} [NeZero N] {p : ℕ} [Fact p.Prime] {g : Newform N 2}
    {ι : ℂ →+* PadicAlgCl p}
local notation "k" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters N ⊥ ∅ p k
local notation "E" => fun a : I => heckeEigenspace (intermediateGoodTateOperator N ⊥ ∅ p k) a.val
local notation "ρ" => intermediateTateEigenrepresentation N ⊥ ∅ p k

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH N ⊥)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p ⊥).1
local instance (a : I) : AddCommGroup (E a) := Submodule.addCommGroup _
local instance (a : I) : Module.Free k (E a) := Module.Free.of_divisionRing _ _
local instance (a : I) : Module.Finite k (E a) :=
  Module.Finite.of_injective (E a).subtype Subtype.val_injective

theorem ordinaryTate_of_quotient
    (h : ∀ a : I, Module.finrank k (E a) = 2 →
      ClassicalPrimitiveFrobenius g.dirichletLift g.toCuspForm (ρ a) ι {p} →
      ∀ A : ValuationSubring ℚbar, A.LiesOverPrime p →
        HasTrivialQuotient (ρ a) (A.inertiaSubgroupIn ℚ)) :
    OrdinaryTate g p ι :=
  fun a h₂ hf A ha ↦ (h a h₂ hf A ha).isRoot

theorem OrdinaryTate.hasTrivialQuotient
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    (hg : HasCMBy g D) (hp : ¬ p ∣ N) (ho : OrdinaryTate g p ι)
    (a : I) (h₂ : Module.finrank k (E a) = 2)
    (hf : ClassicalPrimitiveFrobenius g.dirichletLift g.toCuspForm (ρ a) ι {p})
    (A : ValuationSubring ℚbar) (ha : A.LiesOverPrime p) :
    HasTrivialQuotient (ρ a) (A.inertiaSubgroupIn ℚ) := by
  let b := Module.finBasisOfFinrankEq k (E a) h₂
  have hc := continuous_intermediateTateEigenmatrix N ⊥ p k
    (continuous_padicInt_algebraMap_padicAlgCl p) ∅ a b
  have hz := vanishesOff_cmSign hd κ g hg (ρ a) ι {p} h₂
    (hc.matrix_trace.congr fun s ↦ (LinearMap.trace_eq_matrix_trace k b (ρ a s)).symm) hf
  exact hasTrivialQuotient_of_isRoot h₂ hz (other_outside hd κ)
    (inertia_le_sign hd κ hg (Fact.out (p := p.Prime)) hp A ha) (ho a h₂ hf A ha)

end Native

#print axioms HasTrivialQuotient.isRoot
#print axioms hasTrivialQuotient_of_isRoot
#print axioms ordinaryTate_of_quotient
#print axioms OrdinaryTate.hasTrivialQuotient

end
end Paper60.OggPort.Ribet
