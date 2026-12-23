import CheckIntermediateTateContinuity
import CheckNewformMultiplicity
import Theorems.Thm_W54_exists_galoisRepAdic_of_eigenPiece

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

section Integral

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (p : ℕ) [Fact p.Prime]
variable (O : Type) [CommRing O] [IsLocalRing O] [Algebra ℤ_[p] O]

local notation "T" => (_root_.TateModule p (JH N H))


/-- After integral extension of coefficients, Galois acts trivially modulo
each maximal-ideal power on an open subgroup. -/
theorem intermediateTate_isAdicContinuous (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) :
    GaloisActionIsAdicContinuous O ((Module.End.baseChangeHom ℤ_[p] O T).toMonoidHom.comp
      (JH.tateGaloisRep N H p)) := by
  intro n
  obtain ⟨L, hL, hfix⟩ :=
    JH.exists_finiteDimensional_smul_eq_self_of_torsion N H (p ^ n) (pow_pos (Fact.out : p.Prime).pos n)
  refine ⟨L, hL, fun s hs x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add v w hv hw =>
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hv hw
  | tmul t v =>
    let z := JH.tateGaloisRep N H p s v - v
    have hz : _root_.TateModule.proj p (JH N H) n z = 0 :=
      sub_eq_zero.mpr (hfix s hs _ (_root_.TateModule.torsion v n))
    let y := _root_.TateModule.shiftOfProjEqZero n z hz
    have hy : (p : ℤ_[p]) ^ n • y = z := _root_.TateModule.pow_smul_shiftOfProjEqZero n z hz
    have hsub : t ⊗ₜ[ℤ_[p]] z = t ⊗ₜ[ℤ_[p]] (JH.tateGaloisRep N H p s v) - t ⊗ₜ[ℤ_[p]] v :=
      (TensorProduct.mk ℤ_[p] O T t).map_sub _ _
    change t ⊗ₜ[ℤ_[p]] (JH.tateGaloisRep N H p s v) - t ⊗ₜ[ℤ_[p]] v ∈ _
    rw [← hsub, ← hy, TensorProduct.tmul_smul, ← algebraMap_smul O ((p : ℤ_[p])^n) (t ⊗ₜ[ℤ_[p]] y), map_pow, map_natCast]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp n) Submodule.mem_top

end Integral

open P2MW.S_W54_exists_galoisRepAdic_of_eigenPiece.DCutSol.DCut

section Plane

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
variable {A : Type} [AddCommGroup A] [Module O A] [Module.Finite O A] [Module.Free O A]
variable {U : Type} [AddCommGroup U] [Module K U]

/-- A rank-two stable subspace of the fraction-field fiber of an adically
continuous finite free lattice has an adic integral model with the same action. -/
theorem exists_adicModel_of_invariantPlane (ρ : Representation O Gal A)
    (hcont : GaloisActionIsAdicContinuous O ρ) (τ : Representation K Gal U)
    (f : U →ₗ[K] K ⊗[O] A) (hf : Function.Injective f)
    (heq : ∀ s v, f (τ s v) = (ρ s).baseChange K (f v))
    (hU : Module.finrank K U = 2) :
    ∃ (π : GaloisRepAdic O) (e : (K ⊗[O] π.V) ≃ₗ[K] U),
      ∀ s x, e ((π.ρ s).baseChange K x) = τ s (e x) := by
  let W := LinearMap.range f
  let eU := LinearEquiv.ofInjective f hf
  have hW : ∀ s : Gal, ∀ w ∈ W, (ρ s).baseChange K w ∈ W := by
    rintro s _ ⟨v, rfl⟩
    exact ⟨_, heq s v⟩
  have hd : Module.finrank K W = 2 := eU.finrank_eq.symm.trans hU
  let π := galoisRepOfEigenPiece K ρ W hd hW hcont
  let e : (K ⊗[O] ↥(eigenLattice K W)) ≃ₗ[K] W := (isBaseChange_toPlane K W).equiv
  refine ⟨π, e.trans eU.symm, fun s x => ?_⟩
  change K ⊗[O] ↥(eigenLattice K W) at x
  have hE : ∀ y, e ((restrictRep K W ρ hW s).baseChange K y) = ((ρ s).baseChange K).restrict (hW s) (e y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c u =>
      rw [LinearMap.baseChange_tmul]
      change (isBaseChange_toPlane K W).equiv _ = _
      rw [IsBaseChange.equiv_tmul]
      change _ = ((ρ s).baseChange K).restrict (hW s) ((isBaseChange_toPlane K W).equiv _)
      rw [IsBaseChange.equiv_tmul, map_smul]
      congr 1
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  apply eU.injective
  change eU (eU.symm (e _)) = _
  rw [eU.apply_symm_apply]
  change e ((restrictRep K W ρ hW s).baseChange K x) = _
  apply (hE x).trans
  apply Subtype.ext
  change (ρ s).baseChange K (e x).val = f (τ s (eU.symm (e x)))
  rw [heq]
  exact congrArg ((ρ s).baseChange K) (congrArg Subtype.val (eU.apply_symm_apply (e x))).symm

end Plane

section Intermediate

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
variable (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] O K]

local notation "T" => (_root_.TateModule p (JH N H))
local notation "I" => IntermediateTateEigencharacters N H S p K
local notation "E" => heckeEigenspace (intermediateGoodTateOperator N H S p K)
local notation "τ" => intermediateTateEigenrepresentation N H S p K

set_option maxHeartbeats 1500000 in
/-- The native Galois representation on a rank-two good-Hecke eigenspace
is the generic fiber of a rank-two adic representation over O. -/
theorem exists_intermediateTateEigenrepresentation_adicModel
    (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (a : I) (hd : Module.finrank K (E a.val) = 2) :
    ∃ (π : GaloisRepAdic O) (e : (K ⊗[O] π.V) ≃ₗ[K] E a.val),
      ∀ s x, e ((π.ρ s).baseChange K x) = τ a s (e x) := by
  let : Module.Finite ℤ_[p] T := (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
  let : Module.Free ℤ_[p] T := (moduleFinite_and_free_padicInt_tateModule_jH N p H).2
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[p] O K K T
  let f := e.symm.toLinearMap.comp (E a.val).subtype
  let ρO := (Module.End.baseChangeHom ℤ_[p] O T).toMonoidHom.comp (JH.tateGaloisRep N H p)
  have hf : Function.Injective f := e.symm.injective.comp (E a.val).injective_subtype
  refine exists_adicModel_of_invariantPlane (O := O) (A := O ⊗[ℤ_[p]] T) (U := ↥(E a.val)) K
    ρO (intermediateTate_isAdicContinuous N H p O hp) (τ a) f hf ?_ hd
  intro s v
  change e.symm ((JH.tateGaloisRep N H p s).baseChange K v.val) =
    ((JH.tateGaloisRep N H p s).baseChange O).baseChange K (e.symm v.val)
  rw [LinearMap.baseChange_baseChange]
  simp [e]

end Intermediate

#print axioms intermediateTate_isAdicContinuous
#print axioms exists_adicModel_of_invariantPlane
#print axioms exists_intermediateTateEigenrepresentation_adicModel

end
end Paper60.OggPort
