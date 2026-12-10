import CheckFLTNewformHeckeCharacters
import CheckIntermediateTateInvariants
import CheckHeckeEigenspaceAssembly
import CheckClassicalHeckeSemisimplicity
import Theorems.Thm_ModularCurve_galois_smul_genOpH_comm
import Theorems.Thm_ModularCurve_moduleFinite_and_free_padicInt_tateModule_jH

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct DirectSum

noncomputable section

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

local notation "WΔ" => k ⊗[ℤ_[p]] TateModule p (JH M H)

/-- The good-prime Hecke and diamond operators on the coefficient-extended
intermediate Jacobian Tate module. -/
def intermediateGoodTateOperator (j : GoodHeckeGen M S) : Module.End k WΔ :=
  (tateGenOpH M H S p (TateComparison.toGen M S j)).baseChange k

omit [NeZero M] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] in
@[simp] theorem intermediateGoodTateOperator_hecke
    (ℓ : {n : ℕ // n.Prime ∧ ¬ n ∣ M ∧ n ∉ S}) :
    intermediateGoodTateOperator M H S p k (.inl ℓ) =
      intermediateHeckeTate M H p k ⟨ℓ.val, ℓ.property.1⟩ := rfl

omit [NeZero M] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] in
@[simp] theorem intermediateGoodTateOperator_diamond (d : (ZMod M)ˣ) :
    intermediateGoodTateOperator M H S p k (.inr d) = intermediateDiamondTate M H p k d := rfl

/-- Every nonzero simultaneous eigenvector on the actual intermediate Jacobian
Tate module has the transported good-prime and diamond eigenvalues of a
primitive form whose character is trivial on `H`. -/
theorem exists_primitiveForm_of_intermediateTateEigenvector
    (v : WΔ) (hv : v ≠ 0) (a : GoodHeckeGen M S → k)
    (ha : ∀ j, intermediateGoodTateOperator M H S p k j v = a j • v) :
    ∃ (L : ℕ) (hL : L ∣ M) (ε : DirichletCharacter ℂ L)
      (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2),
      CuspForm.IsPrimitiveForm ε g ∧
      (∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1) ∧
      let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)
      ∃ ι : ev.range →+* k, ∀ j : GoodHeckeGen M S,
        ι (ev.rangeRestrict (MvPolynomial.X j)) = a j := by
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] k k (TateModule p (JH M H))
  have he : e.symm v ≠ 0 := by
    intro h
    apply hv
    apply e.symm.injective
    exact h.trans e.symm.map_zero.symm
  apply TateComparison.exists_primitiveForm_of_tateEigenvector M H S p
    (heckeDiamondInputsHAll M H) (e.symm v) he a
  intro j
  rw [LinearMap.baseChange_baseChange]
  change e.symm (intermediateGoodTateOperator M H S p k j (e (e.symm v))) = _
  rw [e.apply_symm_apply, ha j, map_smul]

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "RT" => ℚ_[p] ⊗[ℤ_[p]] TateModule p (JH M H)

/-- Coefficient extension of the native arithmetic Galois representation. -/
abbrev intermediateTateRepresentation : Representation k Gal WΔ :=
  (Module.End.baseChangeHom ℤ_[p] k (TateModule p (JH M H))).toMonoidHom.comp
    (JH.tateGaloisRep M H p)

omit [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] in
theorem intermediateGoodTate_commute_galois (j : GoodHeckeGen M S) (s : Gal) :
    Commute (intermediateGoodTateOperator M H S p k j)
      (intermediateTateRepresentation M H p k s) := by
  apply LinearMap.ext
  intro v
  exact baseChangedTateMap_intertwines p k (genOpH M H S (TateComparison.toGen M S j))
    (DistribSMul.toAddMonoidHom (JH M H) s) (DistribSMul.toAddMonoidHom (JH M H) s)
    (fun x => (galois_smul_genOpH_comm M H S s (TateComparison.toGen M S j) x).symm) v

private def rationalHeckeToIntermediateTate :
    TateComparison.TateHeckeAlgebra M H S p →+* Module.End k WΔ :=
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] k k
    (TateModule p (JH M H))
  e.conjRingEquiv.toRingHom.comp ((Module.End.baseChangeHom ℚ_[p] k RT).toRingHom.comp
    (TateComparison.TateHeckeAlgebra M H S p).val.toRingHom)

omit [NeZero M] in
private theorem rationalHeckeToIntermediateTate_generator (j : GoodHeckeGen M S) :
    rationalHeckeToIntermediateTate M H S p k (TateComparison.tateHeckeGenerator M H S p j) =
      intermediateGoodTateOperator M H S p k j := by
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] k k
    (TateModule p (JH M H))
  change e.conjRingEquiv
      (((tateGenOpH M H S p (TateComparison.toGen M S j)).baseChange ℚ_[p]).baseChange k) = _
  rw [LinearMap.baseChange_baseChange]
  apply LinearMap.ext
  intro x
  change e (e.symm (intermediateGoodTateOperator M H S p k j (e (e.symm x)))) = _
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- The good-prime Hecke and diamond operators commute after extending Tate coefficients. -/
theorem intermediateGoodTate_commute (a b : GoodHeckeGen M S) :
    Commute (intermediateGoodTateOperator M H S p k a) (intermediateGoodTateOperator M H S p k b) := by
  obtain ⟨F, hF, _⟩ := TateComparison.exists_tateHeckeEval M H S p (heckeDiamondInputsHAll M H)
  let G := (rationalHeckeToIntermediateTate M H S p k).comp F
  have hG (j : GoodHeckeGen M S) : G (MvPolynomial.X j) =
      intermediateGoodTateOperator M H S p k j := by
    change rationalHeckeToIntermediateTate M H S p k (F (MvPolynomial.X j)) = _
    rw [hF, rationalHeckeToIntermediateTate_generator]
  rw [← hG, ← hG]
  exact (Commute.all _ _).map G

/-- Each arithmetic good-prime Hecke or diamond operator is semisimple. -/
theorem intermediateGoodTate_isSemisimple [CharZero k] (j : GoodHeckeGen M S) :
    (intermediateGoodTateOperator M H S p k j).IsSemisimple := by
  let := finiteDimensional_intermediateCuspForms M H
  have hin := heckeDiamondInputsHAll M H
  obtain ⟨q, hq, _, hqC⟩ := TateComparison.exists_monic_annihilating_polynomial M H S p hin j
  refine isSemisimple_of_integral_kernel (cuspHeckeGenerator M H S j) _
    (cuspHeckeGenerator_isSemisimple M H S j) ?_ q hq.ne_zero hqC
  intro r hr
  have hr' := (TateComparison.aeval_tateHeckeGenerator_eq_zero_iff M H S p hin j r).mpr hr
  let F : TateComparison.TateHeckeAlgebra M H S p →ₐ[ℤ] Module.End k WΔ :=
    RingHom.toIntAlgHom (R := TateComparison.TateHeckeAlgebra M H S p)
      (S := Module.End k WΔ) (rationalHeckeToIntermediateTate M H S p k)
  have hF := congrArg F hr'
  rw [← Polynomial.aeval_algHom_apply, map_zero] at hF
  change Polynomial.aeval
    (rationalHeckeToIntermediateTate M H S p k (TateComparison.tateHeckeGenerator M H S p j)) r = 0 at hF
  rwa [rationalHeckeToIntermediateTate_generator] at hF

/-- The arithmetic systems of simultaneous good-prime and diamond eigenvalues
which occur in the intermediate Jacobian Tate module. -/
abbrev IntermediateTateEigencharacters :=
  {a : GoodHeckeGen M S → k // heckeEigenspace (intermediateGoodTateOperator M H S p k) a ≠ ⊥}

local notation "T" => intermediateGoodTateOperator M H S p k
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "ρ" => intermediateTateRepresentation M H p k

/-- The native Galois action on an actual simultaneous arithmetic eigenspace. -/
abbrev intermediateTateEigenrepresentation (a : I) :=
  heckeEigenspaceRepresentation ρ T (fun s j => intermediateGoodTate_commute_galois M H S p k j s) a.val

/-- Over algebraically closed coefficients the actual intermediate Jacobian Tate
representation is the finite direct sum of its simultaneous good-prime Hecke and
diamond eigenspaces, each with its native Galois action. -/
def intermediateTateEigenspaceDecomposition [CharZero k] [IsAlgClosed k] :
    (Representation.directSum
      (fun a : I => intermediateTateEigenrepresentation M H S p k a)).Equiv ρ := by
  classical
  letI : Module.Finite ℤ_[p] (TateModule p (JH M H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  letI : FiniteDimensional k WΔ := inferInstance
  have hindep := heckeEigenspace_iSupIndep T (fun a : GoodHeckeGen M S → k => a) Function.injective_id
  letI : Fintype I := hindep.fintypeNeBotOfFiniteDimensional
  have htop := heckeEigenspace_iSup_eq_top_of_isSemisimple T
    (fun a b _ => intermediateGoodTate_commute M H S p k a b) (intermediateGoodTate_isSemisimple M H S p k)
  have hspan : (⨆ a : I, heckeEigenspace T a.val) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← htop]
    apply iSup_le
    intro a
    by_cases ha : heckeEigenspace T a = ⊥
    · rw [ha]
      exact bot_le
    · exact le_iSup (fun b : I => heckeEigenspace T b.val) ⟨a, ha⟩
  exact heckeEigenspaceSumRepresentationEquiv ρ T
    (fun s j => intermediateGoodTate_commute_galois M H S p k j s) Subtype.val Subtype.val_injective
    (heckeEigenspace_sum_finrank_of_iSup_eq_top T Subtype.val Subtype.val_injective hspan)

/-- Every arithmetic character occurring in the decomposition is realized by a
primitive form whose character is trivial on the intermediate subgroup. -/
theorem exists_primitiveForm_of_intermediateTateEigencharacter (a : I) :
    ∃ (L : ℕ) (hL : L ∣ M) (ε : DirichletCharacter ℂ L)
      (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2),
      CuspForm.IsPrimitiveForm ε g ∧
      (∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1) ∧
      let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)
      ∃ ι : ev.range →+* k, ∀ j : GoodHeckeGen M S,
        ι (ev.rangeRestrict (MvPolynomial.X j)) = a.val j := by
  obtain ⟨v, hmem, hv⟩ := (Submodule.ne_bot_iff _).mp a.property
  exact exists_primitiveForm_of_intermediateTateEigenvector M H S p k v hv a.val
    (mem_heckeEigenspace_iff.mp hmem)

#print axioms exists_primitiveForm_of_intermediateTateEigenvector
#print axioms intermediateGoodTate_commute_galois
#print axioms intermediateGoodTate_commute
#print axioms intermediateGoodTate_isSemisimple
#print axioms intermediateTateEigenspaceDecomposition
#print axioms exists_primitiveForm_of_intermediateTateEigencharacter

end
end Paper60.OggPort
