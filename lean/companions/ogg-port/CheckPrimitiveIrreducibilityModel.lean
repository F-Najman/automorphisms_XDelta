import CheckPrimitiveIrreducibilityLattice
import CheckPrimitiveIrreducibilityCoefficients
import CheckPrimitiveNewformRepresentation

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

set_option maxHeartbeats 1500000 in
private theorem equiv_of_baseChanged_eigencharacters
    {R K k J V : Type} [CommRing R] [Field K] [Field k] [Algebra R K] [Algebra R k] [Algebra K k]
    [IsScalarTower R K k] [AddCommGroup V] [Module R V] [Module.Finite R V]
    (T : J → Module.End R V) (a : J → K) (b : J → k) (hab : ∀ j, algebraMap K k (a j) = b j)
    (U : Submodule K (K ⊗[R] V)) (W : Submodule k (k ⊗[R] V))
    (hU : ∀ (z : U) j, (T j).baseChange K z.val = a j • z.val)
    (hW : ∀ x, (∀ j, (T j).baseChange k x = b j • x) → x ∈ W)
    (hd : Module.finrank K U = Module.finrank k W) :
    ∃ e : (k ⊗[K] ↥U) ≃ₗ[k] W,
      ∀ (F : Module.End R V) (A : Module.End K U) (B : Module.End k W),
        (∀ z, (A z).val = (F.baseChange K) z.val) → (∀ z, (B z).val = (F.baseChange k) z.val) →
        ∀ x, e (A.baseChange k x) = B (e x) := by
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R K k k V
  let u := U.subtype.baseChange k
  let f := e.toLinearMap.comp u
  have hcan (F : Module.End R V) (x : k ⊗[K] (K ⊗[R] V)) :
      F.baseChange k (e x) = e ((F.baseChange K).baseChange k x) := by
    rw [LinearMap.baseChange_baseChange]
    simp [e]
  have hI (F : Module.End R V) (A : Module.End K U)
      (hR : ∀ z, (A z).val = (F.baseChange K) z.val) (x : k ⊗[K] ↥U) :
      f (A.baseChange k x) = F.baseChange k (f x) := by
    induction x using TensorProduct.inductionOn with
    | tmul t y =>
      change e (u (A.baseChange k (t ⊗ₜ[K] y))) = (F.baseChange k) (e (u (t ⊗ₜ[K] y)))
      rw [hcan]
      simp only [u, LinearMap.baseChange_tmul, Submodule.subtype_apply, hR]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hmem (x : k ⊗[K] ↥U) : f x ∈ W := by
    apply hW
    intro j
    let A := T j
    have hR (z : U) : ((a j • (LinearMap.id : Module.End K U)) z).val =
        A.baseChange K z.val := (hU z j).symm
    change A.baseChange k (f x) = b j • f x
    rw [← hI A _ hR, LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
      LinearMap.id_apply, ← algebraMap_smul k, hab, map_smul]
  let F := f.codRestrict W hmem
  have hfinj : Function.Injective f := e.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := k) U.subtype Subtype.val_injective)
  have hFe : Function.Injective F := fun x y h => hfinj (congrArg Subtype.val h)
  let : AddCommGroup ↥U := Submodule.addCommGroup _
  let : AddCommGroup ↥W := Submodule.addCommGroup _
  let : Module.Free K ↥U := Module.Free.of_divisionRing K _
  have hd' : Module.finrank k (k ⊗[K] ↥U) = Module.finrank k W := by
    rw [Module.finrank_baseChange, hd]
  refine ⟨LinearEquiv.ofBijective F ⟨hFe, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd').mp hFe⟩,
    fun F' A B hA hB x => ?_⟩
  apply Subtype.ext
  change f (A.baseChange k x) = (B (F x)).val
  exact (hI F' A hA x).trans (hB (F x)).symm

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (K k : Type) [Field K] [Field k] [Algebra ℤ_[p] K] [Algebra ℤ_[p] k] [Algebra K k]
  [IsScalarTower ℤ_[p] K k]

local notation "V" => (_root_.TateModule p (JH N H))
local notation "T" => intermediateGoodTateOperator N H S p
local notation "I" => IntermediateTateEigencharacters N H S p
local notation "U" => heckeEigenspace (T K)
local notation "W" => heckeEigenspace (T k)
local notation "σ" => intermediateTateEigenrepresentation N H S p

set_option maxHeartbeats 3000000 in
/-- Scalar extension carries a Tate eigenspace into the eigenspace with the
transported character. Equal finite dimensions make this an isomorphism of
the native Galois representations. -/
theorem exists_equiv_intermediateTateEigenrepresentation_baseChange
    (a : I K) (b : I k) (hab : ∀ j, algebraMap K k (a.val j) = b.val j)
    (hd : Module.finrank K (U a.val) = Module.finrank k (W b.val)) :
    ∃ e : (k ⊗[K] ↥(U a.val)) ≃ₗ[k] W b.val,
      ∀ s v, e ((σ K a s).baseChange k v) = σ k b s (e v) := by
  let : Module.Finite ℤ_[p] V := (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
  obtain ⟨e, he⟩ := equiv_of_baseChanged_eigencharacters
    (fun j => tateGenOpH N H S p (TateComparison.toGen N S j)) a.val b.val hab (U a.val) (W b.val)
    (fun z j => mem_heckeEigenspace_iff.mp z.property j) (fun _ h => mem_heckeEigenspace_iff.mpr h) hd
  exact ⟨e, fun s => he (JH.tateGaloisRep N H p s) (σ K a s) (σ k b s) (fun _ => rfl) (fun _ => rfl)⟩

#print axioms exists_equiv_intermediateTateEigenrepresentation_baseChange

end
end Paper60.OggPort

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke Polynomial
open scoped TensorProduct

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

section Tower

variable {O : Type} [CommRing O] [IsLocalRing O]
variable (K k : Type) [Field K] [Field k] [Algebra O K] [Algebra K k] [Algebra O k]
  [tower : IsScalarTower O K k]
variable {U W : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module k W]

/-- Equivariant scalar extension through a coefficient tower. -/
private theorem adicModel_extend (π : GaloisRepAdic O) (R : Representation K Gal U)
    (ρ : Representation k Gal W)
    (e : K ⊗[O] π.V ≃ₗ[K] U) (h : ∀ s x, e ((π.ρ s).baseChange K x) = R s (e x))
    (d : k ⊗[K] U ≃ₗ[k] W) (hd : ∀ s x, d ((R s).baseChange k x) = ρ s (d x)) :
    ∃ b : k ⊗[O] π.V ≃ₗ[k] W, ∀ s x, b ((π.ρ s).baseChange k x) = ρ s (b x) := by
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange O K k k π.V
  let e' := e.baseChange K k _ _
  refine ⟨(c.symm.trans e').trans d, fun s x => ?_⟩
  have he' : ∀ y, e' (((π.ρ s).baseChange K).baseChange k y) = (R s).baseChange k (e' y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul t z => simp only [e', LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, h]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hc : c.symm ((π.ρ s).baseChange k x) = ((π.ρ s).baseChange K).baseChange k (c.symm x) := by
    rw [LinearMap.baseChange_baseChange]
    simp [c]
  change d (e' (c.symm _)) = _
  rw [hc, he', hd]
  rfl

end Tower

open IsLocalRing

section Packet

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (hS : S.Finite)
variable {ε : DirichletCharacter ℂ N} {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
  (hg : CuspForm.IsPrimitiveForm ε g)
  (htriv : ∀ u : (ZMod N)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)

local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)
local notation "E₀" => heckeEigenspace (intermediateGoodTateOperator N H S p (PadicAlgCl p))
local notation "σ₀" => intermediateTateEigenrepresentation N H S p (PadicAlgCl p)

/-- The primitive rank-two Tate representation over the algebraic closure of
the p-adics has a Galois-stable lattice over the integers of a finite extension.
The chosen specialization is recovered on every coefficient. -/
theorem exists_completeDvr_adicModel_of_primitivePacket (ι : (ev).range →+* PadicAlgCl p) :
    let a := intermediateTateEigencharacter_of_primitivePacket N H S p (PadicAlgCl p) hS
      (dvd_refl N) hg htriv ι
    ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K ∧
      let O := integralClosure ℤ_[p] K
      let j : O →+* PadicAlgCl p := K.val.toRingHom.comp O.val.toRingHom
      letI : Algebra O (PadicAlgCl p) := j.toAlgebra
      ∃ (_ : IsDiscreteValuationRing O), IsAdicComplete (maximalIdeal O) O ∧
        Finite (ResidueField O) ∧ (p : O) ∈ maximalIdeal O ∧
        ∃ (φ : (ev).range →+* O) (π : GaloisRepAdic O)
          (e : ((PadicAlgCl p) ⊗[O] π.V) ≃ₗ[PadicAlgCl p] E₀ a.val),
          (∀ x, j (φ x) = ι x) ∧ ∀ s x, e ((π.ρ s).baseChange (PadicAlgCl p) x) = σ₀ a s (e x) := by
  let : Module.Finite ℤ (ev).range := moduleFinite_primitivePacketRange N S (dvd_refl N) hg
  obtain ⟨K, hK, φ, hφ⟩ := exists_padicCoefficientOrder p ι
  obtain ⟨hdvr, hcomplete, hres, hp⟩ := padicCoefficientOrder_dvr p K
  let O := integralClosure ℤ_[p] K
  let j : O →+* (PadicAlgCl p) := K.val.toRingHom.comp O.val.toRingHom
  let : Algebra O (PadicAlgCl p) := j.toAlgebra
  let : IsScalarTower ℤ_[p] K (PadicAlgCl p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ht : IsScalarTower O K (PadicAlgCl p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsFractionRing O K := integralClosure.isFractionRing_of_finite_extension (A := ℤ_[p]) ℚ_[p] K
  let fK := O.val.toRingHom.comp φ
  let aK := intermediateTateEigencharacter_of_primitivePacket N H S p K hS (dvd_refl N) hg htriv fK
  let a := intermediateTateEigencharacter_of_primitivePacket N H S p (PadicAlgCl p) hS (dvd_refl N) hg htriv ι
  have hK2 : Module.finrank K (heckeEigenspace (intermediateGoodTateOperator N H S p K) aK.val) = 2 := by
    have := finrank_intermediateTateEigenspace_of_primitivePacket N H S p K hS (dvd_refl N) hg htriv fK
    change Module.finrank K (heckeEigenspace (intermediateGoodTateOperator N H S p K) aK.val) = 2 * (N / N).divisors.card at this
    simpa [Nat.div_self (NeZero.pos N)] using this
  have hk2 : Module.finrank (PadicAlgCl p) (E₀ a.val) = 2 := by
    have := finrank_intermediateTateEigenspace_of_primitivePacket N H S p (PadicAlgCl p) hS (dvd_refl N) hg htriv ι
    change Module.finrank (PadicAlgCl p) (E₀ a.val) = 2 * (N / N).divisors.card at this
    simpa [Nat.div_self (NeZero.pos N)] using this
  obtain ⟨π, eK, heK⟩ := exists_intermediateTateEigenrepresentation_adicModel N H S p O K hp aK hK2
  obtain ⟨d, hd⟩ := exists_equiv_intermediateTateEigenrepresentation_baseChange N H S p K (PadicAlgCl p) aK a
    (fun z => hφ ((ev).rangeRestrict (MvPolynomial.X z))) (hK2.trans hk2.symm)
  let : AddCommGroup ↥(heckeEigenspace (intermediateGoodTateOperator N H S p K) aK.val) := Submodule.addCommGroup _
  let : AddCommGroup ↥(E₀ a.val) := Submodule.addCommGroup _
  obtain ⟨e, he⟩ := adicModel_extend K (PadicAlgCl p) (tower := ht)
    (U := ↥(heckeEigenspace (intermediateGoodTateOperator N H S p K) aK.val))
    (W := ↥(E₀ a.val)) π (intermediateTateEigenrepresentation N H S p K aK)
    (σ₀ a) eK heK d hd
  exact ⟨K, hK, hdvr, hcomplete, hres, hp, φ, π, e, hφ, he⟩

end Packet

#print axioms exists_completeDvr_adicModel_of_primitivePacket

end
end Paper60.OggPort
