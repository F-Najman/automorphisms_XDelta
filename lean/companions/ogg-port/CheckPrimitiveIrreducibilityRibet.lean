import CheckPrimitiveIrreducibilityFrobenius
import Theorems.Thm_Representation_span_range_baseChange_eq_top_iff
import Theorems.Thm_Representation_isIrreducible_of_span_range_eq_top

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke Polynomial IsLocalRing
open scoped TensorProduct

noncomputable section

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

/-- If the generic fiber of an adic model spans its full endomorphism algebra,
every equivariant scalar extension to a nonzero vector space is irreducible. -/
theorem irreducible_of_adicModel_span
    {O : Type} [CommRing O] [IsLocalRing O] {K k : Type} [Field K] [Field k]
    [Algebra O K] [Algebra K k] [Algebra O k] [IsScalarTower O K k]
    {U : Type} [AddCommGroup U] [Module k U] [Nontrivial U] (π : GaloisRepAdic O)
    (ρ : Representation k Gal U) (e : k ⊗[O] π.V ≃ₗ[k] U)
    (he : ∀ s x, e ((π.ρ s).baseChange k x) = ρ s (e x))
    (hspan : Submodule.span K (Set.range fun s => (π.ρ s).baseChange K) = ⊤) :
    ρ.IsIrreducible := by
  let R := (Module.End.baseChangeHom O K π.V).toMonoidHom.comp π.ρ
  have hK : Submodule.span k (Set.range fun s => (R s).baseChange k) = ⊤ :=
    (Representation.span_range_baseChange_eq_top_iff R).mpr hspan
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange O K k k π.V
  let F := (c.trans e).conjAlgEquiv k
  have hconj (s : Gal) : F ((R s).baseChange k) = ρ s := by
    ext x
    change e (c (((π.ρ s).baseChange K).baseChange k (c.symm (e.symm x)))) = ρ s x
    rw [LinearMap.baseChange_baseChange]
    simp only [c, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [he, e.apply_symm_apply]
  apply Representation.isIrreducible_of_span_range_eq_top
  change Submodule.span k (Set.range (fun s => ρ s)) = ⊤
  simp_rw [← hconj]
  change Submodule.span k (Set.range fun s => F.toLinearMap ((R s).baseChange k)) = ⊤
  rw [Set.range_comp', ← Submodule.map_span, hK, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr F.surjective

/-- Ribet's irreducibility theorem over a complete discrete valuation ring,
at a specified residue prime and modular level. -/
def RibetIrreducibilityOfHeckePoint (p N : ℕ) [NeZero N] : Prop :=
  ∀ (E : Finset ℕ), p ∈ E → (∀ q : ℕ, q.Prime → q ∣ N → q ∈ E) →
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharZero O],
      (p : O) ∈ maximalIdeal O →
        ∀ (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
          (χ : CuspForm.heckeAlgebra N 2 (E : Set ℕ) →+* O), ¬ p ∣ N →
          ∀ π : GaloisRepAdic O, Gamma0HeckePointFrobenius N E χ π →
            Submodule.span K (Set.range fun s : Gal => (π.ρ s).baseChange K) = ⊤

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (hS : S.Finite) {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
  (hg : CuspForm.IsPrimitiveForm 1 g)
  (htriv : ∀ u : (ZMod N)ˣ, u ∈ H →
    DirichletCharacter.changeLevel (dvd_refl N) (1 : DirichletCharacter ℂ N) (u : ZMod N) = 1)
local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) 1 g)
local notation "k" => PadicAlgCl p

/-- At primitive level and trivial nebentypus, the native Tate eigenspace
is irreducible for every prescribed specialization once Ribet's Hecke-point
theorem is supplied. The omission set for the eigenspace may be arbitrary and finite. -/
theorem irreducible_of_trivialPrimitivePacket_of_ribet
    (ι : (ev).range →+* k) (hpN : ¬ p ∣ N) (hribet : RibetIrreducibilityOfHeckePoint p N) :
    let a := intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv ι
    let U := heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val
    letI : AddCommGroup ↥U := Submodule.addCommGroup _
    Representation.IsIrreducible (V := ↥U) (intermediateTateEigenrepresentation N H S p k a) := by
  classical
  let a := intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv ι
  let U := heckeEigenspace (intermediateGoodTateOperator N H S p k) a.val
  let E := insert p (hS.toFinset ∪ N.primeFactors)
  have hpE : p ∈ E := Finset.mem_insert_self _ _
  have hNE (q : ℕ) (hq : q.Prime) (hqN : q ∣ N) : q ∈ E :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq, hqN, NeZero.ne N⟩))
  have hSE : S ⊆ (E : Set ℕ) := fun _ h => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (hS.mem_toFinset.mpr h))
  obtain ⟨K, hK, hdvr, hcomplete, hres, hp, χ, π, e, he, hfrob⟩ :=
    exists_completeDvr_adicModel_charpoly_of_trivialPrimitivePacket N H S p hS hg E hSE hpE hNE ι
  let O := integralClosure ℤ_[p] K
  let j : O →+* k := K.val.toRingHom.comp O.val.toRingHom
  let : Algebra O k := j.toAlgebra
  let ht : IsScalarTower O K k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsFractionRing O K := integralClosure.isFractionRing_of_finite_extension (A := ℤ_[p]) ℚ_[p] K
  have hspan := hribet E hpE hNE O hp K χ hpN π hfrob
  let : AddCommGroup ↥U := Submodule.addCommGroup _
  let : Nontrivial ↥U := Submodule.nontrivial_iff_ne_bot.mpr a.property
  exact @irreducible_of_adicModel_span O _ _ K k _ _ _ _ _ ht ↥U _ _ _ π
    (intermediateTateEigenrepresentation N H S p k a) e he hspan

#print axioms irreducible_of_adicModel_span
#print axioms irreducible_of_trivialPrimitivePacket_of_ribet

end
end Paper60.OggPort
