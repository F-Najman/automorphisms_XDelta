import Theorems.Thm_FrobeniusDensity_exists_isFrobeniusAt_conj_mem_of_le_ker
import Theorems.Thm_IsOpen_exists_numberField_ker_restrictNormalHom_le
import CheckOldformArithmeticDecomposition

/-! Chebotarev in the Krull topology, with the finite set of excluded
rational primes exposed for comparing two coefficient-extended representations. -/

set_option autoImplicit false

namespace Paper60.OggPort

noncomputable section

open scoped Topology

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

/-- Conjugates of arithmetic Frobenius elements at rational primes outside
any specified finite set are dense in the absolute Galois group. -/
theorem dense_goodFrobeniusConjugates (S : Finset ℕ) :
    Dense {σ : Gal | ∃ (ℓ : ℕ) (A : ValuationSubring (AlgebraicClosure ℚ))
      (τ g : Gal), ℓ.Prime ∧ ℓ ∉ S ∧ A.LiesOverPrime ℓ ∧ A.IsFrobeniusAt τ ℓ ∧
        σ = g * τ * g⁻¹} := by
  intro σ
  rw [mem_closure_iff_nhds]
  intro U hU
  have hpre : (fun t : Gal => t * σ) ⁻¹' U ∈ 𝓝 (1 : Gal) := by
    have hc : Continuous (fun t : Gal => t * σ) := continuous_id.mul continuous_const
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff ℚ (AlgebraicClosure ℚ) _).mp hpre
  let : FiniteDimensional ℚ E := hE
  obtain ⟨F, hF, hNF, hGal, hAlg, hST, hker⟩ :=
    E.fixingSubgroup_isOpen.exists_numberField_ker_restrictNormalHom_le
  let := hF
  let := hNF
  let := hGal
  let := hAlg
  let := hST
  obtain ⟨ℓ, A, τ, g, hℓ, hℓS, hA, hτ, hg⟩ :=
    FrobeniusDensity.exists_isFrobeniusAt_conj_mem_of_le_ker F hker S σ
  have hmem : (g * τ * g⁻¹ * σ⁻¹) * σ ∈ U := hEU hg
  rw [mul_assoc (g * τ * g⁻¹), inv_mul_cancel, mul_one] at hmem
  exact ⟨g * τ * g⁻¹, hmem, ⟨ℓ, A, τ, g, hℓ, hℓS, hA, hτ, rfl⟩⟩

theorem dense_oldformGoodFrobenius (M p : ℕ) [NeZero M] {S : Set ℕ} (hS : S.Finite) :
    Dense (oldformGoodFrobenius M p S) := by
  classical
  let B := insert p (hS.toFinset ∪ M.primeFactors)
  apply (dense_goodFrobeniusConjugates B).mono
  rintro σ ⟨q, A, s, g, hq, hqB, hA, hs, rfl⟩
  have hn : q ≠ p ∧ q ∉ hS.toFinset ∪ M.primeFactors := by
    simpa only [B, Finset.mem_insert, not_or] using hqB
  have hqS : q ∉ S := fun h => hn.2 (Finset.mem_union.mpr (Or.inl (hS.mem_toFinset.mpr h)))
  have hqM : ¬ q ∣ M := fun h => hn.2 (Finset.mem_union.mpr (Or.inr
    (Nat.mem_primeFactors.mpr ⟨hq, h, NeZero.ne M⟩)))
  exact ⟨q, A, s, g, hq, hqS, hqM, hn.1, hA, hs, rfl⟩

#print axioms dense_goodFrobeniusConjugates
#print axioms dense_oldformGoodFrobenius

section Oldform

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct

variable {M L : ℕ} [NeZero M] [NeZero L] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]

variable (hL : L ∣ M) {ε : DirichletCharacter ℂ L} {g : CuspForm (CongruenceSubgroup.Gamma1 L) 2}
variable (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
variable (htriv : ∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1)
variable (ϕ : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)).range →+* k)

local notation "H₀" => H.map (ZMod.unitsMap hL)
local notation "S₀" => oldformLowerOmissions M S
local notation "a₀" => oldformLowerEigencharacter H S p k hL hg hS htriv ϕ
local notation "a" => intermediateTateEigencharacter_of_primitivePacket M H S p k hS hL hg htriv ϕ
local notation "U" => heckeEigenspace (intermediateGoodTateOperator L H₀ S₀ p k) (Subtype.val a₀)
local notation "W" => heckeEigenspace (intermediateGoodTateOperator M H S p k) (Subtype.val a)
local notation "ρ" => intermediateTateEigenrepresentation L H₀ S₀ p k a₀
local notation "σ" => intermediateTateEigenrepresentation M H S p k a

local instance : AddCommGroup U := Submodule.addCommGroup _

/-- An irreducible primitive Tate block determines its higher-level oldforms
with the exact divisor-count multiplicity and full Galois equivariance. -/
theorem exists_equivariant_oldform_copies_of_primitive_irreducible
    (hIrr : Representation.IsIrreducible ρ) (hcont : Continuous (algebraMap ℤ_[p] k)) :
    ∃ e : W ≃ₗ[k] (Fin (M / L).divisors.card → U), ∀ s w i, e (σ s w) i = ρ s (e w i) :=
  exists_equivariant_oldform_copies_of_primitive_irreducible_of_dense H S p k hL hg hS htriv ϕ
    hIrr hcont (dense_oldformGoodFrobenius M p hS)

#print axioms exists_equivariant_oldform_copies_of_primitive_irreducible

end Oldform

end
end Paper60.OggPort
