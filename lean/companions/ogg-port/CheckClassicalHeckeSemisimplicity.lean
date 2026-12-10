import CheckFLTNewformHeckeCharacters
import CheckHeckePolynomialSemisimple
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Semisimplicity of the classical good Hecke and diamond operators

The primitive degeneracy basis gives a spanning family of eigenvectors. Taking
one linear factor for each distinct eigenvalue gives a separable annihilator.
-/

open ModularFormClass Polynomial
open scoped BigOperators

namespace Paper60.OggHecke

/-- The finite primitive degeneracy family spans the intermediate cusp space. -/
theorem finiteDimensional_intermediateCuspForms
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    FiniteDimensional ℂ (CuspForm (CohCarrier.GammaH M H) 2) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hspan, _, _, _⟩ :=
    CuspForm.exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply
      M H 2
  exact ⟨Submodule.fg_def.mpr ⟨_, Set.finite_range _, hspan⟩⟩

/-- Each classical good-prime Hecke operator and each diamond operator in the
character comparison is semisimple. -/
theorem cuspHeckeGenerator_isSemisimple
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
    (j : GoodHeckeGen M S) : (cuspHeckeGenerator M H S j).IsSemisimple := by
  classical
  obtain ⟨n, L, hL, ε, g, G, _, _, _, _, _, hspan, hT, hD, _⟩ :=
    CuspForm.exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply
      M H 2
  let value (i : Fin n) : ℂ := primitivePacket M S (hL i) (ε i) (g i) j
  let values := Finset.univ.image value
  let q : ℂ[X] := ∏ a ∈ values, (X - C a)
  have hsep : q.Separable :=
    (Polynomial.separable_prod_X_sub_C_iff' (s := values) (f := id)).mpr (fun _ _ _ _ h ↦ h)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
  refine LinearMap.ext_on hspan ?_
  rintro _ ⟨⟨i, d⟩, rfl⟩
  have hd := (Nat.mem_divisors.mp d.property).1
  have heig : cuspHeckeGenerator M H S j (G i d) = value i • G i d := by
    rcases j with ℓ | u
    · exact hT ℓ ℓ.property.1 ℓ.property.2.1 i d hd
    · exact hD u i d hd
  have hzero : q.eval (value i) = 0 := by
    change (evalRingHom (value i)) q = 0
    dsimp only [q]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem value (Finset.mem_univ i)) (by simp)
  change (aeval (cuspHeckeGenerator M H S j) q) (G i d) = 0
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul heig, hzero, zero_smul]

#print axioms cuspHeckeGenerator_isSemisimple

end Paper60.OggHecke
