import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Descent of constants with finite orbit

A transcendental element can be included in a transcendence basis. Translating
every basis element by the same scalar extends to an automorphism of the
algebraic closure and gives infinitely many images of our element. -/

set_option autoImplicit false

namespace Paper60.OggPort

open MvPolynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]

private noncomputable def translateVariables (ι : Type*) (c : K) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C c) (aeval fun i ↦ X i - C c)
    (by ext; simp) (by ext; simp)

/-- A translation of a transcendental element extends to a field automorphism. -/
theorem exists_aut_translate_of_transcendental {x : L} (ht : Transcendental K x) (c : K) :
    ∃ σ : L ≃ₐ[K] L, σ x = x + algebraMap K L c := by
  have hs : AlgebraicIndepOn K id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set L))).mpr ht
  obtain ⟨s, hx, h⟩ := exists_isTranscendenceBasis_superset hs
  let v : s → L := Subtype.val
  let A := Algebra.adjoin K (Set.range v)
  have : IsAlgClosure A L := IsAlgClosed.isAlgClosure_of_transcendence_basis v h
  let e : MvPolynomial s K ≃ₐ[K] A := h.1.aevalEquiv
  let t : A ≃ₐ[K] A := e.symm.trans ((translateVariables s c).trans e)
  let τ := IsAlgClosure.equivOfEquiv L L t.toRingEquiv
  have htau (a : A) : τ (algebraMap A L a) = algebraMap A L (t a) :=
    IsAlgClosure.equivOfEquiv_algebraMap L L t.toRingEquiv a
  let σ : L ≃ₐ[K] L := { τ with
    commutes' := fun k ↦ by
      change τ (algebraMap K L k) = _
      rw [IsScalarTower.algebraMap_apply K A L, htau, t.commutes] }
  refine ⟨σ, ?_⟩
  let i : s := ⟨x, hx rfl⟩
  have hi : algebraMap A L (e (X i)) = x := h.1.algebraMap_aevalEquiv (X i) |>.trans
    (aeval_X v i)
  have ht' : t (e (X i)) = e (X i + C c) := by
    change e (translateVariables s c (e.symm (e (X i)))) = _
    rw [e.symm_apply_apply]
    exact congrArg e (aeval_X (R := K) (fun j : s ↦ X j + C c) i)
  change τ x = _
  rw [← hi, htau, ht', map_add, map_add, show e (C c) = algebraMap K A c from e.commutes c,
    ← IsScalarTower.algebraMap_apply]

/-- Over algebraically closed constants, only constants have finite orbit. -/
theorem mem_range_of_finite_orbit [Infinite K] [IsAlgClosed K] (x : L)
    (hf : (Set.range (fun σ : L ≃ₐ[K] L ↦ σ x)).Finite) :
    x ∈ Set.range (algebraMap K L) := by
  have ha : IsAlgebraic K x := by
    by_contra ht
    have hi : Function.Injective (fun c : K ↦ x + algebraMap K L c) :=
      fun _ _ h ↦ (algebraMap K L).injective (add_left_cancel h)
    apply Set.infinite_range_of_injective hi
    apply hf.subset
    rintro _ ⟨c, rfl⟩
    exact exists_aut_translate_of_transcendental ht c
  exact ha.isIntegral.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)

#print axioms exists_aut_translate_of_transcendental
#print axioms mem_range_of_finite_orbit

end Paper60.OggPort
