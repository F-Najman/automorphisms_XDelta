import CheckOldformDegeneracyGeometry

set_option autoImplicit false

/-! The two-leg Gram matrix detects relations within a Hecke eigenspace. -/

namespace Paper60.OggPort

open ModularCurve
open scoped TensorProduct

noncomputable section

variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A nonzero scalar Gram determinant gives joint injectivity of two maps on the
given simultaneous eigenspace. The lower-left entry is expressed after applying
the diamond operator, so no inverse operator needs to be chosen. -/
theorem degeneracyCoproduct_injective_of_gram
    (A B : V →ₗ[k] W) (P Q : W →ₗ[k] V) (T D : Module.End k V)
    (c a e : k) (hc : c ≠ 0) (hdet : a ^ 2 ≠ c ^ 2 * e)
    (hAA : P.comp A = c • LinearMap.id) (hBB : Q.comp B = c • LinearMap.id)
    (hAB : P.comp B = T) (hBA : D.comp (Q.comp A) = T)
    (E : Submodule k V) (hT : ∀ x ∈ E, T x = a • x) (hD : ∀ x ∈ E, D x = e • x) :
    Function.Injective ((A.comp E.subtype).coprod (B.comp E.subtype)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  rintro ⟨x, y⟩ h
  have hxy : A (x : V) + B (y : V) = 0 := LinearMap.mem_ker.mp h
  have hP := congrArg P hxy
  have hQ := congrArg (D.comp Q) hxy
  have h₁ : c • (x : V) + a • (y : V) = 0 := by
    rw [map_add, map_zero, ← LinearMap.comp_apply, ← LinearMap.comp_apply, hAA, hAB,
      LinearMap.smul_apply, LinearMap.id_apply, hT _ y.property] at hP
    exact hP
  have h₂ : a • (x : V) + c • (e • (y : V)) = 0 := by
    rw [map_add, map_zero, LinearMap.comp_apply, LinearMap.comp_apply,
      ← LinearMap.comp_apply Q A, ← LinearMap.comp_apply D (Q.comp A), hBA,
      ← LinearMap.comp_apply Q B, hBB, LinearMap.smul_apply, LinearMap.id_apply,
      hT _ x.property, map_smul, hD _ y.property] at hQ
    exact hQ
  have h₁' : a • (y : V) = -(c • (x : V)) := eq_neg_of_add_eq_zero_right h₁
  have h₂' : c • (e • (y : V)) = -(a • (x : V)) := eq_neg_of_add_eq_zero_right h₂
  have hEq : (c ^ 2 * e) • (y : V) = (a ^ 2) • (y : V) := by
    calc
      (c ^ 2 * e) • (y : V) = c • (c • (e • (y : V))) := by simp only [pow_two, mul_smul]
      _ = c • -(a • (x : V)) := by rw [h₂']
      _ = a • -(c • (x : V)) := by simp only [smul_neg, smul_smul, mul_comm c a]
      _ = (a ^ 2) • (y : V) := by rw [← h₁', smul_smul, pow_two]
  have hy : (y : V) = 0 := by
    have hzero : (c ^ 2 * e - a ^ 2) • (y : V) = 0 := by rw [sub_smul, hEq, sub_self]
    exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hdet.symm)
  have hx : (x : V) = 0 := by
    rw [hy, smul_zero, add_zero] at h₁
    exact (smul_eq_zero.mp h₁).resolve_left hc
  exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)

#print axioms degeneracyCoproduct_injective_of_gram

end
end Paper60.OggPort
