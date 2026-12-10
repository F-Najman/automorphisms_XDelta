import Paper60.Level63Frobenius
import Paper60.Level63LiftFrobenius

/-!
# Frobenius squared for the genus-nine curve of level 63

For the computed characteristic polynomial at 127, a finite group with a faithful
and equivariant action on a semisimple Frobenius representation is fixed by
Frobenius squared. Applying this result to curve automorphisms requires the
specialization and Tate-module comparison, including the geometric identification
of the computed characteristic polynomial and the faithful equivariant action.
-/

namespace Paper60.Level63Frobenius

open Polynomial

/-- Frobenius squared fixes every point of the finite group once its action is
realized faithfully on a semisimple Frobenius representation with the computed
characteristic polynomial. -/
theorem square_fixes_of_charpoly
    {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (hss : F.IsSemisimple)
    (hP : F.charpoly = frobeniusPolynomial.map (algebraMap ℤ K))
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (g : G) : σ^[2] g = g := by
  have root (x : K) (hx : (frobeniusPolynomial.map (algebraMap ℤ K)).IsRoot x) :
      aeval x frobeniusPolynomial = 0 := by
    simpa [IsRoot.def, eval_map, aeval_def] using hx
  have hsurj : Function.Surjective F := by
    rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot,
      ← Module.End.eigenspace_zero]
    by_contra h
    have h0 : F.HasEigenvalue 0 := h
    have hr := (F.hasEigenvalue_iff_isRoot_charpoly 0).mp h0
    rw [hP] at hr
    exact root_ne_zero (root 0 hr) rfl
  apply Frobenius.iterate_eq_of_finite ρ σ hss hsurj _ hfaith heq
  apply Frobenius.eigenvalueRatioBound_of_charpoly hP
  intro μ ν hμ hν _ hfinite
  exact rootOfUnity_ratio_sq_eq_one (root μ hμ) (root ν hν)
    (isOfFinOrder_iff_pow_eq_one.mp hfinite)

end Paper60.Level63Frobenius
