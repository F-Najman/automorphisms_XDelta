import Paper60.Hecke127Diamond.Abstract
import Paper60.Level63FrobeniusDescent

/-! # Centrality of the diamond from the Frobenius calculation at 127

This combines `Paper60.Level63Frobenius.square_fixes_of_charpoly` with the commutation
criterion. All hypotheses about the Frobenius representation are explicit inputs: semisimplicity,
the characteristic polynomial, a faithful action with Frobenius-twisted equivariance, the
Eichler–Shimura relation with a commuting Hecke operator `H`, and the identity expressing the
diamond `ρ δ` through `H²`. Their verification on the Tate module of the special fibre is not
part of this file. -/

namespace Paper60.Level63.Hecke127Diamond

open Polynomial Paper60.Level63Frobenius

/-- Frobenius-twisted equivariance and the squared Frobenius action fixing every group element
give commutation with the square of Frobenius. -/
theorem commute_frobenius_sq_of_equivariant {K V G : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Group G] (F : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (heq : ∀ g, F * ρ g = ρ (σ g) * F) (g : G) (hg : σ^[2] g = g) :
    Commute (ρ g) (F ^ 2) := by
  have h : F ^ 2 * ρ g = ρ (σ (σ g)) * F ^ 2 := by
    rw [pow_two, mul_assoc, heq, ← mul_assoc, heq, mul_assoc]
  rw [show σ (σ g) = σ^[2] g from rfl, hg] at h
  exact h.symm

/-- If the Frobenius representation has the computed characteristic polynomial and satisfies the
Hecke relations at 127, then every group element commutes with the one whose image is the
diamond. -/
theorem diamond_central_of_frobenius {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F H : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G) (δ : G)
    (hss : F.IsSemisimple)
    (hP : F.charpoly = frobeniusPolynomial.map (algebraMap ℤ K))
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 127 = 0)
    (hD : (24576 : K) • (1 - ρ δ) = H ^ 2 * (H ^ 2 - 64)) (g : G) : Commute g δ := by
  have root (x : K) (hx : (frobeniusPolynomial.map (algebraMap ℤ K)).IsRoot x) :
      aeval x frobeniusPolynomial = 0 := by
    simpa [IsRoot.def, eval_map, aeval_def] using hx
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, ← Module.End.eigenspace_zero]
    by_contra h
    have h0 : F.HasEigenvalue 0 := h
    have hr := (F.hasEigenvalue_iff_isRoot_charpoly 0).mp h0
    rw [hP] at hr
    exact root_ne_zero (root 0 hr) rfl
  have hF : IsUnit F :=
    (Module.End.isUnit_iff F).mpr ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hcomm := commute_frobenius_sq_of_equivariant F ρ σ heq g
    (square_fixes_of_charpoly F ρ σ hss hP hfaith heq g)
  have hc := commute_of_commute_frobenius_sq hF hFH hq hD hcomm
  apply hfaith
  rw [map_mul, map_mul]
  exact hc.eq

end Paper60.Level63.Hecke127Diamond
