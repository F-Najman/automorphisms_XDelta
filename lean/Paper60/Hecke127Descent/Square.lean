import Paper60.Hecke127Descent.Annihilator
import Paper60.Hecke127Diamond.Result

/-! # Frobenius squared at 127 from the cubic Hecke relation

`square_of_hecke127` is the descent step of Proposition 9.1 with the hypotheses of semisimplicity
and the exact degree-18 characteristic polynomial removed. The relation F² − HF + 127 = 0 with a
commuting H satisfying H(H − 8)(H + 16) = 0 gives semisimplicity (`semisimple_of_hecke127`).
Every eigenvalue of F is then a root of the separable sextic, hence of
`Level63Frobenius.frobeniusPolynomial`. That is all the ratio bound uses. -/

namespace Paper60.Level63.Hecke127Descent

open Polynomial Module HeckeAt127 Level63Frobenius Hecke127Diamond

section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- The sextic divides the Frobenius polynomial: the product of the three quadratics, times
the remaining factors. -/
theorem aeval_frobeniusPolynomial_eq (a : K) :
    aeval a frobeniusPolynomial = eval a (sextic K) *
      ((a ^ 2 - 8 * a + 127) * (a ^ 2 + 127) ^ 2 * (a ^ 2 + 16 * a + 127) ^ 3) := by
  have hP : frobeniusPolynomial = (X ^ 2 - C 8 * X + C 127) ^ 2 * (X ^ 2 - C 0 * X + C 127) ^ 3 *
      (X ^ 2 - C (-16) * X + C 127) ^ 4 := rfl
  rw [hP]
  simp only [sextic, map_mul, map_pow, map_sub, map_add, aeval_X, aeval_C, eval_mul, eval_pow,
    eval_add, eval_sub, eval_X, eval_ofNat, algebraMap_int_eq, Int.coe_castRingHom]
  push_cast
  ring

omit [CharZero K] in
/-- Every eigenvalue of F is a root of the Frobenius polynomial. -/
theorem aeval_frobeniusPolynomial_of_hasEigenvalue (F H : Module.End K V) (hFH : Commute F H)
    (hq : F ^ 2 - H * F + 127 = 0) (hc : H * (H - 8) * (H + 16) = 0) {μ : K}
    (hμ : F.HasEigenvalue μ) : aeval μ frobeniusPolynomial = 0 := by
  obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
  have hs := Module.End.aeval_apply_of_mem_apply_eq_smul (p := sextic K)
    (Module.End.mem_eigenspace_iff.mp hx)
  rw [aeval_sextic_eq_zero F H hFH hq hc, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hs
  rw [aeval_frobeniusPolynomial_eq, hs.resolve_right hx0, zero_mul]

/-- F is injective: 0 is not a root of the Frobenius polynomial. -/
theorem injective_of_hecke127 (F H : Module.End K V) (hFH : Commute F H)
    (hq : F ^ 2 - H * F + 127 = 0) (hc : H * (H - 8) * (H + 16) = 0) :
    Function.Injective F := by
  rw [← LinearMap.ker_eq_bot, ← Module.End.eigenspace_zero]
  by_contra h
  exact root_ne_zero (aeval_frobeniusPolynomial_of_hasEigenvalue F H hFH hq hc h) rfl

/-- The ratio bound with d = 2. -/
theorem eigenvalueRatioBound_of_hecke127 [FiniteDimensional K V] (F H : Module.End K V)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 127 = 0) (hc : H * (H - 8) * (H + 16) = 0) :
    Frobenius.EigenvalueRatioBound F 2 := fun _ _ hμ hν _ hfinite ↦
  rootOfUnity_ratio_sq_eq_one (aeval_frobeniusPolynomial_of_hasEigenvalue F H hFH hq hc hμ)
    (aeval_frobeniusPolynomial_of_hasEigenvalue F H hFH hq hc hν)
    (isOfFinOrder_iff_pow_eq_one.mp hfinite)

end

/-- **Frobenius squared from the cubic Hecke relation.** A finite group acting faithfully and
Frobenius-equivariantly is fixed by Frobenius squared. Neither semisimplicity nor the
characteristic polynomial of F is assumed. -/
theorem square_of_hecke127 {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F H : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 127 = 0) (hc : H * (H - 8) * (H + 16) = 0)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F) (g : G) :
    σ^[2] g = g := by
  have hinj := injective_of_hecke127 F H hFH hq hc
  exact Frobenius.iterate_eq_of_finite ρ σ (semisimple_of_hecke127 F H hFH hq hc)
    (LinearMap.injective_iff_surjective.mp hinj)
    (eigenvalueRatioBound_of_hecke127 F H hFH hq hc) hfaith heq g

/-- **Centrality of the diamond from the cubic Hecke relation.** -/
theorem diamond_central_of_hecke127 {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F H : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G) (δ : G)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 127 = 0) (hc : H * (H - 8) * (H + 16) = 0)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (hD : (24576 : K) • (1 - ρ δ) = H ^ 2 * (H ^ 2 - 64)) (g : G) : Commute g δ := by
  have hinj := injective_of_hecke127 F H hFH hq hc
  have hF : IsUnit F :=
    (Module.End.isUnit_iff F).mpr ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hcomm := commute_frobenius_sq_of_equivariant F ρ σ heq g
    (square_of_hecke127 F H ρ σ hFH hq hc hfaith heq g)
  have hcD := commute_of_commute_frobenius_sq hF hFH hq hD hcomm
  apply hfaith
  rw [map_mul, map_mul]
  exact hcD.eq

/-- The square conclusion from the quadratic relation H(H − 8) = 0. -/
theorem square_of_hecke127_quadratic {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F H : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 127 = 0) (h2 : H * (H - 8) = 0)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F) (g : G) :
    σ^[2] g = g :=
  square_of_hecke127 F H ρ σ hFH hq (by rw [h2, zero_mul]) hfaith heq g

/-- On S₂(Γ₀(63)) the Hecke operator at 127 satisfies T₀(T₀ − 8) = 0. -/
theorem quadratic_T0 : T0 * (T0 - 8) = 0 := by
  have hv : ∀ i : Fin 5, heckeEigenvalue (plusIdx i) = 0 ∨ heckeEigenvalue (plusIdx i) = 8 := by
    decide
  refine basis0.ext fun j ↦ ?_
  have h : T0 (basis0 j) = (heckeEigenvalue (plusIdx j) : ℂ) • basis0 j := by
    apply pullback_injective
    rw [pullback_T0, map_smul, pullback_basis0, T_eigenBasis]
  have h8 : (T0 - 8) (basis0 j) = ((heckeEigenvalue (plusIdx j) : ℂ) - 8) • basis0 j := by
    rw [LinearMap.sub_apply, h, sub_smul, ofNat_smul_eq_nsmul (R := ℂ)]
    rfl
  change T0 ((T0 - 8) (basis0 j)) = 0
  rw [h8, map_smul, h, smul_smul]
  rcases hv j with h0 | h8'
  · simp [h0]
  · simp [h8']

end Paper60.Level63.Hecke127Descent
