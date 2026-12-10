import TauCeti.FieldTheory.FunctionField.Hyperelliptic.BranchPlaces
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Automorphism
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.Norm
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-! The norm of a radicand with divisor divisible by three, for a hyperelliptic involution, is a
cube. This is the function-field form of "the hyperelliptic involution acts as `-1` on the
Jacobian". -/

namespace Paper60
namespace Level37

open TauCeti
open scoped IntermediateField

section NormCube

variable {K : Type*} [Field K] [Algebra ℂ K]

theorem norm_mul_cube (hF : IsFunctionField ℂ K) (x : K) (hx : Transcendental ℂ x)
    (hdeg : Module.finrank ℂ⟮x⟯ K = 2) [Algebra.IsSeparable ℂ⟮x⟯ K]
    (σ : K ≃ₐ[ℂ] K) (hσ1 : σ ≠ 1) (hσx : ∀ y : ℂ⟮x⟯, σ (y : K) = y)
    (h : K) (h0 : h ≠ 0) (hcube : ∀ P : Place ℂ K, ∃ n : ℤ, P.ord h = 3 * n) :
    ∃ u : K, σ h * h = u ^ 3 := by
  classical
  have hF0 : IsFunctionField ℂ ℂ⟮x⟯ := hx.isFunctionField_adjoin
  have hex0 : IsIntegrallyClosedIn ℂ ℂ⟮x⟯ := isIntegrallyClosedIn_of_isAlgClosed
  have hfd : FiniteDimensional ℂ⟮x⟯ K := Module.finite_of_finrank_pos (by omega)
  let z : Kˣ := Units.mk0 h h0
  choose n hn using hcube
  let D : Divisor ℂ K := Finsupp.mapRange (fun m : ℤ => m / 3) (by simp) (Divisor.principal hF z)
  have h1 : ∀ P, (Divisor.principal hF z).coeff P = 3 * n P := fun P => by
    rw [Divisor.coeff_principal]; exact hn P
  have hD : Divisor.principal hF z = (3 : ℤ) • D := by
    apply AlgebraicGeometry.WeilDivisor.ext
    intro P
    rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul]
    have h2 : D.coeff P = n P := by
      change (Divisor.principal hF z) P / 3 = n P
      have : (Divisor.principal hF z) P = 3 * n P := h1 P
      rw [this]; omega
    rw [h1, h2]
  have hnorm := Divisor.norm_principal ℂ ℂ⟮x⟯ hF0 hF z
  set E : Divisor ℂ ℂ⟮x⟯ := Divisor.norm ℂ ℂ⟮x⟯ D with hE
  have hN : Divisor.principal hF0 (Units.map (Algebra.norm ℂ⟮x⟯ : K →* ℂ⟮x⟯) z) =
      (3 : ℤ) • E := by
    rw [← hnorm, hD, map_zsmul]
  have hdegD : Divisor.degree D = 0 := by
    have := Divisor.degree_principal hF z
    rw [hD, Divisor.degree_zsmul] at this
    omega
  have hdegE : Divisor.degree E = 0 := by
    rw [hE, Divisor.degree_norm, hdegD]; simp
  have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF0 hex0
    (D := E) (by rw [genus_adjoin_simple_eq_zero, hdegE]; norm_num)
  rw [genus_adjoin_simple_eq_zero, hdegE] at hdim
  obtain ⟨v, hv⟩ := (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF0 hdegE).mp
    (by omega)
  let Nz := Units.map (Algebra.norm ℂ⟮x⟯ : K →* ℂ⟮x⟯) z
  have h3 : (3 : ℤ) • E = E + E + E := by
    rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_zsmul, add_zsmul, one_zsmul]
  have hw : Divisor.principal hF0 (Nz * (v * v * v)⁻¹) = 0 := by
    rw [Divisor.principal_mul, Divisor.principal_inv, Divisor.principal_mul,
      Divisor.principal_mul, hv, hN, h3]
    abel
  obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff hF0 hex0 _).mp hw
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 3)
  have hNz : (Nz : ℂ⟮x⟯) = (algebraMap ℂ ℂ⟮x⟯ c' * v) ^ 3 := by
    have e : ((Nz * (v * v * v)⁻¹ : (ℂ⟮x⟯)ˣ) : ℂ⟮x⟯) * ((v * v * v : (ℂ⟮x⟯)ˣ) : ℂ⟮x⟯) = Nz := by
      rw [← Units.val_mul, inv_mul_cancel_right]
    rw [← hc] at e
    have : (Nz : ℂ⟮x⟯) = algebraMap ℂ ℂ⟮x⟯ c * ((v * v * v : (ℂ⟮x⟯)ˣ) : ℂ⟮x⟯) := e.symm
    rw [this, ← hc', map_pow]; push_cast; ring
  -- the norm along the quadratic extension
  haveI : Algebra.IsQuadraticExtension ℂ⟮x⟯ K := ⟨hdeg⟩
  let σ' : K ≃ₐ[ℂ⟮x⟯] K := { σ with commutes' := fun y => hσx y }
  have hne : (1 : K ≃ₐ[ℂ⟮x⟯] K) ≠ σ' := fun he =>
    hσ1 (AlgEquiv.ext fun t => (congrArg (fun e : K ≃ₐ[ℂ⟮x⟯] K => e t) he).symm)
  have hcard : Fintype.card (K ≃ₐ[ℂ⟮x⟯] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  have huniv : (Finset.univ : Finset (K ≃ₐ[ℂ⟮x⟯] K)) = {1, σ'} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, hcard]
  have hprod := Algebra.norm_eq_prod_automorphisms ℂ⟮x⟯ h
  rw [huniv, Finset.prod_pair hne] at hprod
  refine ⟨algebraMap ℂ⟮x⟯ K (algebraMap ℂ ℂ⟮x⟯ c' * v), ?_⟩
  rw [← map_pow, ← hNz]
  change _ = algebraMap ℂ⟮x⟯ K (Algebra.norm ℂ⟮x⟯ h)
  rw [hprod]
  change σ h * h = (1 : K ≃ₐ[ℂ⟮x⟯] K) h * σ' h
  rw [mul_comm]
  rfl

end NormCube

#print axioms norm_mul_cube

end Level37
end Paper60
