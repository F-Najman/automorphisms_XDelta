import Paper60.OpusBases.X69.Forms
import Paper60.OpusBases.W2.All
import Paper60.X0Batch.Cover69
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-! # T₁₇ and T₄₁ on the weight-two cusp forms for Γ₀(69)

The seven samples used to prove independence of the forms `X69.y` also
determine each of their Hecke images. The largest coefficient required
is at index 41 · 7 = 287. The entries in each column of the integral
matrices below are the coefficients of the image of one basis vector.
-/

namespace Paper60.X69Hecke

open TauCeti TauCeti.RiemannSurface Paper60.IndependentWork.HeckeInclusion
open Paper60.OpusBases.X69 UpperHalfPlane ModularForm HeckeRing.GL2
open scoped MatrixGroups UpperHalfPlane

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section

abbrev S := SH (gammaDelta 69 ⊤)
abbrev T (p : ℕ) [NeZero p] : Module.End ℂ S :=
  heckeH (gamma1_le_gammaDelta 69 ⊤) (gammaDelta_le_gamma0 69 ⊤) p

private abbrev X := Analytic.Curve H

local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
local instance : FiniteDimensional ℂ S := finiteDimensional_SH

private theorem indep : LinearIndependent ℂ y :=
  LinearIndependent.of_comp CuspForm.toModularFormₗ y_independent

private theorem dim_le : Module.finrank ℂ S ≤ 7 := by
  have hg : Analytic.genus H = 7 := X0Batch.Cover69.base_genus
  have hgen : TauCeti.genus ℂ (MeromorphicFunction X) = 7 :=
    MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
      ((analyticGenus_eq_genus (X := X)).trans hg)
  obtain ⟨D, _, hd, hm, hi, _⟩ :=
    OpusBases.W2.canonical_coordinates (H := H) (y 0) (indep.ne_zero 0)
  rw [hg] at hd
  have hL := MeromorphicFunction.isFunctionField (X := X)
  have he : IsIntegrallyClosedIn ℂ (MeromorphicFunction X) := isIntegrallyClosedIn_of_isAlgClosed
  have := finiteDimensional_riemannRochSpace hL D
  have hcl := Divisor.two_mul_dim_le_degree_add_two hL he (D := D) (by rw [hd]; norm_num)
    (by rw [hd, hgen])
  rw [hd, Divisor.dim_def] at hcl
  let r : S →ₗ[ℂ] riemannRochSpace D := (OpusBases.W2.rhoLinear (y 0)).codRestrict _ hm
  have hr : Function.Injective r := fun f g h => hi (congrArg Subtype.val h)
  exact (LinearMap.finrank_le_finrank_of_injective hr).trans
    ((show ∀ x : ℕ, 2 * (x : ℤ) ≤ 2 * (7 : ℤ) - 2 + 2 → x ≤ 7 by omega) _ hcl)

private def basis : Module.Basis (Fin 7) ℂ S :=
  basisOfLinearIndependentOfCardEqFinrank indep
    (le_antisymm indep.fintype_card_le_finrank (by rw [Fintype.card_fin]; exact dim_le))

private theorem basis_apply (i : Fin 7) : basis i = y i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank indep _) i

private def coeff (m : ℕ) : S →ₗ[ℂ] ℂ := (cf 2 m).comp CuspForm.toModularFormₗ

private theorem coeff_basis (m : ℕ) (hm : m < 301) (i : Fin 7) :
    coeff m (basis i) = (jy i m : ℂ) := by
  rw [basis_apply]
  exact tab_y i m hm

private theorem coeff_hecke (p : ℕ) [NeZero p] (hp : p.Prime) (m : ℕ) (hm : ¬ p ∣ m) (f : S) :
    coeff m (T p f) = coeff (p*m) f := by
  let h1 := gamma1_le_gammaDelta 69 ⊤
  change (qExpansion 1 (resH h1 (T p f) : ℍ → ℂ)).coeff m =
    (qExpansion 1 (resH h1 f : ℍ → ℂ)).coeff (p*m)
  rw [T, resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (resH h1 f) m
  norm_num [heckeTCuspNat, hm] at he ⊢
  exact he

private def extract (i : Fin 7) : S →ₗ[ℂ] ℂ :=
  ∑ k : Fin 7, (yInv k i : ℂ) • coeff (ySample k)

private theorem extract_basis (i j : Fin 7) :
    extract i (basis j) = if j = i then (4 : ℂ) else 0 := by
  simp only [extract, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    coeff_basis _ (ySample_lt _)]
  simp_rw [mul_comm (yInv _ _ : ℂ)]
  by_cases h : j = i
  · rw [ite_eq_left h]; exact_mod_cast (yCheck j i).trans (ite_eq_left h)
  · rw [ite_eq_right h]; exact_mod_cast (yCheck j i).trans (ite_eq_right h)

private theorem eq_zero_of_samples (f : S) (h : ∀ k, coeff (ySample k) f = 0) : f = 0 := by
  apply basis.repr.injective
  ext i
  have he := congrArg (extract i) (basis.sum_repr f)
  have hn : extract i f = 0 := by simp [extract, h]
  rw [hn] at he
  simp only [map_sum, map_smul, extract_basis] at he
  simpa using he

private abbrev Mat (R : Type) := Matrix (Fin 7) (Fin 7) R

private theorem matrix_of_samples (p : ℕ) [NeZero p] (hp : p.Prime)
    (hn : ∀ k, ¬ p ∣ ySample k) (hb : ∀ k, p * ySample k < 301) (M : Mat ℤ)
    (hs : ∀ i k, ∑ j, M j i * jy j (ySample k) = jy i (p * ySample k)) :
    LinearMap.toMatrixAlgEquiv basis (T p) = (Int.castRingHom ℂ).mapMatrix M := by
  have act (i : Fin 7) : T p (basis i) = ∑ j, (M j i : ℂ) • basis j := by
    rw [← sub_eq_zero]
    apply eq_zero_of_samples
    intro k
    rw [map_sub, sub_eq_zero, coeff_hecke p hp _ (hn k), coeff_basis _ (hb k), map_sum]
    simp only [map_smul, smul_eq_mul, coeff_basis _ (ySample_lt k)]
    exact_mod_cast (hs i k).symm
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply, act]
  exact congrFun (basis.repr_sum_self (fun k => (M k j : ℂ))) i

private def M17 : Mat ℤ := !![
  4, 0, 0, 0, 0, 0, 0;
  0, 0, -2, 0, -2, -1, 0;
  0, -2, -2, 0, 0, 3, 0;
  0, 2, 0, 2, 2, 1, -2;
  0, -4, -4, 0, -4, -1, 0;
  0, 0, 8, 0, 4, 2, 0;
  0, 0, 6, -2, 0, -3, 4]

private def M41 : Mat ℤ := !![
  2, 0, 0, 0, 0, 0, 0;
  0, -2, 1, 0, -1, -3, 0;
  0, 3, 2, 0, 7, 4, 0;
  0, 1, -5, -1, 1, 3, -4;
  0, 1, 7, 0, -4, -5, 0;
  0, -10, 0, 0, -2, 2, 0;
  0, -7, 1, -4, -7, -4, 3]

private theorem matrix17 :
    LinearMap.toMatrixAlgEquiv basis (T 17) = (Int.castRingHom ℂ).mapMatrix M17 :=
  matrix_of_samples _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem matrix41 :
    LinearMap.toMatrixAlgEquiv basis (T 41) = (Int.castRingHom ℂ).mapMatrix M41 :=
  matrix_of_samples _ (by decide) (by decide) (by decide) _ (by decide +kernel)

theorem trace_T17 : LinearMap.trace ℂ S (T 17) = 6 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ basis]
  change (LinearMap.toMatrixAlgEquiv basis (T 17)).trace = _
  rw [matrix17, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace,
    show M17.trace = 6 by decide +kernel, map_ofNat]

theorem trace_T41 : LinearMap.trace ℂ S (T 41) = 2 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ basis]
  change (LinearMap.toMatrixAlgEquiv basis (T 41)).trace = _
  rw [matrix41, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace,
    show M41.trace = 2 by decide +kernel, map_ofNat]

private theorem ann17 :
    (M17 - 4) * (M17^2 - 6*M17 + 4) * (M17^2 + 10*M17 + 20) = 0 := by
  decide +kernel

private theorem ann41 :
    (M41 - 2) * (M41^2 - 2*M41 - 19) * (M41^2 + 4*M41 - 76) = 0 := by
  decide +kernel

theorem ann_T17 :
    (T 17 - 4) * (T 17^2 - 6*T 17 + 4) * (T 17^2 + 10*T 17 + 20) = 0 := by
  apply (LinearMap.toMatrixAlgEquiv basis).injective
  have h := congrArg (Int.castRingHom ℂ).mapMatrix ann17
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_zero, matrix17] at h ⊢
  exact h

theorem ann_T41 :
    (T 41 - 2) * (T 41^2 - 2*T 41 - 19) * (T 41^2 + 4*T 41 - 76) = 0 := by
  apply (LinearMap.toMatrixAlgEquiv basis).injective
  have h := congrArg (Int.castRingHom ℂ).mapMatrix ann41
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_zero, matrix41] at h ⊢
  exact h

end
end Paper60.X69Hecke

#print axioms Paper60.X69Hecke.trace_T17
#print axioms Paper60.X69Hecke.trace_T41
#print axioms Paper60.X69Hecke.ann_T17
#print axioms Paper60.X69Hecke.ann_T41
