import Paper60.X84Hecke.Samples
import Paper60.SectionSeven.ResidualMatrix
import Paper60.OpusBases.W2.All
import Paper60.X0Batch.Genera
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-! # The 107th Hecke operator on X₀(84)

Eleven integral combinations of eta quotients have a nonsingular coefficient
matrix at indices 1 through 11. The canonical divisor bound shows that they
span the full space. The same coefficients at indices 107 through 1177 in
steps of 107 then certify all eleven eigenvalue identities.
-/

namespace Paper60.X84Hecke
open CongruenceSubgroup TauCeti TauCeti.RiemannSurface Paper60.Analytic
open Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin coeffLin_apply coeff_hecke)
open scoped MatrixGroups
noncomputable section

set_option maxHeartbeats 1600000

abbrev S := SH (gammaDelta 84 ⊤)
def T : Module.End ℂ S :=
  heckeH (gamma1_le_gammaDelta 84 ⊤) (gammaDelta_le_gamma0 84 ⊤) 107

private abbrev H := Gamma0 84
private abbrev X := Analytic.Curve H
private abbrev V := SH H
private abbrev U := heckeGamma0 84 107
local instance : H.FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 84)
local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
local instance : FiniteDimensional ℂ V := finiteDimensional_SH

private def forms (i : Fin 11) : V := ∑ j : Fin 11, (C i j : ℂ) • etaForm (etaData j)

private theorem coeff_forms (i k : Fin 11) :
    coeffLin 84 (k.val + 1) (forms i) = (P i k : ℂ) := by
  simp only [forms, map_sum, map_smul, smul_eq_mul, (samples _ _).1, P, Int.cast_sum, Int.cast_mul]

private theorem coeff_T_forms (i k : Fin 11) :
    coeffLin 84 (k.val + 1) (U (forms i)) = (eigen i : ℂ) * (P i k : ℂ) := by
  have hn : ¬107 ∣ k.val + 1 := fun h => (by omega : k.val + 1 < 107).not_ge
    (Nat.le_of_dvd (by omega) h)
  rw [coeffLin_apply, coeff_hecke (by decide : Nat.Prime 107) (by decide),
    ite_eq_right hn, add_zero, ← coeffLin_apply]
  simp only [forms, map_sum, map_smul, smul_eq_mul, (samples _ _).2]
  exact_mod_cast eigencert i k

private def extract (i : Fin 11) : V →ₗ[ℂ] ℂ :=
  ∑ k : Fin 11, (Q k i : ℂ) • coeffLin 84 (k.val + 1)

private theorem extract_forms (i j : Fin 11) :
    extract i (forms j) = if j = i then (scale : ℂ) else 0 := by
  simp only [extract, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, coeff_forms]
  simp_rw [mul_comm (Q _ _ : ℂ)]
  by_cases h : j = i
  · rw [ite_eq_left h]; exact_mod_cast (inverse j i).trans (ite_eq_left h)
  · rw [ite_eq_right h]; exact_mod_cast (inverse j i).trans (ite_eq_right h)

private theorem scale_ne : (scale : ℂ) ≠ 0 := by norm_num [scale]

private theorem indep : LinearIndependent ℂ forms := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h := congrArg (extract i) ha
  simpa [map_sum, map_smul, extract_forms, scale] using h

private theorem dim_le : Module.finrank ℂ V ≤ 11 := by
  have hg : Analytic.genus H = 11 := by
    change Analytic.genus (Gamma0 84) = _
    simpa only [IndependentWork.Eta105Assembly.gammaDelta_top] using X0Batch.genus84
  have hgen : TauCeti.genus ℂ (MeromorphicFunction X) = 11 :=
    MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
      ((analyticGenus_eq_genus (X := X)).trans hg)
  obtain ⟨D, _, hd, hm, hi, _⟩ :=
    OpusBases.W2.canonical_coordinates (H := H) (forms 0) (indep.ne_zero 0)
  rw [hg] at hd
  have hL := MeromorphicFunction.isFunctionField (X := X)
  have hex : IsIntegrallyClosedIn ℂ (MeromorphicFunction X) := isIntegrallyClosedIn_of_isAlgClosed
  have := finiteDimensional_riemannRochSpace hL D
  have hcl := Divisor.two_mul_dim_le_degree_add_two hL hex (D := D) (by rw [hd]; norm_num)
    (by rw [hd, hgen])
  rw [hd, Divisor.dim_def] at hcl
  let r : V →ₗ[ℂ] riemannRochSpace D := (OpusBases.W2.rhoLinear (forms 0)).codRestrict _ hm
  have hr : Function.Injective r := fun f g h => hi (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hr
  exact hle.trans ((show ∀ x : ℕ, 2 * (x : ℤ) ≤ 2 * (11 : ℤ) - 2 + 2 → x ≤ 11 by omega) _ hcl)

private def b : Module.Basis (Fin 11) ℂ V :=
  basisOfLinearIndependentOfCardEqFinrank indep
    (le_antisymm indep.fintype_card_le_finrank (by rw [Fintype.card_fin]; exact dim_le))

private theorem b_apply (i : Fin 11) : b i = forms i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank indep _) i

private theorem repr (f : V) (i : Fin 11) : b.repr f i * (scale : ℂ) = extract i f := by
  have h := congrArg (extract i) (b.sum_repr f)
  simpa [map_sum, map_smul, b_apply, extract_forms] using h

private theorem action (j : Fin 11) : U (b j) = (eigen j : ℂ) • b j := by
  rw [b_apply]
  apply b.repr.injective
  ext i
  apply mul_right_cancel₀ scale_ne
  rw [repr, repr]
  simp only [extract, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    coeff_T_forms, coeff_forms, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem trace_U : LinearMap.trace ℂ V U = 96 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, action, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact_mod_cast tracecert

private theorem ann_U : (U - 12) * (U - 4) * (U - 18) * (U + 6) = 0 := by
  apply b.ext
  intro i
  have hp : ((eigen i : ℂ) - 12) * ((eigen i : ℂ) - 4) * ((eigen i : ℂ) - 18) * ((eigen i : ℂ) + 6) = (0 : ℂ) := by
    exact_mod_cast polycert i
  have sub (n : ℕ) : (U - n) (b i) = ((eigen i : ℂ) - n) • b i := by
    rw [LinearMap.sub_apply, action, natCast_apply_eq_smul, sub_smul, Nat.cast_smul_eq_nsmul]
  have add (n : ℕ) : (U + n) (b i) = ((eigen i : ℂ) + n) • b i := by
    rw [LinearMap.add_apply, action, natCast_apply_eq_smul, add_smul, Nat.cast_smul_eq_nsmul]
  change ((U - (12 : ℕ)) * (U - (4 : ℕ)) * (U - (18 : ℕ)) * (U + (6 : ℕ))) (b i) = _
  rw [mul_apply_eq_comp, add, map_smul, mul_apply_eq_comp, sub, map_smul, mul_apply_eq_comp,
    sub, map_smul, sub, LinearMap.zero_apply, smul_smul, smul_smul, smul_smul]
  norm_num only [Nat.cast_ofNat]
  conv_rhs => rw [← zero_smul ℂ (b i), ← hp]
  congr 1
  ring

private theorem transfer {H' : Subgroup SL(2, ℤ)} (he : H' = H)
    (h1 : Gamma1 84 ≤ H') (h0 : H' ≤ Gamma0 84) :
    let A := heckeH h1 h0 107
    LinearMap.trace ℂ (SH H') A = 96 ∧ (A - 12) * (A - 4) * (A - 18) * (A + 6) = 0 := by
  subst H'
  exact ⟨trace_U, ann_U⟩

theorem trace_T : LinearMap.trace ℂ S T = 96 :=
  (transfer (IndependentWork.Eta105Assembly.gammaDelta_top 84)
    (gamma1_le_gammaDelta 84 ⊤) (gammaDelta_le_gamma0 84 ⊤)).1

theorem ann_T : (T - 12) * (T - 4) * (T - 18) * (T + 6) = 0 :=
  (transfer (IndependentWork.Eta105Assembly.gammaDelta_top 84)
    (gamma1_le_gammaDelta 84 ⊤) (gammaDelta_le_gamma0 84 ⊤)).2

open Polynomial in
theorem poly_T : Polynomial.aeval T ((Polynomial.X - 12) * (Polynomial.X - 4) *
    (Polynomial.X - 18) * (Polynomial.X + 6) : Polynomial ℤ) = 0 := by
  simpa only [map_mul, map_add, map_sub, map_ofNat, aeval_X] using ann_T

end
end Paper60.X84Hecke

#print axioms Paper60.X84Hecke.trace_T
#print axioms Paper60.X84Hecke.ann_T
#print axioms Paper60.X84Hecke.poly_T
