import Check120Samples
import Paper60.SectionSeven.ResidualMatrix
import Paper60.OpusBases.W2.All
import Paper60.OpusFour.Unramified120
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-! # The two good Hecke operators on X₀(120)

The coefficients at 1 through 15, 17 and 21 give an invertible matrix for
seventeen combinations of eta quotients. The canonical divisor bound shows
that these span the whole space. The samples at the corresponding multiples
of 127 and 149 certify a simultaneous eigenbasis. -/

namespace Paper60.X120Hecke
open CongruenceSubgroup TauCeti TauCeti.RiemannSurface Paper60.Analytic
open Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin coeffLin_apply coeff_hecke)
open scoped MatrixGroups
noncomputable section

set_option maxHeartbeats 2400000

abbrev S := SH (gammaDelta 120 ⊤)
abbrev T (p : ℕ) [NeZero p] : Module.End ℂ S :=
  heckeH (gamma1_le_gammaDelta 120 ⊤) (gammaDelta_le_gamma0 120 ⊤) p

private abbrev H := Gamma0 120
private abbrev X := Analytic.Curve H
private abbrev V := SH H
local instance : H.FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 120)
local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
local instance : FiniteDimensional ℂ V := finiteDimensional_SH

private def forms (i : Fin 17) : V := ∑ j : Fin 17, (C i j : ℂ) • etaForm (etaData j)

private theorem coeff_forms (i k : Fin 17) :
    coeffLin 120 (sampleIndex k) (forms i) = (P i k : ℂ) := by
  simp only [forms, map_sum, map_smul, smul_eq_mul, (samples _ _).1, P, Int.cast_sum, Int.cast_mul]

private def extract (i : Fin 17) : V →ₗ[ℂ] ℂ :=
  ∑ k : Fin 17, (Q k i : ℂ) • coeffLin 120 (sampleIndex k)

private theorem extract_forms (i j : Fin 17) :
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

private theorem dim_le : Module.finrank ℂ V ≤ 17 := by
  have hg : Analytic.genus H = 17 := by
    change Analytic.genus (Gamma0 120) = _
    simpa only [IndependentWork.Eta105Assembly.gammaDelta_top] using OpusFour.Unramified120.base_genus
  have hgen : TauCeti.genus ℂ (MeromorphicFunction X) = 17 :=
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
  exact hle.trans ((show ∀ x : ℕ, 2 * (x : ℤ) ≤ 2 * (17 : ℤ) - 2 + 2 → x ≤ 17 by omega) _ hcl)

private def b : Module.Basis (Fin 17) ℂ V :=
  basisOfLinearIndependentOfCardEqFinrank indep
    (le_antisymm indep.fintype_card_le_finrank (by rw [Fintype.card_fin]; exact dim_le))

private theorem b_apply (i : Fin 17) : b i = forms i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank indep _) i

private theorem repr (f : V) (i : Fin 17) : b.repr f i * (scale : ℂ) = extract i f := by
  have h := congrArg (extract i) (b.sum_repr f)
  simpa [map_sum, map_smul, b_apply, extract_forms] using h

namespace P127

private abbrev U := heckeGamma0 120 127

private theorem coeff_T_forms (i k : Fin 17) :
    coeffLin 120 (sampleIndex k) (U (forms i)) = (eigen127 i : ℂ) * (P i k : ℂ) := by
  have hn : ¬127 ∣ sampleIndex k := by
    have hk : 0 < sampleIndex k ∧ sampleIndex k ≤ 21 := by unfold sampleIndex; split_ifs <;> omega
    exact fun h => (by omega : sampleIndex k < 127).not_ge (Nat.le_of_dvd hk.1 h)
  rw [coeffLin_apply, coeff_hecke (by decide : Nat.Prime 127) (by decide),
    ite_eq_right hn, add_zero, ← coeffLin_apply]
  simp only [forms, map_sum, map_smul, smul_eq_mul, (samples _ _).2.1]
  exact_mod_cast eigencert127 i k

private theorem action (j : Fin 17) : U (b j) = (eigen127 j : ℂ) • b j := by
  rw [b_apply]
  apply b.repr.injective
  ext i
  apply mul_right_cancel₀ scale_ne
  rw [repr, repr]
  simp only [extract, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    coeff_T_forms, coeff_forms, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem trace_U : LinearMap.trace ℂ V U = -16 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, action, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact_mod_cast tracecert127

private theorem ann_U : (U - 20) * (U - 2) * (U + 4) * (U + 8) * (U + 12) = 0 := by
  apply b.ext
  intro i
  have hp : ((eigen127 i : ℂ) - 20) * ((eigen127 i : ℂ) - 2) *
      ((eigen127 i : ℂ) + 4) * ((eigen127 i : ℂ) + 8) * ((eigen127 i : ℂ) + 12) = (0 : ℂ) := by
    exact_mod_cast polycert127 i
  have sub (n : ℕ) : (U - n) (b i) = ((eigen127 i : ℂ) - n) • b i := by
    rw [LinearMap.sub_apply, action, natCast_apply_eq_smul, sub_smul, Nat.cast_smul_eq_nsmul]
  have add (n : ℕ) : (U + n) (b i) = ((eigen127 i : ℂ) + n) • b i := by
    rw [LinearMap.add_apply, action, natCast_apply_eq_smul, add_smul, Nat.cast_smul_eq_nsmul]
  change ((U - (20 : ℕ)) * (U - (2 : ℕ)) * (U + (4 : ℕ)) * (U + (8 : ℕ)) * (U + (12 : ℕ))) (b i) = _
  rw [mul_apply_eq_comp, add, map_smul,
    mul_apply_eq_comp, add, map_smul,
    mul_apply_eq_comp, add, map_smul,
    mul_apply_eq_comp, sub, map_smul,
    sub, LinearMap.zero_apply, smul_smul, smul_smul, smul_smul, smul_smul]
  norm_num only [Nat.cast_ofNat]
  conv_rhs => rw [← zero_smul ℂ (b i), ← hp]
  congr 1
  ring

private theorem transfer {H' : Subgroup SL(2, ℤ)} (he : H' = H)
    (h1 : Gamma1 120 ≤ H') (h0 : H' ≤ Gamma0 120) :
    let A := heckeH h1 h0 127
    LinearMap.trace ℂ (SH H') A = -16 ∧ (A - 20) * (A - 2) * (A + 4) * (A + 8) * (A + 12) = 0 := by
  subst H'
  exact ⟨trace_U, ann_U⟩

end P127

theorem trace_T127 : LinearMap.trace ℂ S (T 127) = -16 :=
  (P127.transfer (IndependentWork.Eta105Assembly.gammaDelta_top 120)
    (gamma1_le_gammaDelta 120 ⊤) (gammaDelta_le_gamma0 120 ⊤)).1

theorem ann_T127 :
    (T 127 - 20) * (T 127 - 2) * (T 127 + 4) * (T 127 + 8) * (T 127 + 12) = 0 :=
  (P127.transfer (IndependentWork.Eta105Assembly.gammaDelta_top 120)
    (gamma1_le_gammaDelta 120 ⊤) (gammaDelta_le_gamma0 120 ⊤)).2

namespace P149

private abbrev U := heckeGamma0 120 149

private theorem coeff_T_forms (i k : Fin 17) :
    coeffLin 120 (sampleIndex k) (U (forms i)) = (eigen149 i : ℂ) * (P i k : ℂ) := by
  have hn : ¬149 ∣ sampleIndex k := by
    have hk : 0 < sampleIndex k ∧ sampleIndex k ≤ 21 := by unfold sampleIndex; split_ifs <;> omega
    exact fun h => (by omega : sampleIndex k < 149).not_ge (Nat.le_of_dvd hk.1 h)
  rw [coeffLin_apply, coeff_hecke (by decide : Nat.Prime 149) (by decide),
    ite_eq_right hn, add_zero, ← coeffLin_apply]
  simp only [forms, map_sum, map_smul, smul_eq_mul, (samples _ _).2.2]
  exact_mod_cast eigencert149 i k

private theorem action (j : Fin 17) : U (b j) = (eigen149 j : ℂ) • b j := by
  rw [b_apply]
  apply b.repr.injective
  ext i
  apply mul_right_cancel₀ scale_ne
  rw [repr, repr]
  simp only [extract, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    coeff_T_forms, coeff_forms, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem trace_U : LinearMap.trace ℂ V U = 38 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, action, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact_mod_cast tracecert149

private theorem ann_U : (U - 22) * (U - 14) * (U + 6) * (U + 10) = 0 := by
  apply b.ext
  intro i
  have hp : ((eigen149 i : ℂ) - 22) * ((eigen149 i : ℂ) - 14) *
      ((eigen149 i : ℂ) + 6) * ((eigen149 i : ℂ) + 10) = (0 : ℂ) := by
    exact_mod_cast polycert149 i
  have sub (n : ℕ) : (U - n) (b i) = ((eigen149 i : ℂ) - n) • b i := by
    rw [LinearMap.sub_apply, action, natCast_apply_eq_smul, sub_smul, Nat.cast_smul_eq_nsmul]
  have add (n : ℕ) : (U + n) (b i) = ((eigen149 i : ℂ) + n) • b i := by
    rw [LinearMap.add_apply, action, natCast_apply_eq_smul, add_smul, Nat.cast_smul_eq_nsmul]
  change ((U - (22 : ℕ)) * (U - (14 : ℕ)) * (U + (6 : ℕ)) * (U + (10 : ℕ))) (b i) = _
  rw [mul_apply_eq_comp, add, map_smul,
    mul_apply_eq_comp, add, map_smul,
    mul_apply_eq_comp, sub, map_smul,
    sub, LinearMap.zero_apply, smul_smul, smul_smul, smul_smul]
  norm_num only [Nat.cast_ofNat]
  conv_rhs => rw [← zero_smul ℂ (b i), ← hp]
  congr 1
  ring

private theorem transfer {H' : Subgroup SL(2, ℤ)} (he : H' = H)
    (h1 : Gamma1 120 ≤ H') (h0 : H' ≤ Gamma0 120) :
    let A := heckeH h1 h0 149
    LinearMap.trace ℂ (SH H') A = 38 ∧ (A - 22) * (A - 14) * (A + 6) * (A + 10) = 0 := by
  subst H'
  exact ⟨trace_U, ann_U⟩

end P149

theorem trace_T149 : LinearMap.trace ℂ S (T 149) = 38 :=
  (P149.transfer (IndependentWork.Eta105Assembly.gammaDelta_top 120)
    (gamma1_le_gammaDelta 120 ⊤) (gammaDelta_le_gamma0 120 ⊤)).1

theorem ann_T149 :
    (T 149 - 22) * (T 149 - 14) * (T 149 + 6) * (T 149 + 10) = 0 :=
  (P149.transfer (IndependentWork.Eta105Assembly.gammaDelta_top 120)
    (gamma1_le_gammaDelta 120 ⊤) (gammaDelta_le_gamma0 120 ⊤)).2

end
end Paper60.X120Hecke

#print axioms Paper60.X120Hecke.trace_T127
#print axioms Paper60.X120Hecke.ann_T127
#print axioms Paper60.X120Hecke.trace_T149
#print axioms Paper60.X120Hecke.ann_T149
