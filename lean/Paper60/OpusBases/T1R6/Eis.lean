import Paper60.NextCountsWork.L21Checks
import Paper60.NearHurwitzWork.L28Genus

/-! # Weight-one Eisenstein series of level `28` with a sextic character mod `7`

`χ = Paper60.L21.χ` is the Dirichlet character mod `7` with `χ(3) = ζ₆ = 1 + ω`,
`ω = (-1 + √-3)/2`.  For odd `j` and `t ∈ {1, 2, 4}`, `E j t = 14 · E₁^{1, χʲ}(t τ)` is a
weight-one form on `Γ₁(28)` whose `q`-expansion has coefficients in `ℤ[ω]`, given by the table
`Paper60.L21.tabE j t`.  Under `γ ∈ Γ_Δ(28)`, `Δ = {±1, ±13}`, it is multiplied by the sign
`χʲ(d) = ±1` (the residues `1, 13, 15, 27` of `Δ` are `±1` modulo `7`). -/

namespace Paper60.OpusBases.T1R6

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti Paper60.L21
open scoped MatrixGroups ModularForm

noncomputable section

/-- The subgroup `Γ_Δ(28)`, `Δ = {±1, ±13}` (Table 1, row 6). -/
abbrev H : Subgroup SL(2, ℤ) := NearHurwitzWork.L28.H

abbrev G1 : Subgroup (GL (Fin 2) ℝ) := (Gamma1 28).map (mapGL ℝ)

theorem dvd_t (t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 4) : t * (1 * 7) ∣ 28 := by
  rcases ht with rfl | rfl | rfl <;> decide

/-- `E j t = 14 · E₁^{1, χʲ}(t τ)`. -/
def E (j t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 4) : ModularForm G1 1 :=
  (14 : ℂ) • normalizedCharE1MFRaise (1 : DirichletCharacter ℂ 1) (χ ^ j) t (dvd_t t ht)

theorem coeff_E (j t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 4) (hj : j % 2 = 1) (hj6 : j % 6 ≠ 0)
    (n : ℕ) : (qExpansion 1 (E j t ht)).coeff n = toC (tabE j t n) := by
  have hj0 : j ≠ 0 := by omega
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * (χ ^ j) (-1) = -1 := by
    rw [χpow_neg_one j hj, MulChar.one_apply (isUnit_one.neg)]; ring
  have hprim := χpow_isPrimitive j hj6
  rw [E, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 28), PowerSeries.coeff_smul, smul_eq_mul, tabE]
  by_cases hn : n = 0
  · subst hn
    rw [qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _ hpar hprim, ite_eq_left rfl]
    simp only [show (7 : ℕ) ≠ 1 by norm_num, ite_false, zero_add, ite_true]
    have hB : (χ ^ j).generalizedBernoulli 1 =
        (∑ a ∈ Finset.range 7, (a : ℂ) * toC (chiW j a)) / 7 := by
      rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one (χpow_ne_one j hj6),
        Finset.sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e1 : (χ ^ j) a = toC (chiW j (ZMod.val a)) := by
        rw [← χpow_natCast j hj0, ZMod.natCast_zmod_val]
      rw [e1, map_div₀, map_natCast, map_natCast]
      show toC (chiW j (ZMod.val a)) * (((ZMod.val a : ℕ) : ℂ) / ((7 : ℕ) : ℂ)) =
        ((ZMod.val a : ℕ) : ℂ) * toC (chiW j (ZMod.val a)) / 7
      push_cast
      ring
    rw [hB, c0W, map_neg, map_sum]
    simp_rw [map_nsmul, nsmul_eq_mul]
    ring
  · rw [qExpansion_normalizedCharE1MFRaise_coeff _ _ _ hpar hprim hn, ite_eq_right hn]
    by_cases hdvd : t ∣ n
    · rw [ite_eq_left hdvd, ite_eq_left (Nat.mod_eq_zero_of_dvd hdvd),
        DirichletCharacter.twistedDivisorSum_apply, map_nsmul, nsmul_eq_mul, divW, map_sum,
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul,
        pow_zero, mul_one, χpow_natCast j hj0]
      push_cast
      ring
    · rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd (Nat.dvd_of_mod_eq_zero h)), map_zero, mul_zero]

/-! ### Transformation under `Γ_Δ(28)` -/

/-- The sign `χ(d) = ±1` of `γ ∈ Γ_Δ(28)`. -/
def sgn (γ : SL(2, ℤ)) : ℂ := if ((γ 1 1 : ℤ) : ZMod 7) = 1 then 1 else -1

theorem sgn_sq (γ : SL(2, ℤ)) : sgn γ ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem slash_E (j t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 4) (hj : j % 2 = 1) (γ : SL(2, ℤ))
    (hγ : γ ∈ H) : ⇑(E j t ht) ∣[(1 : ℤ)] mapGL ℝ γ = sgn γ • ⇑(E j t ht) := by
  have hγ0 : γ ∈ Gamma0 28 := NearHurwitzWork.L28.H_le hγ
  let g : Gamma0 28 := ⟨γ, hγ0⟩
  have hmem := (modFormCharSpace 1 _).smul_mem (14 : ℂ)
    (normalizedCharE1MFRaise_mem_modFormCharSpace (1 : DirichletCharacter ℂ 1) (χ ^ j)
      (dvd_t t ht))
  have h1 := coe_diamondOp 1 ((Gamma0Map 28).toHomUnits g) g rfl (E j t ht)
  change ⇑(E j t ht) ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [← h1, E, diamondOp_apply_of_mem_modFormCharSpace 1 _ _ hmem, FunLike.coe_smul]
  congr 1
  rw [MulChar.coe_toUnitHom, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul]
  have hd : (((Gamma0Map 28).toHomUnits g : (ZMod 28)ˣ) : ZMod 28) = ((γ 1 1 : ℤ) : ZMod 28) :=
    rfl
  rw [hd, ZMod.cast_intCast (by norm_num : 7 ∣ 28)]
  have hsq : ((γ 1 1 : ℤ) : ZMod 7) ^ 2 = 1 := by
    have key : ∀ x : ZMod 28, x ∈ NearHurwitzWork.L28.S28 →
        (ZMod.castHom (by norm_num : 7 ∣ 28) (ZMod 7) x) ^ 2 = 1 := by decide
    have h := key _ ((NearHurwitzWork.L28.mem_H_iff γ).mp hγ).2
    simpa using h
  have hcases : ∀ x : ZMod 7, x ^ 2 = 1 → x = 1 ∨ x = -1 := by decide
  unfold sgn
  rcases hcases _ hsq with h | h
  · rw [h, ite_eq_left rfl, MulChar.map_one]
  · rw [h, ite_eq_right (by decide), χpow_neg_one j hj]

end

end Paper60.OpusBases.T1R6

#print axioms Paper60.OpusBases.T1R6.coeff_E
#print axioms Paper60.OpusBases.T1R6.slash_E
