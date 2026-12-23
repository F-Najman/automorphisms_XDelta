import Paper60.SectionSeven.MediumTrace
import Paper60.SectionSeven.Trace204

/-!
# Further strict trace tests for Section 7

The good-prime trace bounds use certified Fourier coefficients and the
degeneracy images of forms at levels 14, 15, 27, 30, 32, 36, 38, 42, 45, 51 and 81.
-/

namespace Paper60.SectionSeven

open CongruenceSubgroup UpperHalfPlane TauCeti PowerSeries
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped ModularForm UpperHalfPlane

private theorem strictTrace_of_bound {N p : ℕ} [NeZero N] [NeZero p] {c : ℝ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) (hc : ((p : ℝ) + 1) ^ 2 = c)
    (h : c < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re) :
    ∃ p, p.Prime ∧ ¬ p ∣ N ∧ StrictTraceDelta N p :=
  ⟨p, hp, hpN, strictTraceDelta_of_X0 hp (strictTraceX0_of hc h)⟩

private theorem T5_fPlus38 :
    heckeGamma0 38 5 Hecke570.fPlus = (((-4 : ℤ)) : ℂ) • Hecke570.fPlus := by
  rw [Hecke570.fPlus_eq]
  apply Hecke570.eq_of_coeff38
  intro n hn
  rw [← Hecke510.coeffLin_apply 38 n (((-4 : ℤ) : ℂ) • _),
    map_smul, Hecke510.coeffLin_apply, smul_eq_mul,
    Hecke510.coeff_hecke (by norm_num) (by norm_num),
    Hecke570.coeff_comb 1 (n := 5 * n) (by omega),
    Hecke570.coeff_comb 1 (n := n) (by omega),
    Hecke570.coeff_comb 1 (n := n / 5) (by omega)]
  let a := fun i ↦ Hecke570.jetA.getD i 0 + Hecke570.jetB.getD i 0
  have check : ∀ i : Fin 11,
      a (5 * i) + (if 5 ∣ (i : ℕ) then 5 * a (i / 5) else 0) = -4 * a i := by
    decide +kernel
  have hc := check ⟨n, by omega⟩
  simp only [a] at hc
  simp only [one_mul]
  split_ifs with h
  · simp only [h, ite_true] at hc
    exact_mod_cast hc
  · simp only [h, ite_false] at hc
    exact_mod_cast hc

private theorem T13_E32 :
    heckeGamma0 32 13 Hecke3072.E32 = (((6 : ℤ)) : ℂ) • Hecke3072.E32 := by
  apply Hecke3072.eq_of_coeff32
  intro n hn
  rw [← Hecke510.coeffLin_apply 32 n (((6 : ℤ) : ℂ) • _),
    map_smul, Hecke510.coeffLin_apply, smul_eq_mul,
    Hecke510.coeff_hecke (by norm_num) (by norm_num),
    Hecke3072.coeff_E32 (n := 13 * n) (by omega),
    Hecke3072.coeff_E32 (n := n) (by omega),
    Hecke3072.coeff_E32 (n := n / 13) (by omega)]
  let a := fun i ↦ Hecke3072.jet32.getD i 0
  have check : ∀ i : Fin 9,
      a (13 * i) + (if 13 ∣ (i : ℕ) then 13 * a (i / 13) else 0) = 6 * a i := by
    decide +kernel
  have hc := check ⟨n, by omega⟩
  simp only [a] at hc
  split_ifs with h
  · simp only [h, ite_true] at hc
    exact_mod_cast hc
  · simp only [h, ite_false] at hc
    exact_mod_cast hc

open Hecke510 (Jet sparseMul mono represents represents_mono represents_sparseMul)

-- Compress the eta product before the substitution q ↦ q⁶. The existing jet
-- then covers every coefficient needed for the Sturm test at 19.
private def jet36Compressed : Jet :=
  sparseMul 1 (sparseMul 1 (sparseMul 1 (sparseMul 1 (mono 0))))

private theorem represents_jet36Compressed :
    represents jet36Compressed (pentagonalSeries ℤ ^ 4) := by
  have h := represents_sparseMul (represents_sparseMul (represents_sparseMul
    (represents_sparseMul (represents_mono 0) 1 (by norm_num)) 1 (by norm_num)) 1 (by norm_num))
    1 (by norm_num)
  convert h using 1 <;> first
  | rfl
  | simp only [pow_zero, mul_one, expand_one_apply]
    ring

private def coeff36 : ℕ → ℤ
  | 0 => 0
  | n + 1 => if 6 ∣ n then jet36Compressed.getD (n / 6) 0 else 0

private theorem coeff_E36_long {n : ℕ} (hn : n < 229) :
    (qExpansion 1 (Hecke720.E36 : ℍ → ℂ)).coeff n = (coeff36 n : ℂ) := by
  rw [Hecke720.coe_E36, Paper60.qExpansion_etaQuotient_eq_etaEulerSeries 36 _ 1 Hecke720.he36,
    coeff_map, Hecke720.etaEuler36, pow_one]
  unfold Hecke720.P6
  rw [← map_pow]
  cases n with
  | zero => simp [coeff36]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_expand]
    simp only [coeff36, Int.coe_castRingHom]
    split_ifs with h
    · congr 1
      exact (represents_jet36Compressed _ (by rw [Hecke510.L_eq]; omega)).symm
    · rfl

private theorem T19_E36 :
    heckeGamma0 36 19 Hecke720.E36 = ((8 : ℝ) : ℂ) • Hecke720.E36 := by
  apply Hecke720.eq_of_coeff36
  intro n hn
  rw [← Hecke510.coeffLin_apply 36 n (((8 : ℝ) : ℂ) • _),
    map_smul, Hecke510.coeffLin_apply, smul_eq_mul,
    Hecke510.coeff_hecke (by norm_num) (by norm_num),
    coeff_E36_long (n := 19 * n) (by omega),
    coeff_E36_long (n := n) (by omega),
    coeff_E36_long (n := n / 19) (by omega)]
  have check : ∀ i : Fin 13,
      coeff36 (19 * i) + (if 19 ∣ (i : ℕ) then 19 * coeff36 (i / 19) else 0) =
        8 * coeff36 i := by decide +kernel
  have hc := check ⟨n, by omega⟩
  simp only at hc
  split_ifs with h
  · simp only [h, ite_true] at hc
    exact_mod_cast hc
  · simp only [h, ite_false] at hc
    exact_mod_cast hc

private theorem T19_E27 :
    heckeGamma0 27 19 Hecke972.E27 = ((-7 : ℝ) : ℂ) • Hecke972.E27 := by
  apply Hecke972.eq_of_coeff27
  intro n hn
  rw [← Hecke510.coeffLin_apply 27 n (((-7 : ℝ) : ℂ) • _),
    map_smul, Hecke510.coeffLin_apply, smul_eq_mul,
    Hecke510.coeff_hecke (by norm_num) (by norm_num),
    Hecke972.coeff_E27 (n := 19 * n) (by omega),
    Hecke972.coeff_E27 (n := n) (by omega),
    Hecke972.coeff_E27 (n := n / 19) (by omega)]
  let a := fun i ↦ Hecke972.jet27.getD i 0
  have check : ∀ i : Fin 7, a (19 * i) +
      (if 19 ∣ (i : ℕ) then 19 * a (i / 19) else 0) = -7 * a i := by decide +kernel
  have hc := check ⟨n, by omega⟩
  simp only [a] at hc
  split_ifs with h
  · simp only [h, ite_true] at hc
    exact_mod_cast hc
  · simp only [h, ite_false] at hc
    exact_mod_cast hc

private theorem strictTrace324 :
    ∃ p, p.Prime ∧ ¬ p ∣ 324 ∧ StrictTraceDelta 324 p := by
  refine strictTrace_of_bound (p := 19) (by norm_num) (by decide) (c := 400) (by norm_num) ?_
  have h := (Hecke1440.trace_sq_ge_of_two_eigen (N := 324)
    (show 27 ∣ 324 by decide) (show 36 ∣ 324 by decide) (p := 19) (by norm_num) (by decide)
    Hecke972.E27_ne_zero Hecke720.E36_ne_zero T19_E27 T19_E36 (by norm_num)).1
  rw [show (324 / 27 : ℕ).divisors.card = 6 by decide,
    show (324 / 36 : ℕ).divisors.card = 3 by decide] at h
  norm_num at h
  linarith

private theorem strictTrace_from_38 {N : ℕ} [NeZero N] (h38 : 38 ∣ N) (h5 : ¬ 5 ∣ N)
    (h : 36 < 16 * (N / 38).divisors.card) :
    ∃ p, p.Prime ∧ ¬ p ∣ N ∧ StrictTraceDelta N p := by
  have hp : Nat.Prime 5 := by norm_num
  apply strictTrace_of_bound hp h5 rfl
  exact Hecke6912.gamma0_Tp_sq_gt_of_eigen_int h38 hp ((hp.coprime_iff_not_dvd).mpr h5)
    Hecke570.fPlus_ne_zero T5_fPlus38 h

open Hecke510 (F51 G51 f17L gL coeff_F51 coeff_G51 T51_F51 T51_G51)
open Hecke720 (V eigenW mem_eigenW hecke_V)
open Hecke900 (HasLead hasLead_V linearIndependent_of_lead)

set_option maxHeartbeats 600000 in
private theorem trace306 :
    64 < (LinearMap.trace ℂ (SH (Gamma0 306)) (heckeGamma0 306 7 ^ 2)).re := by
  have hF : HasLead F51 1 := by
    constructor
    · rw [coeff_F51 (by norm_num)]
      norm_num [f17L]
    · intro j hj
      interval_cases j
      rw [coeff_F51 (by norm_num)]
      norm_num [f17L]
  have hG : HasLead G51 3 := by
    constructor
    · rw [coeff_G51 (by norm_num)]
      norm_num [gL, f17L]
    · intro j hj
      interval_cases j <;> rw [coeff_G51 (by norm_num)] <;> norm_num [gL, f17L]
  let g : Fin 5 → SH (Gamma0 306) :=
    ![V 1 (by decide) F51, V 2 (by decide) F51, V 3 (by decide) F51,
      V 6 (by decide) F51, V 6 (by decide) G51]
  let exponent : Fin 5 → ℕ := ![1, 2, 3, 6, 18]
  have he : Function.Injective exponent := by decide
  have hlead : ∀ i, HasLead (g i) (exponent i) := by
    intro i
    fin_cases i <;> simp [g, exponent]
    · simpa only [mul_one] using hasLead_V (M := 51) (N := 306) 1 (by decide) hF
    · simpa only [mul_one] using hasLead_V (M := 51) (N := 306) 2 (by decide) hF
    · simpa only [mul_one] using hasLead_V (M := 51) (N := 306) 3 (by decide) hF
    · simpa only [mul_one] using hasLead_V (M := 51) (N := 306) 6 (by decide) hF
    · simpa only [show 6 * 3 = 18 by decide] using
        hasLead_V (M := 51) (N := 306) 6 (by decide) hG
  have hmem : ∀ i, g i ∈ eigenW 306 7 4 := by
    have old {d : ℕ} [NeZero d] (h : d * 51 ∣ 306) {f : SH (Gamma0 51)}
        (hf : heckeGamma0 51 7 f = (4 : ℂ) • f) : V d h f ∈ eigenW 306 7 4 := by
      rw [mem_eigenW, hecke_V _ _ (by norm_num) (by decide), hf, map_smul]
    intro i
    fin_cases i <;> simp [g]
    · exact old (d := 1) (by decide) T51_F51
    · exact old (d := 2) (by decide) T51_F51
    · exact old (d := 3) (by decide) T51_F51
    · exact old (d := 6) (by decide) T51_F51
    · exact old (d := 6) (by decide) T51_G51
  let w : Fin 5 → eigenW 306 7 4 := fun i ↦ ⟨g i, hmem i⟩
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp
    (eigenW 306 7 4).subtype (linearIndependent_of_lead g exponent he hlead)
  have : (Gamma0 306).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 306)
  have : FiniteDimensional ℂ (SH (Gamma0 306)) := finiteDimensional_SH
  have hdim : 5 ≤ Module.finrank ℂ (eigenW 306 7 4) := by
    simpa using hw.fintype_card_le_finrank
  have hdimReal : (5 : ℝ) ≤ Module.finrank ℂ (eigenW 306 7 4) := by exact_mod_cast hdim
  have h := (Hecke1440.trace_sq_ge_sum_eigen (N := 306) (p := 7) (by decide) {4}).1
  norm_num at h
  rw [show ((4 : ℝ) : ℂ) = 4 by norm_num] at h
  linarith

/-- Index-one residual levels with a strict trace certificate in this module. -/
def extraTraceLevels : List ℕ :=
  [224, 228, 243, 252, 304, 306, 324, 336, 342, 360, 378, 384, 408, 432, 450, 480]

/-- Every level on the list satisfies the strict trace test at a good prime. -/
theorem extraTrace {N : ℕ} (h : N ∈ extraTraceLevels) :
    ∃ p, p.Prime ∧ ¬ p ∣ N ∧ StrictTraceDelta N p := by
  simp only [extraTraceLevels, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact strictTrace_of_bound (p := 3) (by norm_num) (by decide) (by norm_num)
      (Hecke784.gamma0_T3_sq_gt_of_14 224 (by decide) (by decide) (by decide))
  · exact strictTrace_from_38 (by decide) (by decide) (by decide)
  · exact strictTrace_of_bound (p := 2) (by norm_num) (by decide) (by norm_num)
      (Hecke567.gamma0_T2_sq_gt_of_81 243 (by decide) (by decide) (by decide))
  · exact strictTrace_of_bound (p := 13) (by norm_num) (by decide) (by norm_num)
      (Hecke756.gamma0_T13_sq_gt_of_42_14 252 (by decide))
  · exact strictTrace_from_38 (by decide) (by decide) (by decide)
  · exact strictTrace_of_bound (p := 7) (by norm_num) (by decide) (by norm_num) trace306
  · exact strictTrace324
  · exact strictTrace_of_bound (p := 13) (by norm_num) (by decide) (by norm_num)
      (Hecke756.gamma0_T13_sq_gt_of_42_14 336 (by decide))
  · exact strictTrace_from_38 (by decide) (by decide) (by decide)
  · exact strictTrace_of_bound (p := 7) (by norm_num) (by decide) (by norm_num)
      (Hecke600.gamma0_T7_sq_gt_of_30 360 (by decide))
  · refine strictTrace_of_bound (p := 13) (by norm_num) (by decide) (c := 196) (by norm_num) ?_
    have h := (Hecke1440.trace_sq_ge_of_two_eigen (N := 378)
      (show 42 ∣ 378 by decide) (show 27 ∣ 378 by decide) (p := 13) (by norm_num) (by decide)
      Hecke504.F42_ne_zero Hecke972.E27_ne_zero Hecke504.T13_F42_real
      Hecke972.T27_E27_real (by norm_num)).1
    rw [show (378 / 42 : ℕ).divisors.card = 3 by decide,
      show (378 / 27 : ℕ).divisors.card = 4 by decide] at h
    norm_num at h
    linarith
  · apply strictTrace_of_bound (p := 13) (by norm_num) (by decide) rfl
    exact Hecke6912.gamma0_Tp_sq_gt_of_eigen_int (show 32 ∣ 384 by decide)
      (by norm_num) (by decide) Hecke3072.E32_ne_zero T13_E32 (by decide)
  · refine strictTrace_of_bound (p := 7) (by norm_num) (by decide) (c := 64) (by norm_num) ?_
    have h := Trace204.trace_bound_of_dvd51 (N := 408) (by decide) (by decide) (by decide)
    rw [show (408 / 51 : ℕ).divisors.card = 4 by decide] at h
    norm_num at h
    linarith
  · exact strictTrace_of_bound (p := 7) (by norm_num) (by decide) (by norm_num)
      (Hecke720.gamma0_T7_sq_gt_of_36 432 (by decide) (by decide) (by decide))
  · refine strictTrace_of_bound (p := 11) (by norm_num) (by decide) (c := 144) (by norm_num) ?_
    have h := MediumTrace.gamma0_T11_sq_ge_of_15_45 450 (by decide) (by decide)
    rw [show (450 / 15 : ℕ).divisors.card = 8 by decide,
      show (450 / 45 : ℕ).divisors.card = 4 by decide] at h
    norm_num at h
    linarith
  · exact strictTrace_of_bound (p := 7) (by norm_num) (by decide) (by norm_num)
      (Hecke600.gamma0_T7_sq_gt_of_30 480 (by decide))

end Paper60.SectionSeven
