import Paper60.CharacterHeckeWork.ResidualTraceAssembly.Result

/-!
# The level-204 trace bound

Both level-51 forms have Hecke eigenvalue 4 at 7. Their degeneracy images have
leading exponents `d` and `3 * d`. These exponents are distinct when the level
ratio is prime to 3, giving a trace bound on each such target level.
-/

namespace Paper60.SectionSeven.Trace204

open CongruenceSubgroup UpperHalfPlane TauCeti
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510
  (F51 G51 f17L gL coeff_F51 coeff_G51 T51_F51 T51_G51)
open Paper60.CharacterHeckeWork.Hecke720
  (V eigenW mem_eigenW hecke_V dvd_of_mem_divisors_div)
open Paper60.CharacterHeckeWork.Hecke900
  (HasLead hasLead_V linearIndependent_of_lead)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
  (StrictTraceX0 StrictTraceDelta strictTraceX0_of strictTraceDelta_of_X0)

noncomputable section

private theorem lead_F51 : HasLead F51 1 := by
  constructor
  · rw [coeff_F51 (by norm_num)]
    norm_num [f17L]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    rw [coeff_F51 (by norm_num)]
    norm_num [f17L]

private theorem lead_G51 : HasLead G51 3 := by
  constructor
  · rw [coeff_G51 (by norm_num)]
    norm_num [gL, f17L]
  · intro j hj
    interval_cases j <;> rw [coeff_G51 (by norm_num)] <;> norm_num [gL, f17L]

/-- At each level divisible by 51 whose ratio to 51 is prime to 3, each divisor
of the ratio gives two independent eigenforms of eigenvalue 4 at the good prime 7. -/
theorem finrank_eigenvalue_four_ge {N : ℕ} [NeZero N] (h51 : 51 ∣ N)
    (h3 : ¬3 ∣ N / 51) (h7 : Nat.Coprime 7 N) :
    2 * (N / 51).divisors.card ≤ Module.finrank ℂ (eigenW N 7 4) := by
  classical
  let D := (N / 51).divisors
  let g : D ⊕ D → SH (Gamma0 N) := Sum.elim
    (fun d ↦ V (d : ℕ) (dvd_of_mem_divisors_div h51 d) F51)
    (fun d ↦ V (d : ℕ) (dvd_of_mem_divisors_div h51 d) G51)
  let exponent : D ⊕ D → ℕ := Sum.elim (fun d ↦ (d : ℕ)) (fun d ↦ (d : ℕ) * 3)
  have noThree (d : D) : ¬3 ∣ (d : ℕ) :=
    fun hd ↦ h3 (dvd_trans hd (Nat.dvd_of_mem_divisors d.property))
  have hexponent : Function.Injective exponent := by
    rintro (d | d) (e | e) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change (d : ℕ) = (e : ℕ) * 3 at h
      exact (noThree d (h ▸ dvd_mul_left 3 (e : ℕ))).elim
    · change (d : ℕ) * 3 = (e : ℕ) at h
      exact (noThree e (h ▸ dvd_mul_left 3 (d : ℕ))).elim
    · change (d : ℕ) * 3 = (e : ℕ) * 3 at h
      exact congrArg Sum.inr (Subtype.ext (by omega))
  have hlead : ∀ i, HasLead (g i) (exponent i) := by
    rintro (d | d)
    · simpa only [g, exponent, Sum.elim_inl, mul_one] using
        hasLead_V (d : ℕ) (dvd_of_mem_divisors_div h51 d) lead_F51
    · exact hasLead_V (d : ℕ) (dvd_of_mem_divisors_div h51 d) lead_G51
  have heigen : ∀ i, g i ∈ eigenW N 7 4 := by
    rintro (d | d)
    · change V _ _ F51 ∈ _
      rw [mem_eigenW, hecke_V _ _ (by norm_num) h7, T51_F51, map_smul]
    · change V _ _ G51 ∈ _
      rw [mem_eigenW, hecke_V _ _ (by norm_num) h7, T51_G51, map_smul]
  let w : D ⊕ D → eigenW N 7 4 := fun i ↦ ⟨g i, heigen i⟩
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp
    (eigenW N 7 4).subtype (linearIndependent_of_lead g exponent hexponent hlead)
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  simpa [D, Fintype.card_sum, two_mul] using hw.fintype_card_le_finrank

/-- The level-51 degeneracy images contribute 32 per divisor of the level ratio
to the real trace of the square of the Hecke operator at 7. -/
theorem trace_bound_of_dvd51 {N : ℕ} [NeZero N] (h51 : 51 ∣ N)
    (h3 : ¬3 ∣ N / 51) (h7 : Nat.Coprime 7 N) :
    32 * ((N / 51).divisors.card : ℝ) ≤
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re := by
  have htrace := (Paper60.CharacterHeckeWork.Hecke1440.trace_sq_ge_sum_eigen
    (N := N) (p := 7) h7 {4}).1
  norm_num at htrace
  rw [show ((4 : ℝ) : ℂ) = 4 by norm_num] at htrace
  have hdim := finrank_eigenvalue_four_ge h51 h3 h7
  have hdimReal : 2 * ((N / 51).divisors.card : ℝ) ≤
      (Module.finrank ℂ (eigenW N 7 4) : ℝ) := by exact_mod_cast hdim
  linarith

theorem strictTraceX0_204 : StrictTraceX0 204 7 := by
  apply strictTraceX0_of (c := 64) (by norm_num)
  have h := trace_bound_of_dvd51 (N := 204) (by decide) (by decide) (by decide)
  have hcard : (204 / 51 : ℕ).divisors.card = 3 := by decide +kernel
  rw [hcard] at h
  norm_num at h
  linarith

/-- The strict trace inequality at 7 holds for every intermediate subgroup
of level 204. -/
theorem strictTraceDelta_204 : StrictTraceDelta 204 7 :=
  strictTraceDelta_of_X0 (by decide) strictTraceX0_204

end

end Paper60.SectionSeven.Trace204
