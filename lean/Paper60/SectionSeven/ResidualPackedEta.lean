import Paper60.SectionSeven.ResidualEta
import TauCeti.RingTheory.PowerSeries.Trunc

/-! A sparse Euler product checker through degree 1900, using the
level-222 argument with the level and the requested precision as inputs. -/

namespace Paper60.SectionSeven.Residual

open PowerSeries
open Paper60.CharacterHeckeWork.Hecke510 (stepProduct stepScalar stepProduct_eq_prod flatMap_prod euler)
open scoped BigOperators

abbrev PackedJet := ℕ → ℤ

private def represents (precision : ℕ) (j : PackedJet) (p : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, n ≤ precision → j n = coeff n p

def jetMonomial (e : ℕ) : PackedJet := fun n ↦ if n = e then 1 else 0

private theorem represents_monomial (precision e : ℕ) :
    represents precision (jetMonomial e) ((PowerSeries.X : PowerSeries ℤ) ^ e) := by
  intro n hn
  rw [jetMonomial, coeff_X_pow]

private def pentagonalCoeff (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-35 : ℤ) 35, if pentagonal k = n then k.negOnePow else 0

private theorem pentagonal_index_bound {k : ℤ} (hk : pentagonal k < 1901) :
    k ∈ Finset.Icc (-35 : ℤ) 35 := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra h
    have hc : k ≤ -36 := by omega
    have ha := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic (0 : ℤ) from by simpa using hc.trans (by decide : (-36 : ℤ) ≤ 0))
      (show (-36 : ℤ) ∈ Set.Iic 0 from by decide) hc
    have hb : (1901 : ℕ) ≤ pentagonal (-36) := by decide
    omega
  · by_contra h
    have hc : 36 ≤ k := by omega
    have ha := pentagonal_strictMonoOn.monotoneOn
      (show (36 : ℤ) ∈ Set.Ici 0 from by decide)
      (show k ∈ Set.Ici (0 : ℤ) from by simpa using (by decide : (0 : ℤ) ≤ 36).trans hc) hc
    have hb : (1901 : ℕ) ≤ pentagonal 36 := by decide
    omega

private theorem pentagonalCoeff_eq_coeff {n : ℕ} (hn : n < 1901) :
    pentagonalCoeff n = coeff n (pentagonalSeries ℤ) := by
  classical
  by_cases he : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := he
    rw [coeff_pentagonalSeries_pentagonal, pentagonalCoeff, Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
      rfl
    · intro l _ hl
      rw [ite_eq_right fun h ↦ hl (pentagonal_injective h)]
    · intro hk
      exact False.elim (hk (pentagonal_index_bound hn))
  · rw [coeff_pentagonalSeries_eq_zero ℤ he, pentagonalCoeff]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun hk ↦ he ⟨k, hk⟩)

private def pentagonalIndices : Finset ℤ := Finset.Icc (-35) 35

private noncomputable def truncatedPentagonal (d : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ pentagonalIndices, PowerSeries.C (k.negOnePow : ℤ) * X ^ (d * pentagonal k)

private theorem trunc_pentagonal (d : ℕ) (hd : d ≠ 0) :
    trunc 1901 (truncatedPentagonal d) = trunc 1901 (expand d hd (pentagonalSeries ℤ)) := by
  apply trunc_eq_trunc_iff.mpr
  intro n hn
  rw [truncatedPentagonal, coeff_expand, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hm : m < 1901 := by
      have hh := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hd)
      omega
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      ← pentagonalCoeff_eq_coeff hm, pentagonalCoeff]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    aesop
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by
      intro hk
      exact h (hk ▸ dvd_mul_right d (pentagonal k)))

def sparseCoefficient (d : ℕ) (a : PackedJet) (n : ℕ) : ℤ :=
  ∑ k ∈ pentagonalIndices,
    if d * pentagonal k ≤ n then (k.negOnePow : ℤ) * a (n - d * pentagonal k) else 0

private theorem represents_sparseMul {precision : ℕ} (hprecision : precision ≤ 1900) {a : PackedJet} {p : PowerSeries ℤ}
    (ha : represents precision a p) (d : ℕ) (hd : d ≠ 0) :
    represents precision (sparseCoefficient d a) (expand d hd (pentagonalSeries ℤ) * p) := by
  intro n hn
  rw [sparseCoefficient]
  rw [← coeff_eq_of_trunc_eq (trunc_mul_eq_of_trunc_eq (trunc_pentagonal d hd) rfl) (by omega),
    truncatedPentagonal, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hk' : d * pentagonal k ≤ n
  · rw [ite_eq_left hk', ite_eq_left hk', ha _ (by omega)]
  · simp [hk']

private theorem represents_sparseDiv {precision : ℕ} (hprecision : precision ≤ 1900) {d : ℕ} (hd : d ≠ 0) {a b : PackedJet} {p : PowerSeries ℤ}
    (ha : represents precision a p) (hb : ∀ n : ℕ, n ≤ precision → sparseCoefficient d b n = a n) :
    represents precision b ((expand d hd (pentagonalSeries ℤ)).invOfUnit 1 * p) := by
  let P := expand d hd (pentagonalSeries ℤ)
  let Q : PowerSeries ℤ := PowerSeries.mk b
  have hQ : represents precision b Q := by intro n _; rw [coeff_mk]
  have hp := represents_sparseMul hprecision hQ d hd
  have he : trunc (precision + 1) (P * Q) = trunc (precision + 1) p := trunc_eq_trunc_iff.mpr
    fun n hn ↦ (hp n (by omega)).symm.trans ((hb n (by omega)).trans (ha n (by omega)))
  have ht := trunc_mul_eq_of_trunc_eq (f₁ := P.invOfUnit 1) rfl he
  have hinv : P * P.invOfUnit 1 = 1 := mul_invOfUnit P 1 (by simp [P])
  rw [← mul_assoc, mul_comm (P.invOfUnit 1) P, hinv, one_mul] at ht
  intro n hn
  exact (hQ n hn).trans (coeff_eq_of_trunc_eq ht (by omega))


/-- For a division, the product is checked in the direction that multiplies by
the Euler factor. -/
def StagesValid (precision : ℕ) : List (ℕ × Bool) → PackedJet → List PackedJet → Prop
  | [], _, [] => True
  | (d, true) :: ds, a, b :: bs =>
      d ≠ 0 ∧ (∀ n : Fin (precision + 1), sparseCoefficient d a n = b n) ∧
        StagesValid precision ds b bs
  | (d, false) :: ds, a, b :: bs =>
      d ≠ 0 ∧ (∀ n : Fin (precision + 1), sparseCoefficient d b n = a n) ∧
        StagesValid precision ds b bs
  | _, _, _ => False

private theorem represents_final_stage {precision : ℕ} (hprecision : precision ≤ 1900)
    {ds : List (ℕ × Bool)} {a : PackedJet} {bs : List PackedJet} {p : PowerSeries ℤ}
    (ha : represents precision a p) (h : StagesValid precision ds a bs) :
    represents precision (bs.getLastD a) (stepProduct ds p) := by
  induction ds generalizing a bs p with
  | nil =>
    cases bs with
    | nil => exact ha
    | cons b bs => simp [StagesValid] at h
  | cons inst ds ih =>
    rcases inst with ⟨d, b⟩
    cases bs with
    | nil => cases b <;> simp [StagesValid] at h
    | cons jet bs =>
      rw [List.getLastD_cons]
      cases b
      · obtain ⟨hd, hs, hc⟩ := h
        rw [stepProduct, euler, dite_eq_right hd]
        exact ih (represents_sparseDiv hprecision hd ha (fun n hn ↦ hs ⟨n, by omega⟩)) hc
      · obtain ⟨hd, hs, hc⟩ := h
        rw [stepProduct, euler, dite_eq_right hd]
        have hj := represents_sparseMul hprecision ha d hd
        exact ih (fun n hn ↦ (hs ⟨n, by omega⟩).symm.trans (hj n hn)) hc

def decode (w v n : ℕ) : ℤ :=
  (((v >>> (w * n)) % (2 ^ w) : ℕ) : ℤ) - (2 : ℤ) ^ (w - 1)

/-- The checked sparse products recover the integral Euler coefficients. -/
theorem etaCoeff_of_stages {N precision : ℕ}
    (hprecision : precision ≤ 1900) (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ)
    (hd : ds.toFinset = N.divisors) (hn : ds.Nodup)
    (stages : List PackedJet) (candidate : PackedJet)
    (h : StagesValid precision (stepsFor ds r) (jetMonomial order) (stages ++ [candidate]))
    (n : ℕ) (hle : n ≤ precision) : coeff n (etaEulerSeries N r order) = candidate n := by
  have he := represents_final_stage hprecision (represents_monomial precision order) h
  have hp := stepProduct_stepsFor (N := N) ds r order hd hn
  rw [hp] at he
  simpa using (he n hle).symm

end Paper60.SectionSeven.Residual
