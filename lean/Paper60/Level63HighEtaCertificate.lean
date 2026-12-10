import Paper60.EtaEulerLevel63
import TauCeti.RingTheory.PowerSeries.Trunc

/-! Exact coefficient checks for the seven level-63 Euler series at the precision required by the Hecke pivots. -/

namespace Paper60.Level63.HeckeAt127

open PowerSeries
open scoped BigOperators

abbrev Jet := ℕ → ℤ

private def represents (j : Jet) (p : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, n < 1779 → j n = coeff n p

def jetMonomial (e : ℕ) : Jet := fun n ↦ if n = e then 1 else 0

private theorem represents_monomial (e : ℕ) :
    represents (jetMonomial e) ((PowerSeries.X : PowerSeries ℤ) ^ e) := by
  intro n hn
  rw [jetMonomial, coeff_X_pow]

private def pentagonalCoeff (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-34 : ℤ) 34, if pentagonal k = n then k.negOnePow else 0

private theorem pentagonal_index_bound {k : ℤ} (hk : pentagonal k < 1779) :
    k ∈ Finset.Icc (-34 : ℤ) 34 := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra h
    have hc : k ≤ -35 := by omega
    have ha := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic (0 : ℤ) from by simpa using hc.trans (by decide : (-35 : ℤ) ≤ 0))
      (show (-35 : ℤ) ∈ Set.Iic 0 from by decide) hc
    have hb : (1779 : ℕ) ≤ pentagonal (-35) := by decide
    omega
  · by_contra h
    have hc : 35 ≤ k := by omega
    have ha := pentagonal_strictMonoOn.monotoneOn
      (show (35 : ℤ) ∈ Set.Ici 0 from by decide)
      (show k ∈ Set.Ici (0 : ℤ) from by simpa using (by decide : (0 : ℤ) ≤ 35).trans hc) hc
    have hb : (1779 : ℕ) ≤ pentagonal 35 := by decide
    omega

private theorem pentagonalCoeff_eq_coeff {n : ℕ} (hn : n < 1779) :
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

private def pentagonalIndices : Finset ℤ := Finset.Icc (-34) 34

private noncomputable def truncatedPentagonal (d : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ pentagonalIndices, PowerSeries.C (k.negOnePow : ℤ) * X ^ (d * pentagonal k)

private theorem trunc_pentagonal (d : ℕ) (hd : d ≠ 0) :
    trunc 1779 (truncatedPentagonal d) = trunc 1779 (expand d hd (pentagonalSeries ℤ)) := by
  apply trunc_eq_trunc_iff.mpr
  intro n hn
  rw [truncatedPentagonal, coeff_expand, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hm : m < 1779 := by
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

def sparseCoefficient (d : ℕ) (a : Jet) (n : ℕ) : ℤ :=
  ∑ k ∈ pentagonalIndices,
    if d * pentagonal k ≤ n then (k.negOnePow : ℤ) * a (n - d * pentagonal k) else 0

private theorem represents_sparseMul {a : Jet} {p : PowerSeries ℤ}
    (ha : represents a p) (d : ℕ) (hd : d ≠ 0) :
    represents (sparseCoefficient d a) (expand d hd (pentagonalSeries ℤ) * p) := by
  intro n hn
  rw [sparseCoefficient]
  rw [← coeff_eq_of_trunc_eq (trunc_mul_eq_of_trunc_eq (trunc_pentagonal d hd) rfl) hn,
    truncatedPentagonal, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hk' : d * pentagonal k ≤ n
  · rw [ite_eq_left hk', ite_eq_left hk', ha _ (by omega)]
  · simp [hk']

private theorem represents_sparseDiv {d : ℕ} (hd : d ≠ 0) {a b : Jet} {p : PowerSeries ℤ}
    (ha : represents a p) (hb : ∀ n : ℕ, n < 1779 → sparseCoefficient d b n = a n) :
    represents b ((expand d hd (pentagonalSeries ℤ)).invOfUnit 1 * p) := by
  let P := expand d hd (pentagonalSeries ℤ)
  let Q : PowerSeries ℤ := PowerSeries.mk b
  have hQ : represents b Q := by intro n _; rw [coeff_mk]
  have hp := represents_sparseMul hQ d hd
  have he : trunc 1779 (P * Q) = trunc 1779 p := trunc_eq_trunc_iff.mpr
    fun n hn ↦ (hp n hn).symm.trans ((hb n hn).trans (ha n hn))
  have ht := trunc_mul_eq_of_trunc_eq (f₁ := P.invOfUnit 1) rfl he
  have hinv : P * P.invOfUnit 1 = 1 := mul_invOfUnit P 1 (by simp [P])
  rw [← mul_assoc, mul_comm (P.invOfUnit 1) P, hinv, one_mul] at ht
  intro n hn
  exact (hQ n hn).trans (coeff_eq_of_trunc_eq ht hn)

def stepList (i : Fin 7) : List (ℕ × Bool) :=
  [1, 3, 7, 9, 21, 63].flatMap fun d ↦
    List.replicate (etaExponent i d).natAbs (d, decide (0 ≤ etaExponent i d))

private noncomputable def euler (d : ℕ) : PowerSeries ℤ :=
  if hd : d = 0 then 1 else expand d hd (pentagonalSeries ℤ)

private noncomputable def stepProduct : List (ℕ × Bool) → PowerSeries ℤ → PowerSeries ℤ
  | [], p => p
  | (d, true) :: ds, p => stepProduct ds (euler d * p)
  | (d, false) :: ds, p => stepProduct ds ((euler d).invOfUnit 1 * p)

/-- Each multiplication is checked coefficient by coefficient after truncation. For a
division step the same multiplication check is run in the opposite direction. -/
def StagesValid : List (ℕ × Bool) → Jet → List Jet → Prop
  | [], _, [] => True
  | (d, true) :: ds, a, b :: bs =>
      d ≠ 0 ∧ (∀ n : Fin 1779, sparseCoefficient d a n.val = b n.val) ∧ StagesValid ds b bs
  | (d, false) :: ds, a, b :: bs =>
      d ≠ 0 ∧ (∀ n : Fin 1779, sparseCoefficient d b n.val = a n.val) ∧ StagesValid ds b bs
  | _, _, _ => False

private theorem represents_final_stage {ds : List (ℕ × Bool)} {a : Jet} {bs : List Jet}
    {p : PowerSeries ℤ} (ha : represents a p) (h : StagesValid ds a bs) :
    represents (bs.getLastD a) (stepProduct ds p) := by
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
        exact ih (represents_sparseDiv hd ha (fun n hn ↦ hs ⟨n, hn⟩)) hc
      · obtain ⟨hd, hs, hc⟩ := h
        rw [stepProduct, euler, dite_eq_right hd]
        have hj := represents_sparseMul ha d hd
        exact ih (fun n hn ↦ (hs ⟨n, hn⟩).symm.trans (hj n hn)) hc

private noncomputable def stepScalar (instruction : ℕ × Bool) : PowerSeries ℤ :=
  if instruction.2 then euler instruction.1 else (euler instruction.1).invOfUnit 1

private theorem stepProduct_eq_prod (ds : List (ℕ × Bool)) (p : PowerSeries ℤ) :
    stepProduct ds p = (ds.map stepScalar).prod * p := by
  induction ds generalizing p with
  | nil => simp [stepProduct]
  | cons inst ds ih =>
    obtain ⟨d, b⟩ := inst
    cases b <;> simp only [stepProduct, ih, List.map_cons, List.prod_cons, stepScalar,
      Bool.false_eq_true, ↓reduceIte] <;> ac_rfl

private theorem stepScalar_prod (i : Fin 7) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d ≠ 0) :
    ((ds.flatMap fun d ↦
      List.replicate (etaExponent i d).natAbs (d, decide (0 ≤ etaExponent i d))).map
      stepScalar).prod = (ds.map fun d ↦ etaEulerFactor d (etaExponent i d)).prod := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons]
    rw [ih (fun a ha ↦ hds a (by simp [ha]))]
    have hd := hds d (by simp)
    by_cases h : 0 ≤ etaExponent i d
    · have hAbs : (etaExponent i d).natAbs = (etaExponent i d).toNat := by omega
      simp [stepScalar, euler, etaEulerFactor, hd, h, hAbs]
    · simp [stepScalar, euler, etaEulerFactor, hd, h]

private theorem stepProduct_eq_etaEulerSeries (i : Fin 7) :
    stepProduct (stepList i) (X ^ (etaOrderAtInfinity i)) =
      etaEulerSeries 63 (etaExponent i) (etaOrderAtInfinity i) := by
  have hd : (63 : ℕ).divisors = {1, 3, 7, 9, 21, 63} := by decide
  rw [stepProduct_eq_prod, stepList, stepScalar_prod i _ (by simp), etaEulerSeries, mul_comm]
  simp [hd, Finset.prod_insert]

/-- The factor list, in order, and jet verification replay the exact power series
multiplication or division by each sparse pentagonal factor. -/
theorem etaCuspForm_coeff_of_certificate (i : Fin 7) (stages : List Jet)
    (h : StagesValid (stepList i) (jetMonomial (etaOrderAtInfinity i)) stages)
    (n : ℕ) (hn : n < 1779) :
    coeff n (UpperHalfPlane.qExpansion 1 (etaCuspForm i : UpperHalfPlane → ℂ)) =
      ((stages.getLastD (jetMonomial (etaOrderAtInfinity i))) n : ℂ) := by
  have he := represents_final_stage (represents_monomial (etaOrderAtInfinity i)) h
  rw [stepProduct_eq_etaEulerSeries] at he
  rw [etaCuspForm_qExpansion_eq_etaEulerSeries, coeff_map, he n hn]
  rfl

end Paper60.Level63.HeckeAt127
