import Paper60.EtaEulerLevel63
import Paper60.EtaEulerIntermediateJets
import TauCeti.RingTheory.PowerSeries.Trunc

/-! Exact coefficient checks for the seven level-63 Euler series through degree 64. -/

namespace Paper60.Level63

open PowerSeries
open scoped BigOperators

private abbrev Jet := Array ℤ

private def jetAt (a : Jet) (n : ℕ) : ℤ := a[n]?.getD 0

private def ofFn (f : ℕ → ℤ) : Jet := Array.ofFn (fun n : Fin 65 ↦ f n.val)

@[simp] private theorem at_ofFn {f : ℕ → ℤ} {n : ℕ} (hn : n < 65) :
    jetAt (ofFn f) n = f n := by simp [jetAt, ofFn, hn]

private def represents (j : Jet) (p : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, n < 65 → jetAt j n = coeff n p

private def jetMonomial (e : ℕ) : Jet := ofFn fun n ↦ if n = e then 1 else 0

private theorem represents_monomial (e : ℕ) :
    represents (jetMonomial e) ((PowerSeries.X : PowerSeries ℤ) ^ e) := by
  intro n hn
  rw [jetMonomial, at_ofFn hn, coeff_X_pow]

private def pentagonalCoeff (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-6 : ℤ) 6, if pentagonal k = n then k.negOnePow else 0

private theorem pentagonal_index_bound {k : ℤ} (hk : pentagonal k < 65) :
    k ∈ Finset.Icc (-6 : ℤ) 6 := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra h
    have hc : k ≤ -7 := by omega
    have ha := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic (0 : ℤ) from by simpa using hc.trans (by decide : (-7 : ℤ) ≤ 0))
      (show (-7 : ℤ) ∈ Set.Iic 0 from by decide) hc
    have hb : (65 : ℕ) ≤ pentagonal (-7) := by decide
    omega
  · by_contra h
    have hc : 7 ≤ k := by omega
    have ha := pentagonal_strictMonoOn.monotoneOn
      (show (7 : ℤ) ∈ Set.Ici 0 from by decide)
      (show k ∈ Set.Ici (0 : ℤ) from by simpa using (by decide : (0 : ℤ) ≤ 7).trans hc) hc
    have hb : (65 : ℕ) ≤ pentagonal 7 := by decide
    omega

private theorem pentagonalCoeff_eq_coeff {n : ℕ} (hn : n < 65) :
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

private def pentagonalIndices : Finset ℤ := Finset.Icc (-6) 6

private noncomputable def truncatedPentagonal (d : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ pentagonalIndices, PowerSeries.C (k.negOnePow : ℤ) * X ^ (d * pentagonal k)

private theorem trunc_pentagonal (d : ℕ) (hd : d ≠ 0) :
    trunc 65 (truncatedPentagonal d) = trunc 65 (expand d hd (pentagonalSeries ℤ)) := by
  apply trunc_eq_trunc_iff.mpr
  intro n hn
  rw [truncatedPentagonal, coeff_expand, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hm : m < 65 := by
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

private def sparseMul (d : ℕ) (a : Jet) : Jet :=
  ofFn fun n ↦ ∑ k ∈ pentagonalIndices,
    if d * pentagonal k ≤ n then (k.negOnePow : ℤ) * jetAt a (n - d * pentagonal k) else 0

private theorem represents_sparseMul {a : Jet} {p : PowerSeries ℤ}
    (ha : represents a p) (d : ℕ) (hd : d ≠ 0) :
    represents (sparseMul d a) (expand d hd (pentagonalSeries ℤ) * p) := by
  intro n hn
  rw [sparseMul, at_ofFn hn]
  rw [← coeff_eq_of_trunc_eq (trunc_mul_eq_of_trunc_eq (trunc_pentagonal d hd) rfl) hn,
    truncatedPentagonal, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hk' : d * pentagonal k ≤ n
  · rw [ite_eq_left hk', ite_eq_left hk', ha _ (by omega)]
  · simp [hk']

private theorem represents_sparseDiv {d : ℕ} (hd : d ≠ 0) {a b : Jet} {p : PowerSeries ℤ}
    (ha : represents a p) (hb : sparseMul d b = a) :
    represents b ((expand d hd (pentagonalSeries ℤ)).invOfUnit 1 * p) := by
  let P := expand d hd (pentagonalSeries ℤ)
  let Q : PowerSeries ℤ := PowerSeries.mk (jetAt b)
  have hQ : represents b Q := by intro n _; rw [coeff_mk]
  have hp := represents_sparseMul hQ d hd
  rw [hb] at hp
  have he : trunc 65 (P * Q) = trunc 65 p := trunc_eq_trunc_iff.mpr
    fun n hn ↦ (hp n hn).symm.trans (ha n hn)
  have ht := trunc_mul_eq_of_trunc_eq (f₁ := P.invOfUnit 1) rfl he
  have hinv : P * P.invOfUnit 1 = 1 := mul_invOfUnit P 1 (by simp [P])
  rw [← mul_assoc, mul_comm (P.invOfUnit 1) P, hinv, one_mul] at ht
  intro n hn
  exact (hQ n hn).trans (coeff_eq_of_trunc_eq ht hn)

private def stepList (i : Fin 7) : List (ℕ × Bool) :=
  [1, 3, 7, 9, 21, 63].flatMap fun d ↦
    List.replicate (etaExponent i d).natAbs (d, decide (0 ≤ etaExponent i d))

private noncomputable def euler (d : ℕ) : PowerSeries ℤ :=
  if hd : d = 0 then 1 else expand d hd (pentagonalSeries ℤ)

private noncomputable def stepProduct : List (ℕ × Bool) → PowerSeries ℤ → PowerSeries ℤ
  | [], p => p
  | (d, true) :: ds, p => stepProduct ds (euler d * p)
  | (d, false) :: ds, p => stepProduct ds ((euler d).invOfUnit 1 * p)

private def checkStages : List (ℕ × Bool) → Jet → List Jet → Bool
  | [], _, [] => true
  | (d, true) :: ds, a, b :: bs => decide (d ≠ 0) && decide (sparseMul d a = b) && checkStages ds b bs
  | (d, false) :: ds, a, b :: bs => decide (d ≠ 0) && decide (sparseMul d b = a) && checkStages ds b bs
  | _, _, _ => false

private theorem represents_final_stage {ds : List (ℕ × Bool)} {a : Jet} {bs : List Jet}
    {p : PowerSeries ℤ} (ha : represents a p) (h : checkStages ds a bs = true) :
    represents (bs.getLastD a) (stepProduct ds p) := by
  induction ds generalizing a bs p with
  | nil =>
    cases bs with
    | nil => exact ha
    | cons b bs => simp [checkStages] at h
  | cons inst ds ih =>
    rcases inst with ⟨d, b⟩
    cases bs with
    | nil => cases b <;> simp [checkStages] at h
    | cons jet bs =>
      rw [List.getLastD_cons]
      cases b
      · simp only [checkStages, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hd, hs⟩, hc⟩ := h
        rw [stepProduct, euler, dite_eq_right hd]
        exact ih (represents_sparseDiv hd ha hs) hc
      · simp only [checkStages, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hd, hs⟩, hc⟩ := h
        rw [stepProduct, euler, dite_eq_right hd]
        have hj := represents_sparseMul ha d hd
        rw [hs] at hj
        exact ih hj hc

private def row (i : Fin 7) : Jet := Array.ofFn (etaJets i)

private theorem checked_stages :
    ∀ i : Fin 7,
      checkStages (stepList i) (jetMonomial (etaOrderAtInfinity i))
        (etaIntermediateJets i ++ [row i]) = true := by
  decide +kernel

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

/-- Every entry of the literal table equals the corresponding analytic coefficient. -/
theorem etaCuspForm_coeff_table (i : Fin 7) (n : Fin 65) :
    coeff n.val (UpperHalfPlane.qExpansion 1 (etaCuspForm i : UpperHalfPlane → ℂ)) =
      (etaJets i n : ℂ) := by
  have h := represents_final_stage (represents_monomial (etaOrderAtInfinity i)) (checked_stages i)
  rw [List.getLastD_concat, stepProduct_eq_etaEulerSeries] at h
  rw [etaCuspForm_qExpansion_eq_etaEulerSeries, coeff_map]
  apply congrArg (fun z : ℤ ↦ (z : ℂ))
  simpa [row, jetAt, n.isLt] using (h n.val n.isLt).symm

end Paper60.Level63
