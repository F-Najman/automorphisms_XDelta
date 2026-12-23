import Mathlib
import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import TauCeti.RingTheory.PowerSeries.Trunc
import Paper60.EtaEulerExpansion

/-! # SFScanWJet1500 · eta-quotient jets through degree 1499 (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. A verbatim copy of the level-independent
jet machinery of the library's `IndependentWork.Eta105Closure` (truncated Euler products,
divisions checked by multiplication in `chk`, `represents_run`), with truncation `L = 1500`
instead of `358` (pentagonal indices `-31 … 31`), and the bridge `coeff_etaJet` to the Euler
series `etaEulerSeries N r order` of any eta quotient (as `SectionSeven.Residual.represents_etaJet`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Paper60.SFScan.WJet1500

open PowerSeries

/-- Truncation length: coefficients `0, …, 1499`. -/
def L : ℕ := 1500

/-- A truncated integral `q`-series (coefficient list). -/
abbrev Jet := List ℤ

theorem L_eq : L = 1500 := rfl

def addJ : Jet → Jet → Jet
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addJ a b

def negJ (a : Jet) : Jet := a.map (fun x ↦ -x)

def shiftJ (s : ℕ) (a : Jet) : Jet := (List.replicate s 0 ++ a).take L

def pentIdx : List ℤ := (List.range 63).map (fun i ↦ (i : ℤ) - 31)

def sgnTerm (k : ℤ) (a : Jet) : Jet := if k % 2 = 0 then a else negJ a

/-- Multiplication by the expanded pentagonal series `∏ (1 - q^{d n})`, truncated. -/
def sparseMul (d : ℕ) (a : Jet) : Jet :=
  pentIdx.foldr (fun k acc ↦ addJ (sgnTerm k (shiftJ (d * pentagonal k) a)) acc) []

/-- Truncating addition (length of the first argument). -/
def addT : Jet → Jet → Jet
  | [], _ => []
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addT a b

/-- Division by `1 - q^m` (unverified helper; its output is checked by `sparseMul`). -/
def invOneSub (m : ℕ) : ℕ → Jet → Jet
  | 0, a => a
  | fuel + 1, a => match a with
    | [] => []
    | _ => a.take m ++ invOneSub m fuel (addT (a.drop m) (a.take m))

/-- Division by the expanded Euler function (unverified helper). -/
def invEuler (d : ℕ) (a : Jet) : Jet :=
  (List.range ((L - 1) / d)).foldl (fun acc n ↦ invOneSub (d * (n + 1)) L acc) a

def mono (a : ℕ) : Jet := (List.range L).map (fun n ↦ if n = a then 1 else 0)

def run : List (ℕ × Bool) → Jet → Jet
  | [], a => a
  | (d, true) :: ds, a => run ds (sparseMul d a)
  | (d, false) :: ds, a => run ds (invEuler d a)

def chk : List (ℕ × Bool) → Jet → Bool
  | [], _ => true
  | (d, true) :: ds, a => (d != 0) && chk ds (sparseMul d a)
  | (d, false) :: ds, a => (d != 0) && (sparseMul d (invEuler d a) == a) && chk ds (invEuler d a)


theorem getD_addJ : ∀ (a b : Jet) (n : ℕ), (addJ a b).getD n 0 = a.getD n 0 + b.getD n 0
  | [], b, n => by simp [addJ]
  | x :: a, [], n => by simp [addJ]
  | x :: a, y :: b, 0 => by simp [addJ]
  | x :: a, y :: b, n + 1 => by
    rw [addJ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, getD_addJ a b n]

theorem getD_map_zero {α β : Type*} [Zero α] [Zero β] (f : α → β) (hf : f 0 = 0) (l : List α)
    (n : ℕ) : (l.map f).getD n 0 = f (l.getD n 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> simp [hf]

/-- The sign `(-1)^k`. -/
def sgnZ (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

theorem getD_sgnTerm (k : ℤ) (a : Jet) (n : ℕ) :
    (sgnTerm k a).getD n 0 = sgnZ k * a.getD n 0 := by
  unfold sgnTerm sgnZ negJ
  split_ifs
  · simp
  · rw [getD_map_zero _ (by simp)]; simp

theorem getD_shiftJ (s : ℕ) (a : Jet) {n : ℕ} (hn : n < L) :
    (shiftJ s a).getD n 0 = if s ≤ n then a.getD (n - s) 0 else 0 := by
  unfold shiftJ
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hn]
  split_ifs with h
  · rw [List.getElem?_append_right (by simpa using h), List.length_replicate,
      List.getD_eq_getElem?_getD]
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate_of_lt (by omega)]
    simp

theorem getD_sparseMul (d : ℕ) (a : Jet) {n : ℕ} (hn : n < L) :
    (sparseMul d a).getD n 0 = (pentIdx.map fun k ↦ sgnZ k *
      (if d * pentagonal k ≤ n then a.getD (n - d * pentagonal k) 0 else 0)).sum := by
  unfold sparseMul
  induction pentIdx with
  | nil => simp
  | cons k l ih => rw [List.foldr_cons, getD_addJ, getD_sgnTerm, getD_shiftJ _ _ hn, ih]; simp

/-- A list represents a power series through degree `L - 1`. -/
def represents (j : Jet) (p : PowerSeries ℤ) : Prop := ∀ n, n < L → j.getD n 0 = coeff n p

private def pentagonalCoeff (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-31 : ℤ) 31, if pentagonal k = n then (k.negOnePow : ℤ) else 0

private theorem pentagonal_index_bound {k : ℤ} (hk : pentagonal k < 1500) :
    k ∈ Finset.Icc (-31 : ℤ) 31 := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra h
    have hc : k ≤ -32 := by omega
    have ha := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic (0 : ℤ) from by simpa using hc.trans (by decide : (-32 : ℤ) ≤ 0))
      (show (-32 : ℤ) ∈ Set.Iic 0 from by decide) hc
    have hb : (1500 : ℕ) ≤ pentagonal (-32) := by decide
    omega
  · by_contra h
    have hc : 32 ≤ k := by omega
    have ha := pentagonal_strictMonoOn.monotoneOn
      (show (32 : ℤ) ∈ Set.Ici 0 from by decide)
      (show k ∈ Set.Ici (0 : ℤ) from by simpa using (by decide : (0 : ℤ) ≤ 32).trans hc) hc
    have hb : (1500 : ℕ) ≤ pentagonal 32 := by decide
    omega

private theorem pentagonalCoeff_eq_coeff {n : ℕ} (hn : n < 1500) :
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

private noncomputable def truncatedPentagonal (d : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ Finset.Icc (-31 : ℤ) 31, PowerSeries.C (k.negOnePow : ℤ) * X ^ (d * pentagonal k)

private theorem trunc_pentagonal (d : ℕ) (hd : d ≠ 0) :
    trunc L (truncatedPentagonal d) = trunc L (expand d hd (pentagonalSeries ℤ)) := by
  apply trunc_eq_trunc_iff.mpr
  intro n hn
  rw [L_eq] at hn
  rw [truncatedPentagonal, coeff_expand, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hm : m < 1500 := by
      have hh := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hd)
      omega
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      ← pentagonalCoeff_eq_coeff hm, pentagonalCoeff]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    apply propext
    constructor
    · intro h; exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h).symm
    · intro h; rw [h]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by
      intro hk
      exact h (hk ▸ dvd_mul_right d (pentagonal k)))

theorem pentIdx_toFinset : pentIdx.toFinset = Finset.Icc (-31 : ℤ) 31 := by decide

theorem pentIdx_nodup : pentIdx.Nodup := by decide

theorem sgnZ_eq (k : ℤ) : sgnZ k = (k.negOnePow : ℤ) := by
  unfold sgnZ
  split_ifs with h
  · rw [Int.negOnePow_even k (Int.even_iff.mpr h)]; rfl
  · rw [Int.negOnePow_odd k (Int.odd_iff.mpr (by omega))]; rfl

theorem represents_sparseMul {a : Jet} {p : PowerSeries ℤ} (ha : represents a p) (d : ℕ)
    (hd : d ≠ 0) : represents (sparseMul d a) (expand d hd (pentagonalSeries ℤ) * p) := by
  intro n hn
  rw [getD_sparseMul d a hn,
    ← coeff_eq_of_trunc_eq (trunc_mul_eq_of_trunc_eq (trunc_pentagonal d hd) rfl) hn,
    truncatedPentagonal, Finset.sum_mul, map_sum, ← pentIdx_toFinset,
    List.sum_toFinset _ pentIdx_nodup]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', sgnZ_eq]
  split_ifs with h
  · rw [ha _ (by omega)]
  · rfl

theorem represents_sparseDiv {d : ℕ} (hd : d ≠ 0) {a b : Jet} {p : PowerSeries ℤ}
    (ha : represents a p) (hb : sparseMul d b = a) :
    represents b ((expand d hd (pentagonalSeries ℤ)).invOfUnit 1 * p) := by
  let P := expand d hd (pentagonalSeries ℤ)
  let Q : PowerSeries ℤ := PowerSeries.mk fun n ↦ b.getD n 0
  have hQ : represents b Q := by intro n _; rw [coeff_mk]
  have hp := represents_sparseMul hQ d hd
  rw [hb] at hp
  have he : trunc L (P * Q) = trunc L p := trunc_eq_trunc_iff.mpr
    fun n hn ↦ (hp n hn).symm.trans (ha n hn)
  have ht := trunc_mul_eq_of_trunc_eq (f₁ := P.invOfUnit 1) rfl he
  have hinv : P * P.invOfUnit 1 = 1 := mul_invOfUnit P 1 (by simp [P])
  rw [← mul_assoc, mul_comm (P.invOfUnit 1) P, hinv, one_mul] at ht
  intro n hn
  exact (hQ n hn).trans (coeff_eq_of_trunc_eq ht hn)

noncomputable def euler (d : ℕ) : PowerSeries ℤ :=
  if hd : d = 0 then 1 else expand d hd (pentagonalSeries ℤ)

noncomputable def stepProduct : List (ℕ × Bool) → PowerSeries ℤ → PowerSeries ℤ
  | [], p => p
  | (d, true) :: ds, p => stepProduct ds (euler d * p)
  | (d, false) :: ds, p => stepProduct ds ((euler d).invOfUnit 1 * p)

theorem represents_run : ∀ (ds : List (ℕ × Bool)) (a : Jet) (p : PowerSeries ℤ),
    represents a p → chk ds a = true → represents (run ds a) (stepProduct ds p)
  | [], _, _, ha, _ => ha
  | (d, true) :: ds, a, p, ha, h => by
    simp only [chk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨hd, h⟩ := h
    simp only [run, stepProduct, euler, dif_neg hd]
    exact represents_run ds _ _ (represents_sparseMul ha d hd) h
  | (d, false) :: ds, a, p, ha, h => by
    simp only [chk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨hd, hs⟩, h⟩ := h
    simp only [run, stepProduct, euler, dif_neg hd]
    exact represents_run ds _ _ (represents_sparseDiv hd ha hs) h

noncomputable def stepScalar (instruction : ℕ × Bool) : PowerSeries ℤ :=
  if instruction.2 then euler instruction.1 else (euler instruction.1).invOfUnit 1

theorem stepProduct_eq_prod (ds : List (ℕ × Bool)) (p : PowerSeries ℤ) :
    stepProduct ds p = (ds.map stepScalar).prod * p := by
  induction ds generalizing p with
  | nil => simp [stepProduct]
  | cons inst ds ih =>
    obtain ⟨d, b⟩ := inst
    cases b <;> simp only [stepProduct, ih, List.map_cons, List.prod_cons, stepScalar,
      Bool.false_eq_true, ↓reduceIte] <;> ac_rfl

theorem block_prod {d : ℕ} (hd : d ≠ 0) (n : ℤ) :
    ((List.replicate n.natAbs (d, decide (0 ≤ n))).map stepScalar).prod =
      Paper60.etaEulerFactor d n := by
  rw [List.map_replicate, List.prod_replicate]
  by_cases h : 0 ≤ n
  · have hAbs : n.natAbs = n.toNat := by omega
    simp [stepScalar, euler, Paper60.etaEulerFactor, hd, h, hAbs]
  · simp [stepScalar, euler, Paper60.etaEulerFactor, hd, h]

theorem flatMap_prod : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, p.1 ≠ 0) →
    ((l.flatMap fun p ↦ List.replicate p.2.natAbs (p.1, decide (0 ≤ p.2))).map stepScalar).prod =
      (l.map fun p ↦ Paper60.etaEulerFactor p.1 p.2).prod
  | [], _ => rfl
  | p :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, block_prod (h p (by simp)),
      flatMap_prod l (fun q hq ↦ h q (by simp [hq])), List.map_cons, List.prod_cons]

theorem represents_mono (a : ℕ) : represents (mono a) (X ^ a) := by
  intro n hn
  rw [mono, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, coeff_X_pow]
  simp

/-- Numerator and denominator Euler factors for the listed divisors. -/
def stepsFor (ds : List ℕ) (r : ℕ → ℤ) : List (ℕ × Bool) :=
  ds.flatMap fun d ↦ List.replicate (r d).natAbs (d, decide (0 ≤ r d))

/-- The jet (coefficients `0, …, 1499`) of `q^order ∏_{d ∈ ds} ∏_n (1 - q^{dn})^{r d}`. -/
def etaJet (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ) : Jet :=
  run (stepsFor ds r) (mono order)

theorem stepProduct_stepsFor {N : ℕ} (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ)
    (hd : ds.toFinset = N.divisors) (hn : ds.Nodup) :
    stepProduct (stepsFor ds r) (X ^ order) = Paper60.etaEulerSeries N r order := by
  have hz : ∀ p ∈ ds.map (fun d ↦ (d, r d)), p.1 ≠ 0 := by
    intro p hp
    obtain ⟨d, hds, rfl⟩ := List.mem_map.mp hp
    have hm : d ∈ N.divisors := by rw [← hd]; exact List.mem_toFinset.mpr hds
    exact (Nat.pos_of_mem_divisors hm).ne'
  rw [stepProduct_eq_prod]
  rw [show stepsFor ds r = (ds.map fun d ↦ (d, r d)).flatMap
      (fun p ↦ List.replicate p.2.natAbs (p.1, decide (0 ≤ p.2))) by
    simp [stepsFor, List.flatMap_map]]
  rw [flatMap_prod _ hz, List.map_map, ← List.prod_toFinset _ hn, hd, Paper60.etaEulerSeries,
    mul_comm]
  rfl

/-- **The kernel-checked jet is the Euler series of the eta quotient through degree 1499.** -/
theorem coeff_etaJet {N : ℕ} (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ)
    (hd : ds.toFinset = N.divisors) (hn : ds.Nodup)
    (hc : chk (stepsFor ds r) (mono order) = true) (n : ℕ) (hnL : n < 1500) :
    coeff n (Paper60.etaEulerSeries N r order) = (etaJet ds r order).getD n 0 := by
  have h := represents_run (stepsFor ds r) (mono order) _ (represents_mono order) hc
  rw [stepProduct_stepsFor ds r order hd hn] at h
  exact (h n (by rw [L_eq]; exact hnL)).symm

/-- Run the steps, taking the quotient of each division from the list `bs`. -/
def runP : List (ℕ × Bool) → Jet → List Jet → Jet
  | [], a, _ => a
  | (d, true) :: ds, a, bs => runP ds (sparseMul d a) bs
  | (_, false) :: ds, _, b :: bs => runP ds b bs
  | (_, false) :: _, a, [] => a

/-- Check: every division is certified by multiplication. -/
def chkP : List (ℕ × Bool) → Jet → List Jet → Bool
  | [], _, _ => true
  | (d, true) :: ds, a, bs => (d != 0) && chkP ds (sparseMul d a) bs
  | (d, false) :: ds, a, b :: bs => (d != 0) && (sparseMul d b == a) && chkP ds b bs
  | (_, false) :: _, _, [] => false

theorem represents_runP : ∀ (ds : List (ℕ × Bool)) (a : Jet) (bs : List Jet) (p : PowerSeries ℤ),
    represents a p → chkP ds a bs = true → represents (runP ds a bs) (stepProduct ds p)
  | [], _, _, _, ha, _ => ha
  | (d, true) :: ds, a, bs, p, ha, h => by
    simp only [chkP, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨hd, h⟩ := h
    simp only [runP, stepProduct, euler, dif_neg hd]
    exact represents_runP ds _ bs _ (represents_sparseMul ha d hd) h
  | (d, false) :: ds, a, b :: bs, p, ha, h => by
    simp only [chkP, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨hd, hs⟩, h⟩ := h
    simp only [runP, stepProduct, euler, dif_neg hd]
    exact represents_runP ds _ bs _ (represents_sparseDiv hd ha hs) h
  | (_, false) :: _, _, [], _, _, h => by simp [chkP] at h

/-- **The certified jet is the Euler series of the eta quotient through degree 1499.** -/
theorem coeff_etaJetP {N : ℕ} (ds : List ℕ) (r : ℕ → ℤ) (order : ℕ) (bs : List Jet)
    (hd : ds.toFinset = N.divisors) (hn : ds.Nodup)
    (hc : chkP (stepsFor ds r) (mono order) bs = true) (n : ℕ) (hnL : n < 1500) :
    coeff n (Paper60.etaEulerSeries N r order) = (runP (stepsFor ds r) (mono order) bs).getD n 0 := by
  have h := represents_runP (stepsFor ds r) (mono order) bs _ (represents_mono order) hc
  rw [stepProduct_stepsFor ds r order hd hn] at h
  exact (h n (by rw [L_eq]; exact hnL)).symm

end Paper60.SFScan.WJet1500

#print axioms Paper60.SFScan.WJet1500.coeff_etaJet
#print axioms Paper60.SFScan.WJet1500.coeff_etaJetP
