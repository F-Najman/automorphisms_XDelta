import Mathlib
import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import TauCeti.RingTheory.PowerSeries.Trunc
import Paper60.EtaEulerExpansion
import Paper60.IndependentWork.Eta105Data
import Paper60.IndependentWork.Trace105.Result

/-! # Stage Eta105Closure: explicit cusp forms on `Γ₀(105)` and `144 < tr(T₁₁²)`

Structure.

* Computable side: `jetOf e` is the truncated integral Laurent jet of `q⁵ η_e` (Euler products,
  divisions checked by multiplication in `chk`), `formJ ts` the jet of `q⁵ Σ c η_e`.
* `represents_jetOf`: the jet equals the coefficients of `Paper60.etaEulerSeries`.
* `Fq_analysis`: **holomorphy at `∞` by cancellation** — if the coefficients of `q⁰ … q⁵` of
  `q⁵ Σ c η_e` vanish, then `Σ c η_e → 0` at `i∞` and its `q`-expansion is the shifted series.
* `mkCusp`: the actual element of `Trace105.S = S₂(Γ₀(105))` (transformation law with trivial
  character `etaH_slash`, positive order at the other cusps, cancellation at `∞`).
* `F i` (`i : Fin 13`): the 13 forms of `Paper60.Eta105Data.forms`; `coeff_F`; `T_F` (Sturm,
  bound 32); `F_linearIndependent` (pivot matrix invertible); `toMatrix_bW`; `trace_W`; `result`.

All arithmetic is checked by `decide +kernel` from the definitions (no transcribed numeric tables
beyond `Paper60.Eta105Data`). See `HANDOFF.md`. -/

namespace Paper60.IndependentWork.Eta105Closure

open PowerSeries

/-- Truncation length: coefficients `0, …, 357` of the shifted Euler series, i.e. `q⁻⁵ … q³⁵²`. -/
def L : ℕ := 358

/-- A truncated integral `q`-series (coefficient list). -/
abbrev Jet := List ℤ

theorem L_eq : L = 358 := rfl

def addJ : Jet → Jet → Jet
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addJ a b

def negJ (a : Jet) : Jet := a.map (fun x ↦ -x)

def shiftJ (s : ℕ) (a : Jet) : Jet := (List.replicate s 0 ++ a).take L

def pentIdx : List ℤ := (List.range 31).map (fun i ↦ (i : ℤ) - 15)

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

def D105 : List ℕ := [1, 3, 5, 7, 15, 21, 35, 105]

def steps (e : List ℤ) : List (ℕ × Bool) :=
  (D105.zip e).flatMap (fun p ↦ List.replicate p.2.natAbs (p.1, decide (0 ≤ p.2)))

/-- `24 · ord_∞` of an exponent vector. -/
def ord24 (e : List ℤ) : ℤ := ((D105.zip e).map (fun p ↦ (p.1 : ℤ) * p.2)).sum

/-- Initial exponent of the shifted series `q⁵ · η_e`. -/
def ordA (e : List ℤ) : ℕ := (ord24 e / 24 + 5).toNat

def mono (a : ℕ) : Jet := (List.range L).map (fun n ↦ if n = a then 1 else 0)

def run : List (ℕ × Bool) → Jet → Jet
  | [], a => a
  | (d, true) :: ds, a => run ds (sparseMul d a)
  | (d, false) :: ds, a => run ds (invEuler d a)

def chk : List (ℕ × Bool) → Jet → Bool
  | [], _ => true
  | (d, true) :: ds, a => (d != 0) && chk ds (sparseMul d a)
  | (d, false) :: ds, a => (d != 0) && (sparseMul d (invEuler d a) == a) && chk ds (invEuler d a)

def jetOf (e : List ℤ) : Jet := run (steps e) (mono (ordA e))

def addQ : List ℚ → List ℚ → List ℚ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addQ a b

/-- Coefficient list of `q⁵ · Σ c η_e`. -/
def formJ (ts : List (ℚ × List ℤ)) : List ℚ :=
  ts.foldr (fun t acc ↦ addQ ((jetOf t.2).map (fun x : ℤ ↦ t.1 * (x : ℚ))) acc) []

def forms : List (List (ℚ × List ℤ)) := Paper60.Eta105Data.forms

def fc (i m : ℕ) : ℚ := (formJ (forms.getD i [])).getD (m + 5) 0

def Mrow : List (List ℚ) := Paper60.Eta105Data.actionRows

/-- The recorded `T₁₁` matrix (row convention: `T F_i = Σ_j M i j F_j`). -/
def Mq : Matrix (Fin 13) (Fin 13) ℚ := Matrix.of fun i j ↦ (Mrow.getD i []).getD j 0

/-- The Hecke identities through the Sturm bound, on `q`-coefficients `0, …, 32`. -/
def HeckeProp : Prop :=
  ∀ i : Fin 13, ∀ n : Fin 33,
    fc i (11 * n) + (if 11 ∣ (n : ℕ) then 11 * fc i (n / 11) else 0) = ∑ j : Fin 13, Mq i j * fc j n

instance : Decidable HeckeProp := by unfold HeckeProp; infer_instance

/-- Cancellation of the principal parts (`q⁻⁵, …, q⁰`). -/
def CancelProp : Prop := ∀ i : Fin 13, ∀ j : Fin 6, (formJ (forms.getD i [])).getD j 0 = 0

instance : Decidable CancelProp := by unfold CancelProp; infer_instance

/-- `r_δ` for an exponent list indexed by `D105`. -/
def rOf (e : List ℤ) (δ : ℕ) : ℤ := e.getD (D105.idxOf δ) 0

/-- The per-term conditions: weight two, the two Ligozat congruences, positive order at every
cusp other than `∞`, trivial character (parity), and the shift relation for `ordA`. -/
def GoodP (e : List ℤ) : Prop :=
  e.length = 8 ∧ (∑ δ ∈ (105 : ℕ).divisors, rOf e δ = 2 * 2) ∧
  ((24 : ℤ) ∣ ∑ δ ∈ (105 : ℕ).divisors, (δ : ℤ) * rOf e δ) ∧
  ((24 : ℤ) ∣ ∑ δ ∈ (105 : ℕ).divisors, ((105 / δ : ℕ) : ℤ) * rOf e δ) ∧
  (∀ d ∈ (105 : ℕ).divisors, d ≠ 105 → 0 < TauCeti.ModularForm.etaQuotientOrder 105 (rOf e) d) ∧
  (rOf e 3 + rOf e 15 + rOf e 21 + rOf e 105) % 2 = 0 ∧
  (rOf e 5 + rOf e 15 + rOf e 35 + rOf e 105) % 2 = 0 ∧
  (rOf e 7 + rOf e 21 + rOf e 35 + rOf e 105) % 2 = 0 ∧
  ∑ δ ∈ (105 : ℕ).divisors, (δ : ℤ) * rOf e δ + 120 = 24 * (ordA e : ℤ)

instance (e : List ℤ) : Decidable (GoodP e) := by unfold GoodP; infer_instance

def TermOK (t : ℚ × List ℤ) : Prop := GoodP t.2 ∧ chk (steps t.2) (mono (ordA t.2)) = true

instance (t : ℚ × List ℤ) : Decidable (TermOK t) := by unfold TermOK; infer_instance

def AllTermProp : Prop := ∀ i : Fin 13, ∀ t ∈ forms.getD i [], TermOK t

instance : Decidable AllTermProp := by unfold AllTermProp; infer_instance

/-- One Gauss–Jordan step on an augmented matrix (unverified helper). -/
def gaussStep (M : List (List ℚ)) (c : ℕ) : List (List ℚ) :=
  match (M.drop c).findIdx? (fun row ↦ row.getD c 0 != 0) with
  | none => M
  | some k =>
    let prow := M.getD (c + k) []
    let piv := prow.getD c 0
    let prow' := prow.map (· / piv)
    let M1 := (M.set (c + k) (M.getD c [])).set c prow'
    M1.mapIdx fun i row ↦ if i = c then row else
      List.zipWith (fun x y ↦ x - row.getD c 0 * y) row prow'

/-- Gauss–Jordan inverse of a `13 × 13` list matrix (unverified helper). -/
def gaussInv (A : List (List ℚ)) : List (List ℚ) :=
  ((List.range 13).foldl gaussStep
    (A.mapIdx fun i row ↦ row ++ (List.range 13).map fun j ↦ if i = j then 1 else 0)).map
    (·.drop 13)

/-- The pivot matrix: coefficients of `q¹, …, q¹³` of the 13 forms. -/
def pivM : Matrix (Fin 13) (Fin 13) ℚ := Matrix.of fun i j ↦ fc i (j + 1)

def pivL : List (List ℚ) := (List.finRange 13).map fun i ↦ (List.finRange 13).map fun j ↦ pivM i j

/-- A candidate inverse, computed by Gauss–Jordan; it is *checked* by `pivM_mul_inv`. -/
def pivInvM : Matrix (Fin 13) (Fin 13) ℚ := Matrix.of fun i j ↦ ((gaussInv pivL).getD i []).getD j 0

/-! ### Kernel-checked arithmetic -/

set_option maxHeartbeats 0 in
/-- The pivot matrix is invertible (checked product with the Gauss–Jordan candidate). -/
theorem pivM_mul_inv : pivM * pivInvM = 1 := by
  decide +kernel

/-- `tr(M²) = 148` for the recorded matrix. -/
theorem trace_Mq_sq : (Mq * Mq).trace = 148 := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- The principal parts `q⁻⁵, …, q⁰` cancel in each of the 13 combinations. -/
theorem cancel_prop : CancelProp := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Every eta quotient used satisfies `GoodP`, and its Laurent jet is certified (`chk`). -/
theorem allTerm_prop : AllTermProp := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- The Hecke identities on `q`-coefficients `0, …, 32`. -/
theorem hecke_prop : HeckeProp := by
  decide +kernel

/-! ### Lists and truncated series -/

theorem getD_addJ : ∀ (a b : Jet) (n : ℕ), (addJ a b).getD n 0 = a.getD n 0 + b.getD n 0
  | [], b, n => by simp [addJ]
  | x :: a, [], n => by simp [addJ]
  | x :: a, y :: b, 0 => by simp [addJ]
  | x :: a, y :: b, n + 1 => by
    rw [addJ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, getD_addJ a b n]

theorem getD_addQ : ∀ (a b : List ℚ) (n : ℕ), (addQ a b).getD n 0 = a.getD n 0 + b.getD n 0
  | [], b, n => by simp [addQ]
  | x :: a, [], n => by simp [addQ]
  | x :: a, y :: b, 0 => by simp [addQ]
  | x :: a, y :: b, n + 1 => by
    rw [addQ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, getD_addQ a b n]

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
  ∑ k ∈ Finset.Icc (-15 : ℤ) 15, if pentagonal k = n then (k.negOnePow : ℤ) else 0

private theorem pentagonal_index_bound {k : ℤ} (hk : pentagonal k < 358) :
    k ∈ Finset.Icc (-15 : ℤ) 15 := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra h
    have hc : k ≤ -16 := by omega
    have ha := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic (0 : ℤ) from by simpa using hc.trans (by decide : (-16 : ℤ) ≤ 0))
      (show (-16 : ℤ) ∈ Set.Iic 0 from by decide) hc
    have hb : (358 : ℕ) ≤ pentagonal (-16) := by decide
    omega
  · by_contra h
    have hc : 16 ≤ k := by omega
    have ha := pentagonal_strictMonoOn.monotoneOn
      (show (16 : ℤ) ∈ Set.Ici 0 from by decide)
      (show k ∈ Set.Ici (0 : ℤ) from by simpa using (by decide : (0 : ℤ) ≤ 16).trans hc) hc
    have hb : (358 : ℕ) ≤ pentagonal 16 := by decide
    omega

private theorem pentagonalCoeff_eq_coeff {n : ℕ} (hn : n < 358) :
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
  ∑ k ∈ Finset.Icc (-15 : ℤ) 15, PowerSeries.C (k.negOnePow : ℤ) * X ^ (d * pentagonal k)

private theorem trunc_pentagonal (d : ℕ) (hd : d ≠ 0) :
    trunc L (truncatedPentagonal d) = trunc L (expand d hd (pentagonalSeries ℤ)) := by
  apply trunc_eq_trunc_iff.mpr
  intro n hn
  rw [L_eq] at hn
  rw [truncatedPentagonal, coeff_expand, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hm : m < 358 := by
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

theorem pentIdx_toFinset : pentIdx.toFinset = Finset.Icc (-15 : ℤ) 15 := by decide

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

theorem list8 {e : List ℤ} (h : e.length = 8) :
    ∃ e0 e1 e2 e3 e4 e5 e6 e7, e = [e0, e1, e2, e3, e4, e5, e6, e7] := by
  rcases e with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, e⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first
    | exact ⟨_, _, _, _, _, _, _, _, rfl⟩
    | (simp at h)

theorem divisors105 : (105 : ℕ).divisors = {1, 3, 5, 7, 15, 21, 35, 105} := by decide

section rOf8
variable (e0 e1 e2 e3 e4 e5 e6 e7 : ℤ)
@[simp] theorem rOf8_1 : rOf [e0, e1, e2, e3, e4, e5, e6, e7] 1 = e0 := rfl
@[simp] theorem rOf8_3 : rOf [e0, e1, e2, e3, e4, e5, e6, e7] 3 = e1 := rfl
@[simp] theorem rOf8_5 : rOf [e0, e1, e2, e3, e4, e5, e6, e7] 5 = e2 := rfl
@[simp] theorem rOf8_7 : rOf [e0, e1, e2, e3, e4, e5, e6, e7] 7 = e3 := rfl
@[simp] theorem rOf8_15 : rOf [e0, e1, e2, e3, e4, e5, e6, e7] 15 = e4 := rfl
@[simp] theorem rOf8_21 : rOf [e0, e1, e2, e3, e4, e5, e6, e7] 21 = e5 := rfl
@[simp] theorem rOf8_35 : rOf [e0, e1, e2, e3, e4, e5, e6, e7] 35 = e6 := rfl
@[simp] theorem rOf8_105 : rOf [e0, e1, e2, e3, e4, e5, e6, e7] 105 = e7 := rfl
end rOf8

/-- A product over the divisors of `105`, written out. -/
theorem prod_divisors105 {M : Type*} [CommMonoid M] (g : ℕ → M) :
    ∏ δ ∈ (105 : ℕ).divisors, g δ = g 1 * g 3 * g 5 * g 7 * g 15 * g 21 * g 35 * g 105 := by
  rw [divisors105, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ac_rfl

theorem stepProduct_steps {e : List ℤ} (he : e.length = 8) (a : ℕ) :
    stepProduct (steps e) (X ^ a) = Paper60.etaEulerSeries 105 (rOf e) a := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := list8 he
  have hz : ∀ p ∈ D105.zip [e0, e1, e2, e3, e4, e5, e6, e7], p.1 ≠ 0 := by
    intro p hp
    have h1 := (List.of_mem_zip hp).1
    simp only [D105, List.mem_cons, List.not_mem_nil, or_false] at h1
    omega
  rw [stepProduct_eq_prod, steps, flatMap_prod _ hz, Paper60.etaEulerSeries, mul_comm,
    prod_divisors105]
  simp [D105]
  ac_rfl

theorem represents_mono (a : ℕ) : represents (mono a) (X ^ a) := by
  intro n hn
  rw [mono, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, coeff_X_pow]
  simp

theorem represents_jetOf {e : List ℤ} (he : e.length = 8)
    (hc : chk (steps e) (mono (ordA e)) = true) :
    represents (jetOf e) (Paper60.etaEulerSeries 105 (rOf e) (ordA e)) := by
  have h := represents_run (steps e) (mono (ordA e)) _ (represents_mono _) hc
  rwa [stepProduct_steps he] at h

theorem formJ_getD_cons (t : ℚ × List ℤ) (ts : List (ℚ × List ℤ)) (n : ℕ) :
    (formJ (t :: ts)).getD n 0 = t.1 * ((jetOf t.2).getD n 0 : ℚ) + (formJ ts).getD n 0 := by
  rw [formJ, List.foldr_cons, ← formJ, getD_addQ,
    getD_map_zero (fun x : ℤ ↦ t.1 * (x : ℚ)) (by simp)]

/-! ### Analytic expansions at `∞` and the cancellation of principal parts -/

section Analytic

open TauCeti TauCeti.ModularForm Complex Filter CongruenceSubgroup
open scoped Topology UpperHalfPlane MatrixGroups ModularForm Manifold

private theorem eulerFunction_negSucc_eq' {d : ℕ} (n : ℕ) :
    (fun q : ℂ ↦ eulerFunction (q ^ d) ^ Int.negSucc n) =
      ((fun q : ℂ ↦ eulerFunction (q ^ d))⁻¹) ^ (n + 1) := by
  funext q
  simp only [zpow_negSucc, Pi.pow_apply, Pi.inv_apply, inv_pow]

private theorem analyticAt_etaEulerFactor' {d : ℕ} (hd : d ≠ 0) (r : ℤ) :
    AnalyticAt ℂ (fun q : ℂ ↦ eulerFunction (q ^ d) ^ r) 0 := by
  have ha := analyticAt_eulerFunction_comp_pow (𝕜 := ℂ) d
  cases r with
  | ofNat n =>
    change AnalyticAt ℂ (fun q : ℂ ↦ eulerFunction (q ^ d) ^ (n : ℤ)) 0
    simpa only [zpow_natCast, ← Pi.pow_def] using ha.pow n
  | negSucc n =>
    have hn : eulerFunction ((0 : ℂ) ^ d) ≠ 0 := by simp [zero_pow hd]
    rw [eulerFunction_negSucc_eq']
    exact (ha.inv hn).pow (n + 1)

private theorem eta_eq_exp_mul_euler_scaled' {z : UpperHalfPlane} {d : ℕ} (hd : d ≠ 0) :
    _root_.ModularForm.eta ((d : ℂ) * z) =
      Complex.exp ((d : ℂ) * (2 * Real.pi * I * z / 24)) *
      eulerFunction ((Function.Periodic.qParam 1 z) ^ d) := by
  have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := by
    exact Function.Periodic.norm_qParam_lt_one zero_lt_one z.im_pos
  have hqd := norm_pow_lt_one hq hd
  rw [eta_eq_exp_mul_tprod, eulerFunction_eq_tprod hqd]
  have hExp : Complex.exp (2 * Real.pi * I * ((d : ℂ) * z)) =
      (Function.Periodic.qParam 1 z) ^ d := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  rw [hExp]
  congr 2
  ring

private theorem taylorSeries_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    taylorSeries (∏ i ∈ s, f i) 0 = ∏ i ∈ s, taylorSeries (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Pi.one_def]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, taylorSeries_mul (hf i (by simp)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    simpa only [← Finset.prod_fn] using
      Finset.analyticAt_prod s (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem taylorSeries_etaEulerFactor' {d : ℕ} (hd : d ≠ 0) (r : ℤ) :
    taylorSeries (fun q : ℂ ↦ eulerFunction (q ^ d) ^ r) 0 =
      (Paper60.etaEulerFactor d r).map (Int.castRingHom ℂ) := by
  have ha := analyticAt_eulerFunction_comp_pow (𝕜 := ℂ) d
  have hn : eulerFunction ((0 : ℂ) ^ d) ≠ 0 := by simp [zero_pow hd]
  cases r with
  | ofNat n =>
    simp [Paper60.etaEulerFactor, hd, taylorSeries_pow ha, taylorSeries_eulerFunction_comp_pow,
      map_expand, map_pentagonalSeries, ← Pi.pow_def]
  | negSucc n =>
    rw [eulerFunction_negSucc_eq', taylorSeries_pow (ha.inv hn), taylorSeries_inv ha hn,
      taylorSeries_eulerFunction_comp_pow d hd]
    simp [Paper60.etaEulerFactor, hd, map_invOfUnit_ringHom, map_expand, map_pentagonalSeries]

/-- The function of `q` on the unit disc whose value at `q = e(τ)` is `q⁵ η_r(τ)` when
`a = ord_∞ + 5`. -/
noncomputable def etaFn (r : ℕ → ℤ) (a : ℕ) : ℂ → ℂ :=
  (fun q : ℂ ↦ q) ^ a * ∏ d ∈ (105 : ℕ).divisors, fun q : ℂ ↦ eulerFunction (q ^ d) ^ r d

private theorem analyticAt_prod105 (r : ℕ → ℤ) :
    AnalyticAt ℂ (∏ d ∈ (105 : ℕ).divisors, fun q : ℂ ↦ eulerFunction (q ^ d) ^ r d) 0 := by
  simpa only [← Finset.prod_fn] using
    Finset.analyticAt_prod (105 : ℕ).divisors (fun d hd ↦
      analyticAt_etaEulerFactor' (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)) (r d))

theorem analyticAt_etaFn (r : ℕ → ℤ) (a : ℕ) : AnalyticAt ℂ (etaFn r a) 0 :=
  AnalyticAt.mul (analyticAt_id.pow a) (analyticAt_prod105 r)

theorem taylorSeries_etaFn (r : ℕ → ℤ) (a : ℕ) :
    taylorSeries (etaFn r a) 0 = (Paper60.etaEulerSeries 105 r a).map (Int.castRingHom ℂ) := by
  have hId : AnalyticAt ℂ (fun q : ℂ ↦ q) 0 := analyticAt_id
  rw [etaFn, taylorSeries_mul (hId.pow a) (analyticAt_prod105 r), taylorSeries_pow hId,
    taylorSeries_id, taylorSeries_finset_prod' _ _ (fun d hd ↦
      analyticAt_etaEulerFactor' (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)) (r d))]
  simp only [Paper60.etaEulerSeries, map_mul, map_pow, map_X, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun d hd ↦
    taylorSeries_etaEulerFactor' (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)) (r d)

/-- `q⁵ η_r(τ) = etaFn r a (q)` for `q = e(τ)` when `Σ δ r_δ + 120 = 24 a`. -/
theorem etaFn_qParam (r : ℕ → ℤ) (a : ℕ)
    (he : ∑ d ∈ (105 : ℕ).divisors, (d : ℤ) * r d + 120 = 24 * (a : ℤ)) (z : ℍ) :
    etaFn r a (Function.Periodic.qParam 1 z) =
      (Function.Periodic.qParam 1 z) ^ 5 * etaQuotient 105 r z := by
  rw [etaQuotient_apply]
  set w : ℂ := 2 * Real.pi * I * z / 24 with hw
  set q : ℂ := Function.Periodic.qParam 1 z with hqdef
  have hprod : ∏ d ∈ (105 : ℕ).divisors, _root_.ModularForm.eta (d * z) ^ r d =
      Complex.exp (((∑ d ∈ (105 : ℕ).divisors, (d : ℤ) * r d : ℤ) : ℂ) * w) *
        ∏ d ∈ (105 : ℕ).divisors, eulerFunction (q ^ d) ^ r d := by
    rw [Int.cast_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    rw [eta_eq_exp_mul_euler_scaled' (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)), mul_zpow,
      ← Complex.exp_intCast_mul]
    congr 2
    push_cast
    ring
  have hq : ∀ m : ℕ, q ^ m = Complex.exp ((24 * m : ℂ) * w) := by
    intro m
    simp only [hqdef, hw, Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  have he' : ((∑ d ∈ (105 : ℕ).divisors, (d : ℤ) * r d : ℤ) : ℂ) = 24 * a - 120 := by
    have h := congrArg (fun x : ℤ ↦ (x : ℂ)) he
    push_cast at h ⊢
    linear_combination h
  have hE : etaFn r a q = q ^ a * ∏ d ∈ (105 : ℕ).divisors, eulerFunction (q ^ d) ^ r d := by
    simp [etaFn, Finset.prod_fn]
  rw [hE, hprod, ← mul_assoc, he']
  congr 1
  rw [hq, hq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `q⁵ Σ c η_e` as a function of `q`. -/
noncomputable def Φ (ts : List (ℚ × List ℤ)) : ℂ → ℂ :=
  fun q ↦ (ts.map fun t ↦ (t.1 : ℂ) * etaFn (rOf t.2) (ordA t.2) q).sum

theorem Φ_nil : Φ [] = fun _ ↦ 0 := by funext q; simp [Φ]

theorem Φ_cons (t : ℚ × List ℤ) (ts : List (ℚ × List ℤ)) :
    Φ (t :: ts) = (fun _ ↦ (t.1 : ℂ)) * etaFn (rOf t.2) (ordA t.2) + Φ ts := by
  funext q; simp [Φ]

theorem analyticAt_Φ : ∀ ts : List (ℚ × List ℤ), AnalyticAt ℂ (Φ ts) 0
  | [] => by rw [Φ_nil]; exact analyticAt_const
  | t :: ts => by
    rw [Φ_cons]; exact (analyticAt_const.mul (analyticAt_etaFn _ _)).add (analyticAt_Φ ts)

theorem coeff_taylor_Φ : ∀ ts : List (ℚ × List ℤ), (∀ t ∈ ts, TermOK t) →
    ∀ n < L, coeff n (taylorSeries (Φ ts) 0) = ((formJ ts).getD n 0 : ℂ)
  | [], _, n, _ => by rw [Φ_nil, taylorSeries_const]; simp [formJ]
  | t :: ts, h, n, hn => by
    have ht := h t (by simp)
    rw [Φ_cons, taylorSeries_add (analyticAt_const.mul (analyticAt_etaFn _ _)) (analyticAt_Φ ts),
      taylorSeries_mul analyticAt_const (analyticAt_etaFn _ _), taylorSeries_const,
      taylorSeries_etaFn, map_add, coeff_C_mul, coeff_map,
      coeff_taylor_Φ ts (fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')) n hn, formJ_getD_cons,
      ← represents_jetOf ht.1.1 ht.2 n hn]
    simp only [Int.coe_castRingHom, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]

/-- `η_e` on `ℍ`. -/
noncomputable def etaH (e : List ℤ) : ℍ → ℂ := fun τ ↦ etaQuotient 105 (rOf e) τ

/-- `Σ c η_e` on `ℍ`. -/
noncomputable def Fq (ts : List (ℚ × List ℤ)) : ℍ → ℂ :=
  fun z ↦ (ts.map fun t ↦ (t.1 : ℂ) * etaQuotient 105 (rOf t.2) z).sum

theorem Fq_nil : Fq [] = 0 := by funext z; simp [Fq]

theorem Fq_cons (t : ℚ × List ℤ) (ts : List (ℚ × List ℤ)) :
    Fq (t :: ts) = (t.1 : ℂ) • etaH t.2 + Fq ts := by
  funext z; simp [Fq, etaH]

theorem qParam_mul_Fq (ts : List (ℚ × List ℤ)) (hg : ∀ t ∈ ts, GoodP t.2) (z : ℍ) :
    Function.Periodic.qParam 1 z ^ 5 * Fq ts z = Φ ts (Function.Periodic.qParam 1 z) := by
  induction ts with
  | nil => simp [Fq, Φ]
  | cons t ts ih =>
    rw [Fq_cons, Φ_cons]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [← ih (fun t' ht' ↦ hg t' (List.mem_cons_of_mem _ ht')),
      etaFn_qParam _ _ (hg t (by simp)).2.2.2.2.2.2.2.2 z, etaH]
    ring

theorem iterate_dslope_factor : ∀ (m : ℕ) (f : ℂ → ℂ),
    (∀ j < m, (Function.swap dslope (0 : ℂ))^[j] f 0 = 0) →
      ∀ z, f z = z ^ m * (Function.swap dslope (0 : ℂ))^[m] f z
  | 0, f, _, z => by simp
  | m + 1, f, h, z => by
    have h0 : f 0 = 0 := h 0 (Nat.succ_pos m)
    have hd : f z = z * dslope f 0 z := by
      have := sub_smul_dslope f 0 z
      rw [h0, sub_zero, sub_zero, smul_eq_mul] at this
      exact this.symm
    have ih := iterate_dslope_factor m (dslope f 0) (fun j hj ↦ by
      have := h (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this) z
    rw [Function.iterate_succ_apply]
    change f z = z ^ (m + 1) * (Function.swap dslope (0 : ℂ))^[m] (dslope f 0) z
    rw [hd, ih, pow_succ]
    ring

theorem analyticAt_iterate_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ m : ℕ, AnalyticAt ℂ ((Function.swap dslope (0 : ℂ))^[m] f) 0
  | 0 => hf
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact (analyticAt_iterate_dslope hf m).dslope 0

theorem coeff_taylor_iterate (f : ℂ → ℂ) (m n : ℕ) :
    coeff n (taylorSeries ((Function.swap dslope (0 : ℂ))^[m] f) 0) =
      coeff (n + m) (taylorSeries f 0) := by
  rw [coeff_taylorSeries, coeff_taylorSeries, Function.iterate_add_apply]

/-- **Holomorphy at `∞` by cancellation of principal parts.** If the coefficients of `q⁰, …, q⁵`
of `q⁵ Σ c η_e` vanish, then `Σ c η_e` tends to `0` at `i∞` and its `q`-expansion is the shifted
Taylor series. -/
theorem Fq_analysis (ts : List (ℚ × List ℤ)) (hg : ∀ t ∈ ts, GoodP t.2)
    (hc : ∀ j < 6, coeff j (taylorSeries (Φ ts) 0) = 0) :
    UpperHalfPlane.IsZeroAtImInfty (Fq ts) ∧
      ∀ m, coeff m (UpperHalfPlane.qExpansion 1 (Fq ts)) =
        coeff (m + 5) (taylorSeries (Φ ts) 0) := by
  set Ψ := (Function.swap dslope (0 : ℂ))^[6] (Φ ts) with hΨdef
  have hΨ : AnalyticAt ℂ Ψ 0 := analyticAt_iterate_dslope (analyticAt_Φ ts) 6
  have hΘ : AnalyticAt ℂ ((fun q : ℂ ↦ q) * Ψ) 0 := analyticAt_id.mul hΨ
  have hfac := iterate_dslope_factor 6 (Φ ts) (fun j hj ↦ by
    rw [← coeff_taylorSeries]; exact hc j hj)
  have hF : Fq ts = fun z : ℍ ↦ ((fun q : ℂ ↦ q) * Ψ) (Function.Periodic.qParam 1 z) := by
    funext z
    have hq : Function.Periodic.qParam 1 (z : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
    have h1 := qParam_mul_Fq ts hg z
    rw [hfac] at h1
    apply mul_left_cancel₀ (pow_ne_zero 5 hq)
    rw [h1]
    simp only [Pi.mul_apply]
    ring
  refine ⟨?_, ?_⟩
  · rw [hF]
    have ht := hΘ.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
    have h0 : ((fun q : ℂ ↦ q) * Ψ) 0 = 0 := by simp
    rw [h0] at ht
    exact ht
  · intro m
    have hcf := TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq one_pos
      hΘ.continuousAt
    rw [hF, TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries (hΘ.congr hcf.symm),
      taylorSeries_congr hcf]
    have hId : AnalyticAt ℂ (fun q : ℂ ↦ q) 0 := analyticAt_id
    rw [taylorSeries_mul hId hΨ, taylorSeries_id]
    cases m with
    | zero => simp [hc 5 (by norm_num)]
    | succ k =>
      rw [coeff_succ_X_mul, hΨdef, coeff_taylor_iterate, show k + 1 + 5 = k + 6 by omega]

/-! ### Modularity on `Γ₀(105)` -/

theorem coprime_of_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 105) : IsCoprime (105 : ℤ) (γ 1 1) := by
  obtain ⟨m, hm⟩ : (105 : ℤ) ∣ γ 1 0 := by exact_mod_cast mem_Gamma0_iff_dvd.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨-(γ 0 1 * m), γ 0 0, ?_⟩
  rw [hm] at hdet
  linear_combination hdet

theorem kron_pm {p d : ℤ} (hp : p ∣ 105) (hd : IsCoprime (105 : ℤ) d) :
    (kroneckerSym p d : ℂ) = 1 ∨ (kroneckerSym p d : ℂ) = -1 := by
  have h := sq_intCast_kroneckerSym_eq_one (R := ℂ)
    (Int.isCoprime_iff_gcd_eq_one.mp (hd.of_isCoprime_of_dvd_left hp))
  rw [sq] at h
  exact mul_self_eq_one_iff.mp h

theorem char_one (x3 x5 x7 : ℂ) (h3 : x3 = 1 ∨ x3 = -1) (h5 : x5 = 1 ∨ x5 = -1)
    (h7 : x7 = 1 ∨ x7 = -1) (a1 a3 a5 a7 a15 a21 a35 a105 : ℤ)
    (p3 : Even (a3 + a15 + a21 + a105)) (p5 : Even (a5 + a15 + a35 + a105))
    (p7 : Even (a7 + a21 + a35 + a105)) :
    (1 : ℂ) ^ a1 * x3 ^ a3 * x5 ^ a5 * x7 ^ a7 * (x3 * x5) ^ a15 * (x3 * x7) ^ a21 *
      (x5 * x7) ^ a35 * (x3 * x5 * x7) ^ a105 = 1 := by
  have n3 : x3 ≠ 0 := by rcases h3 with rfl | rfl <;> norm_num
  have n5 : x5 ≠ 0 := by rcases h5 with rfl | rfl <;> norm_num
  have n7 : x7 ≠ 0 := by rcases h7 with rfl | rfl <;> norm_num
  have key : (1 : ℂ) ^ a1 * x3 ^ a3 * x5 ^ a5 * x7 ^ a7 * (x3 * x5) ^ a15 * (x3 * x7) ^ a21 *
      (x5 * x7) ^ a35 * (x3 * x5 * x7) ^ a105 = x3 ^ (a3 + a15 + a21 + a105) *
        x5 ^ (a5 + a15 + a35 + a105) * x7 ^ (a7 + a21 + a35 + a105) := by
    simp only [one_zpow, mul_zpow, zpow_add₀ n3, zpow_add₀ n5, zpow_add₀ n7]
    ring
  rw [key]
  rcases h3 with rfl | rfl <;> rcases h5 with rfl | rfl <;> rcases h7 with rfl | rfl <;>
    simp [Even.neg_one_zpow, p3, p5, p7]

/-- The character of each eta quotient is trivial on `Γ₀(105)`. -/
theorem scalar_one {e : List ℤ} (hg : GoodP e) {d : ℤ} (hd : IsCoprime (105 : ℤ) d) :
    (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ (105 : ℕ).divisors, (kroneckerSym δ d : ℂ) ^ rOf e δ = 1 := by
  obtain ⟨-, -, -, -, -, p3, p5, p7, -⟩ := hg
  have hm : (kroneckerSym (-1) d : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one
      (Int.isCoprime_iff_gcd_eq_one.mp isCoprime_one_left.neg_left)
  have hmul : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 →
      (kroneckerSym (a * b) d : ℂ) = kroneckerSym a d * kroneckerSym b d := by
    intro a b ha hb
    rw [kroneckerSym_mul_left ha hb, Int.cast_mul]
  have h15 : (kroneckerSym 15 d : ℂ) = kroneckerSym 3 d * kroneckerSym 5 d := by
    rw [← hmul 3 5 (by norm_num) (by norm_num)]; norm_num
  have h21 : (kroneckerSym 21 d : ℂ) = kroneckerSym 3 d * kroneckerSym 7 d := by
    rw [← hmul 3 7 (by norm_num) (by norm_num)]; norm_num
  have h35 : (kroneckerSym 35 d : ℂ) = kroneckerSym 5 d * kroneckerSym 7 d := by
    rw [← hmul 5 7 (by norm_num) (by norm_num)]; norm_num
  have h105 : (kroneckerSym 105 d : ℂ) = kroneckerSym 3 d * kroneckerSym 5 d * kroneckerSym 7 d := by
    rw [← hmul 3 5 (by norm_num) (by norm_num), ← hmul (3 * 5) 7 (by norm_num) (by norm_num)]
    norm_num
  rw [hm, one_mul, prod_divisors105 (fun δ : ℕ ↦ (kroneckerSym (δ : ℤ) d : ℂ) ^ rOf e δ)]
  simp only [Nat.cast_ofNat, Nat.cast_one, kroneckerSym_one_left, Int.cast_one]
  rw [h15, h21, h35, h105]
  exact char_one _ _ _ (kron_pm (by norm_num) hd) (kron_pm (by norm_num) hd)
    (kron_pm (by norm_num) hd) _ _ _ _ _ _ _ _ (Int.even_iff.mpr p3) (Int.even_iff.mpr p5)
    (Int.even_iff.mpr p7)

theorem etaH_slash {e : List ℤ} (hg : GoodP e) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 105) :
    etaH e ∣[(2 : ℤ)] γ = etaH e := by
  have hk := hg.2.1
  have h24 := hg.2.2.1
  have h24' := hg.2.2.2.1
  show (fun τ : ℍ ↦ etaQuotient 105 (rOf e) τ) ∣[(2 : ℤ)] γ = fun τ : ℍ ↦ etaQuotient 105 (rOf e) τ
  rw [etaQuotient_slash_eq_smul hk h24 h24' hγ, scalar_one hg (coprime_of_mem hγ), one_smul]

theorem Fq_slash (ts : List (ℚ × List ℤ)) (γ : SL(2, ℤ)) :
    Fq ts ∣[(2 : ℤ)] γ = (ts.map fun t ↦ (t.1 : ℂ) • (etaH t.2 ∣[(2 : ℤ)] γ)).sum := by
  induction ts with
  | nil => rw [Fq_nil, SlashAction.zero_slash]; rfl
  | cons t ts ih => rw [Fq_cons, SlashAction.add_slash, ModularForm.SL_smul_slash, ih]; rfl

theorem Fq_eq_sum (ts : List (ℚ × List ℤ)) : Fq ts = (ts.map fun t ↦ (t.1 : ℂ) • etaH t.2).sum := by
  induction ts with
  | nil => exact Fq_nil
  | cons t ts ih => rw [Fq_cons, ih]; rfl

theorem Fq_slash_eq (ts : List (ℚ × List ℤ)) (hg : ∀ t ∈ ts, GoodP t.2) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 105) : Fq ts ∣[(2 : ℤ)] γ = Fq ts := by
  rw [Fq_slash, Fq_eq_sum]
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [etaH_slash (hg t ht) hγ]

theorem mdiff_Fq : ∀ ts : List (ℚ × List ℤ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Fq ts)
  | [] => by rw [Fq_nil]; exact mdifferentiable_const
  | t :: ts => by
    rw [Fq_cons]
    exact ((mdifferentiable_etaQuotient 105 (rOf t.2)).const_smul _).add (mdiff_Fq ts)

theorem zero_sum {ι : Type*} (l : List ι) (g : ι → ℍ → ℂ)
    (h : ∀ i ∈ l, UpperHalfPlane.IsZeroAtImInfty (g i)) :
    UpperHalfPlane.IsZeroAtImInfty (l.map g).sum := by
  induction l with
  | nil => exact Filter.zero_zeroAtFilter _
  | cons i l ih =>
    exact Filter.ZeroAtFilter.add (h i (by simp)) (ih fun j hj ↦ h j (by simp [hj]))

theorem coeff_taylor_Φ_zero (ts : List (ℚ × List ℤ)) (htm : ∀ t ∈ ts, TermOK t)
    (hcanc : ∀ j < 6, (formJ ts).getD j 0 = 0) :
    ∀ j < 6, coeff j (taylorSeries (Φ ts) 0) = 0 := by
  intro j hj
  rw [coeff_taylor_Φ ts htm j (by rw [L_eq]; omega), hcanc j hj, Rat.cast_zero]

/-- **The actual cusp form** `Σ c η_e ∈ S₂(Γ₀(105))` attached to a list of terms satisfying the
per-term conditions and the cancellation of principal parts. -/
noncomputable def mkCusp (ts : List (ℚ × List ℤ)) (htm : ∀ t ∈ ts, TermOK t)
    (hcanc : ∀ j < 6, (formJ ts).getD j 0 = 0) : Trace105.S where
  toFun := Fq ts
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
    exact Fq_slash_eq ts (fun t ht ↦ (htm t ht).1) hγ
  holo' := mdiff_Fq ts
  zero_at_cusps' hcusp := by
    have hg : ∀ t ∈ ts, GoodP t.2 := fun t ht ↦ (htm t ht).1
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hcusp.mono (Subgroup.map_le_range _ _))]
    intro γ _
    by_cases h105 : (105 : ℤ) ∣ γ 1 0
    · have hγ : γ ∈ Gamma0 105 := mem_Gamma0_iff_dvd.mpr (by exact_mod_cast h105)
      rw [Fq_slash_eq ts hg hγ]
      exact (Fq_analysis ts hg (coeff_taylor_Φ_zero ts htm hcanc)).1
    · rw [Fq_slash]
      apply zero_sum
      intro t ht
      apply Filter.ZeroAtFilter.smul
      refine (isZeroAtImInfty_etaQuotient_slash_iff 105 (rOf t.2) (hg t ht).2.1 γ).mpr ?_
      rw [← etaQuotientOrder_gcd]
      apply (hg t ht).2.2.2.2.1
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by norm_num⟩
      · intro h
        apply h105
        have h' := Nat.gcd_dvd_right 105 (γ 1 0).natAbs
        rw [h] at h'
        exact_mod_cast Int.natCast_dvd.mpr h'

theorem coe_mkCusp (ts : List (ℚ × List ℤ)) (htm : ∀ t ∈ ts, TermOK t)
    (hcanc : ∀ j < 6, (formJ ts).getD j 0 = 0) : ⇑(mkCusp ts htm hcanc) = Fq ts := rfl

theorem coeff_mkCusp (ts : List (ℚ × List ℤ)) (htm : ∀ t ∈ ts, TermOK t)
    (hcanc : ∀ j < 6, (formJ ts).getD j 0 = 0) (m : ℕ) (hm : m + 5 < L) :
    coeff m (UpperHalfPlane.qExpansion 1 (mkCusp ts htm hcanc : ℍ → ℂ)) =
      ((formJ ts).getD (m + 5) 0 : ℂ) := by
  rw [coe_mkCusp, (Fq_analysis ts (fun t ht ↦ (htm t ht).1)
    (coeff_taylor_Φ_zero ts htm hcanc)).2 m, coeff_taylor_Φ ts htm _ hm]

end Analytic

/-! ### The thirteen forms, the Hecke matrix, and the trace bound -/

section Final

open CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm

/-- **The thirteen actual cusp forms** in `S₂(Γ₀(105))`, from `Paper60.Eta105Data.forms`. -/
noncomputable def F (i : Fin 13) : Trace105.S :=
  mkCusp (forms.getD i []) (allTerm_prop i) (fun j hj ↦ cancel_prop i ⟨j, hj⟩)

theorem coeff_F (i : Fin 13) {m : ℕ} (hm : m ≤ 352) :
    (UpperHalfPlane.qExpansion 1 (F i : UpperHalfPlane → ℂ)).coeff m = (fc i m : ℂ) := by
  rw [F, coeff_mkCusp _ _ _ m (by rw [L_eq]; omega)]
  rfl

theorem index_G0 : Nat.card (𝒮ℒ ⧸ Trace105.G0.subgroupOf 𝒮ℒ) = 192 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, show (105 : ℕ) = 3 * 35 by norm_num,
    Gamma0_index_mul_of_coprime (by norm_num), show (35 : ℕ) = 5 * 7 by norm_num,
    Gamma0_index_mul_of_coprime (by norm_num), Gamma0_prime_index 3 (by norm_num),
    Gamma0_prime_index 5 (by norm_num), Gamma0_prime_index 7 (by norm_num)]

/-- Sturm bound on `S₂(Γ₀(105))`: coefficients `0, …, 32` determine a form. -/
theorem eq_of_coeff (f g : Trace105.S)
    (h : ∀ n ≤ 32, (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff n =
      (UpperHalfPlane.qExpansion 1 (g : UpperHalfPlane → ℂ)).coeff n) : f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [index_G0] at hi
  have hi' : i ≤ 32 := by norm_num at hi; omega
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  exact h i hi'

/-- **The recorded matrix identity**, proved by Sturm: `T₁₁ F_i = Σ_j M i j F_j`. -/
theorem T_F (i : Fin 13) : Trace105.T (F i) = ∑ j : Fin 13, (Mq i j : ℂ) • F j := by
  apply eq_of_coeff
  intro n hn
  have hR : (UpperHalfPlane.qExpansion 1 ⇑(∑ j : Fin 13, (Mq i j : ℂ) • F j)).coeff n =
      ∑ j : Fin 13, (Mq i j : ℂ) * (fc j n : ℂ) := by
    rw [← Trace105.coeffLinear_apply, map_sum]
    simp only [map_smul, Trace105.coeffLinear_apply, coeff_F _ (show n ≤ 352 by omega),
      smul_eq_mul]
  rw [hR, Trace105.coeff_T_full, coeff_F i (show 11 * n ≤ 352 by omega)]
  have hk := hecke_prop i ⟨n, by omega⟩
  simp only at hk
  split_ifs with h11
  · rw [coeff_F i (show n / 11 ≤ 352 by omega)]
    rw [if_pos h11] at hk
    exact_mod_cast hk
  · rw [if_neg h11] at hk
    exact_mod_cast hk

/-- The coefficient vector `(a₁, …, a₁₃)`. -/
noncomputable def coeffVec : Trace105.S →ₗ[ℂ] (Fin 13 → ℂ) :=
  LinearMap.pi fun j : Fin 13 ↦ Trace105.coeffLinear ((j : ℕ) + 1)

theorem coeffVec_F (i : Fin 13) : coeffVec (F i) = (pivM.map (Rat.castHom ℂ)) i := by
  funext j
  have hj := j.isLt
  simp only [coeffVec, LinearMap.pi_apply, Trace105.coeffLinear_apply, Matrix.map_apply, pivM,
    Matrix.of_apply, Rat.coe_castHom]
  exact coeff_F i (by omega)

/-- **Linear independence** of the thirteen forms, from the invertibility of the pivot matrix. -/
theorem F_linearIndependent : LinearIndependent ℂ F := by
  have hU : IsUnit (pivM.map (Rat.castHom ℂ)) := by
    have h : pivM.map (Rat.castHom ℂ) * pivInvM.map (Rat.castHom ℂ) = 1 := by
      rw [← Matrix.map_mul, pivM_mul_inv]
      simp
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h)
  have hrow := Matrix.linearIndependent_rows_of_isUnit hU
  apply LinearIndependent.of_comp coeffVec
  convert hrow using 1
  funext i
  exact coeffVec_F i

/-- The span of the thirteen forms. -/
noncomputable def W : Submodule ℂ Trace105.S := Submodule.span ℂ (Set.range F)

theorem W_stable : ∀ f ∈ W, Trace105.T f ∈ W := by
  have hle : W ≤ W.comap Trace105.T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    show Trace105.T (F i) ∈ W
    rw [T_F]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact fun f hf ↦ hle hf

/-- The basis of `W` given by the thirteen forms. -/
noncomputable def bW : Module.Basis (Fin 13) ℂ W := Module.Basis.span F_linearIndependent

theorem bW_apply (i : Fin 13) : (bW i : Trace105.S) = F i :=
  congrArg Subtype.val (Module.Basis.span_apply F_linearIndependent i)

/-- **The matrix of `T₁₁` on `W`** in the basis of eta-quotient forms is the transpose of the
recorded row matrix. -/
theorem toMatrix_bW :
    LinearMap.toMatrix bW bW (Trace105.T.restrict W_stable) =
      Matrix.transpose (Mq.map (Rat.castHom ℂ)) := by
  ext i j
  have hT : Trace105.T.restrict W_stable (bW j) = ∑ l : Fin 13, (Mq j l : ℂ) • bW l := by
    apply Subtype.ext
    simp only [LinearMap.coe_restrict_apply, Submodule.coe_sum, Submodule.coe_smul, bW_apply, T_F]
  rw [LinearMap.toMatrix_apply, hT, map_sum]
  simp [Finsupp.single_apply]

theorem trace_W :
    LinearMap.trace ℂ W (Trace105.T.restrict W_stable * Trace105.T.restrict W_stable) = 148 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ bW, LinearMap.toMatrix_mul, toMatrix_bW,
    ← Matrix.transpose_mul, Matrix.trace_transpose, ← Matrix.map_mul]
  have h : ((Mq * Mq).map (Rat.castHom ℂ)).trace = (((Mq * Mq).trace : ℚ) : ℂ) := by
    simp [Matrix.trace]
  rw [h, trace_Mq_sq]
  norm_num

/-- **Endpoint.** `144 < Re tr(T₁₁² | S₂(Γ₀(105)))` for the actual space and operator of
`Trace105`. -/
theorem result :
    144 < (LinearMap.trace ℂ Trace105.S (Trace105.T * Trace105.T)).re := by
  have h := Trace105.re_trace_T_sq_restrict_le W W_stable
  rw [trace_W] at h
  norm_num at h
  linarith

end Final

end Paper60.IndependentWork.Eta105Closure
