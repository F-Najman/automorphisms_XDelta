import Paper60.CharacterHeckeWork.Hecke510.Result

/-! # Stage Hecke504: kernel jets through `q²⁰⁹` (reusable)

Hecke510's jet machinery (`Data.lean`, `Eta51.lean`) is fixed at truncation `117`. A `T₁₃`
relation at level `42` (Sturm bound `16`) needs the coefficients through `13·16 = 208`, so this
file ports it to truncation `L = 210`. Euler factors `∏(1 - q^{dn})` are expanded with the
pentagonal indices `-11, …, 11` (all pentagonal numbers `< 210`).

* `sparseMul d a` multiplies a jet by `∏ (1 - q^{dn})` (`represents_sparseMul`).
* `invEuler d a` divides a jet by it. It is an unverified helper: its output is accepted only
  through a kernel check `sparseMul d b = a` (`represents_sparseDiv`).
* `represents_mono`: the jet of `Xᵃ`.

Everything is generic in `d` and reusable at any level. -/

namespace Paper60.CharacterHeckeWork.Hecke504

open PowerSeries

/-- Truncation length: coefficients `0, …, 209`. -/
def L : ℕ := 210

theorem L_eq : L = 210 := rfl

abbrev Jet := List ℤ

def addJ : Jet → Jet → Jet
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addJ a b

def negJ (a : Jet) : Jet := a.map (fun x ↦ -x)

def shiftJ (s : ℕ) (a : Jet) : Jet := if L ≤ s then [] else (List.replicate s 0 ++ a).take L

def pentIdx : List ℤ := (List.range 23).map (fun i ↦ (i : ℤ) - 11)

def sgnTerm (k : ℤ) (a : Jet) : Jet := if k % 2 = 0 then a else negJ a

/-- Multiplication by the expanded pentagonal series `∏ (1 - q^{d n})`, truncated. -/
def sparseMul (d : ℕ) (a : Jet) : Jet :=
  pentIdx.foldr (fun k acc ↦ addJ (sgnTerm k (shiftJ (d * pentagonal k) a)) acc) []

/-- Division by the expanded Euler function (unverified helper, checked by `sparseMul`). -/
def invEuler (d : ℕ) (a : Jet) : Jet :=
  (List.range ((L - 1) / d)).foldl
    (fun acc n ↦ Paper60.CharacterHeckeWork.Hecke510.invOneSub (d * (n + 1)) L acc) a

def mono (a : ℕ) : Jet := (List.range L).map (fun n ↦ if n = a then 1 else 0)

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
  by_cases hL : L ≤ s
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hL), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hL), List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hn]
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

/-- A list represents a power series through degree `L - 1 = 209`. -/
def represents (j : Jet) (p : PowerSeries ℤ) : Prop := ∀ n, n < L → j.getD n 0 = coeff n p

private def pentagonalCoeff (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-11 : ℤ) 11, if pentagonal k = n then (k.negOnePow : ℤ) else 0

private theorem pentagonal_index_bound {k : ℤ} (hk : pentagonal k < 210) :
    k ∈ Finset.Icc (-11 : ℤ) 11 := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra h
    have hc : k ≤ -12 := by omega
    have ha := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic (0 : ℤ) from by simpa using hc.trans (by decide : (-12 : ℤ) ≤ 0))
      (show (-12 : ℤ) ∈ Set.Iic 0 from by decide) hc
    have hb : (210 : ℕ) ≤ pentagonal (-12) := by decide
    omega
  · by_contra h
    have hc : 12 ≤ k := by omega
    have ha := pentagonal_strictMonoOn.monotoneOn
      (show (12 : ℤ) ∈ Set.Ici 0 from by decide)
      (show k ∈ Set.Ici (0 : ℤ) from by simpa using (by decide : (0 : ℤ) ≤ 12).trans hc) hc
    have hb : (210 : ℕ) ≤ pentagonal 12 := by decide
    omega

private theorem pentagonalCoeff_eq_coeff {n : ℕ} (hn : n < 210) :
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
  ∑ k ∈ Finset.Icc (-11 : ℤ) 11, PowerSeries.C (k.negOnePow : ℤ) * X ^ (d * pentagonal k)

private theorem trunc_pentagonal (d : ℕ) (hd : d ≠ 0) :
    trunc L (truncatedPentagonal d) = trunc L (expand d hd (pentagonalSeries ℤ)) := by
  apply trunc_eq_trunc_iff.mpr
  intro n hn
  rw [L_eq] at hn
  rw [truncatedPentagonal, coeff_expand, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hm : m < 210 := by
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

theorem pentIdx_toFinset : pentIdx.toFinset = Finset.Icc (-11 : ℤ) 11 := by decide

theorem pentIdx_nodup : pentIdx.Nodup := by decide

theorem sgnZ_eq (k : ℤ) : sgnZ k = (k.negOnePow : ℤ) := by
  unfold sgnZ
  split_ifs with h
  · rw [Int.negOnePow_even k (Int.even_iff.mpr h)]; rfl
  · rw [Int.negOnePow_odd k (Int.odd_iff.mpr (by omega))]; rfl

/-- **Multiplication by `∏ (1 - q^{dn})`** is computed by `sparseMul` through `q²⁰⁹`. -/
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

/-- **Division by `∏ (1 - q^{dn})`**: a jet `b` with `sparseMul d b = a` represents the quotient. -/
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

theorem represents_mono (a : ℕ) : represents (mono a) (X ^ a) := by
  intro n hn
  rw [mono, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, coeff_X_pow]
  simp

end Paper60.CharacterHeckeWork.Hecke504
