import Paper60.FullScanWork.Check69
import Paper60.FullScanWork.ClassBound69

/-! # Selection-free refutation (C: the initial `opt` bound)

`crude n fs hcl = Σ_D hcl(D) (∏_p max_c |L_p(D,c)| + ∏_p max_c |C_p(D,c)|)` bounds the score of
every local selection.  `not_flagged_crude` : if `24 · crude < threshold12` then `n` is not
flagged.  With `hcl = formulaH` the hypothesis on class numbers is discharged uniformly by
`classBound_le_formula` (`not_flagged_formula`). -/

namespace Paper60.FullScanWork.Crude69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Fac69
open Paper60.FullScanWork.Disc69 Paper60.FullScanWork.Local69 Paper60.FullScanWork.Check69
open Paper60.FullScanWork.ClassBound69

def mAbs (p e D : ℕ) (corr : Bool) : ℕ :=
  ((codes p e).map fun c => (lwF p e D c corr).natAbs).foldr max 0

def crude (n : ℕ) (fs : List (ℕ × ℕ)) (hcl : ℕ → ℕ) : ℤ :=
  ((discGen n fs).map fun D =>
    (hcl D : ℤ) * (((fs.map fun pe => mAbs pe.1 pe.2 D false).prod : ℕ) +
      (if D > 4 then ((fs.map fun pe => mAbs pe.1 pe.2 D true).prod : ℕ) else 0))).sum

def crudeCheck (n : ℕ) (fs : List (ℕ × ℕ)) (hcl : ℕ → ℕ) : Bool :=
  decide (0 < thrF n fs) && decide (discGen n fs).Nodup && decide (24 * crude n fs hcl < thrF n fs)

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem abs_prod_le (D : ℕ) (corr : Bool) (g : ℕ × ℕ → ℕ) :
    ∀ fs : List (ℕ × ℕ), (∀ pe ∈ fs, g pe ∈ codes pe.1 pe.2) →
      |(fs.map fun pe => lwF pe.1 pe.2 D (g pe) corr).prod| ≤
        (((fs.map fun pe => mAbs pe.1 pe.2 D corr).prod : ℕ) : ℤ)
  | [], _ => by simp
  | pe :: fs, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.map_cons, List.prod_cons, abs_mul, Nat.cast_mul]
    have h1 : |lwF pe.1 pe.2 D (g pe) corr| ≤ (mAbs pe.1 pe.2 D corr : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast le_foldr_max (List.mem_map_of_mem (f := fun c =>
        (lwF pe.1 pe.2 D c corr).natAbs) h.1)
    exact mul_le_mul h1 (abs_prod_le D corr g fs h.2) (abs_nonneg _) (by positivity)

theorem not_flagged_crude {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hcl : ℕ → ℕ)
    (hH : ∀ D ∈ discGen n fs, classBound D ≤ hcl D) (hc : crudeCheck n fs hcl = true) :
    ¬ flagged n := by
  unfold crudeCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hthr, hnd⟩, hlt⟩ := hc
  rintro (hle | ⟨c, hsel, hge⟩)
  · rw [thr_eq h] at hle; omega
  · have hcodes : ∀ pe ∈ fs, c pe.1 ∈ codes pe.1 pe.2 := by
      intro pe hpe
      have hlt := ((fac_forall h (fun p e => localType p e (c p))).mp hsel.1) pe hpe
      simp only [codes, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨localType_lt hlt, hlt⟩
    have h1 := score_le h hnd hcl hH c
    have h2 : scoreUB n fs hcl (fs.map fun pe => c pe.1) ≤ crude n fs hcl := by
      unfold scoreUB crude
      apply sum_le_sum_map
      intro D _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold xF
      rw [zipWith_map_self, zipWith_map_self]
      have hl := abs_prod_le D false (fun pe => c pe.1) fs hcodes
      have hr := abs_prod_le D true (fun pe => c pe.1) fs hcodes
      apply max_le
      · split_ifs
        · have := le_abs_self (fs.map fun pe => lwF pe.1 pe.2 D (c pe.1) false).prod
          have := neg_abs_le (fs.map fun pe => lwF pe.1 pe.2 D (c pe.1) true).prod
          linarith
        · have := le_abs_self (fs.map fun pe => lwF pe.1 pe.2 D (c pe.1) false).prod
          linarith
      · split_ifs <;> positivity
    rw [thr_eq h] at hge
    omega

/-! ### Kernel-friendly version of `formulaH` (no well-founded `Nat.sqrt`/`Nat.log2`) -/

def newt : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f+1, D, x => let y := (x + D / x) / 2; if y < x then newt f D y else x

def sqA (D : ℕ) : ℕ := let x := newt 128 D D; if x * x < D then x + 1 else x

def blA : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, D => if D = 0 then 0 else blA f (D / 2) + 1

/-- Any `s` with `D ≤ s²` and `L` with `D < 2^L` are checked, else fall back to `formulaH`. -/
def formulaK (D : ℕ) : ℕ :=
  let s := sqA D
  let L := blA 128 D
  if D ≤ s * s ∧ D < 2 ^ L then (s * (7 * L + 20)) / 30 + 1 else formulaH D

theorem formulaH_le_formulaK {D : ℕ} (hD : 0 < D) : formulaH D ≤ formulaK D := by
  unfold formulaK
  simp only
  split_ifs with hc
  · obtain ⟨h1, h2⟩ := hc
    unfold formulaH
    have hs : (D - 1).sqrt + 1 ≤ sqA D := by
      by_contra hcon
      have : sqA D ≤ (D - 1).sqrt := by omega
      have h3 : sqA D * sqA D ≤ (D - 1).sqrt * (D - 1).sqrt := Nat.mul_le_mul this this
      have h4 := Nat.sqrt_le (D - 1)
      omega
    have hL : D.log2 + 1 ≤ blA 128 D := by
      have := (Nat.log2_lt (n := D) (by omega)).mpr h2
      omega
    apply Nat.add_le_add_right
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul hs (by omega)
  · exact le_rfl

theorem formula_ok {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) :
    ∀ D ∈ discGen n fs, classBound D ≤ formulaK D := by
  intro D hD
  obtain ⟨hdiv, hf⟩ := (disc_mem h D).mpr hD
  have hD0 := Nat.pos_of_mem_divisors hdiv
  exact (classBound_le_formula D hD0 hf).trans (formulaH_le_formulaK hD0)

theorem not_flagged_formula {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs)
    (hc : crudeCheck n fs formulaK = true) : ¬ flagged n :=
  not_flagged_crude h formulaK (formula_ok h) hc

theorem not_flagged_formula_exh {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs)
    (hc : negCheck n fs formulaK = true) : ¬ flagged n :=
  not_flagged h formulaK (formula_ok h) hc

end Paper60.FullScanWork.Crude69
