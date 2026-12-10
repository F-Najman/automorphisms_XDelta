import Paper60.FullScanTargets
import Paper60.FullScanWork.Verdict69
import Paper60.FullScanWork.Data69.ClassSmall

/-! # Proposition 6.9 at small levels: all `2 ≤ n ≤ 200`

The 76 flagged candidates up to 200 (the first 76 entries of the archived
`cm_exact_fails.txt`, used here only as a witness list) are exactly the levels
`2 ≤ n ≤ 200` with `n ∈ candidates ∧ flagged n` (`small_iff`).

Per level, in the kernel:
* factorization re-checked by `facB`, class numbers from the verified table `classSmall`;
* members: crude real membership `cand_small` (`log n ≥ 0`, `π < 3.15`, so
  `∏ ψ ≤ 15 ∏ uMax` gives `G n ≥ 1`) and an explicit even selection (`posSearch`);
* non-members: `negCheck` refutes every even selection (signed unit correction included). -/

namespace Paper60.FullScanWork.Small69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Fac69
open Paper60.FullScanWork.Disc69 Paper60.FullScanWork.Check69 Paper60.FullScanWork.Verdict69
open Paper60.FullScanWork.ClassTab69 Paper60.FullScanWork.Cand69 Paper60.FullScanWork.Defs
open Real

/-- The flagged candidates up to 200 (witness list). -/
def smallFails : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27, 28, 32,
    33, 36, 39, 40, 42, 45, 48, 49, 52, 54, 55, 56, 57, 60, 63, 64, 66, 69, 72, 75, 80, 81, 84,
    92, 96, 99, 100, 108, 112, 117, 120, 126, 128, 132, 135, 138, 141, 144, 147, 150, 160, 162,
    168, 171, 175, 180, 184, 189, 192, 196, 200]

theorem smallFails_length : smallFails.length = 76 := by decide

/-- Crude membership valid for every `n ≥ 2`. -/
theorem cand_small {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (h2 : 2 ≤ n)
    (hc : (fs.map fun pe => psiF pe.1 pe.2).prod ≤ 15 * (fs.map fun pe => uMax pe.1 pe.2).prod) :
    n ∈ candidates := by
  refine ⟨h2, le_trans ?_ (G_ge h)⟩
  set U := (fs.map fun pe => uMax pe.1 pe.2).prod
  set P := (fs.map fun pe => psiF pe.1 pe.2).prod
  have hP : 0 < P := by
    apply List.prod_pos
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨pe, hpe, rfl⟩ := hx
    have := (h.prime pe hpe).pos
    unfold psiF; positivity
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  have hcr : (P:ℝ) ≤ 15 * U := by exact_mod_cast hc
  have hQ : (1:ℝ) / 15 ≤ (U:ℝ) / P := by
    rw [div_le_div_iff₀ (by norm_num) hPr]; linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h24 : (24:ℝ) / 3.15 ≤ 24 / π := div_le_div_of_nonneg_left (by norm_num) hpi0 hpi.le
  have hQ0 : (0:ℝ) ≤ (U:ℝ) / P := by positivity
  calc (1:ℝ) ≤ 24 / 3.15 * (0 + 2) * (1 / 15) := by norm_num
    _ ≤ 24 / π * (Real.log n + 2) * ((U:ℝ) / P) := by
      apply mul_le_mul (mul_le_mul h24 (by linarith) (by norm_num) (by positivity)) hQ
        (by norm_num) (by positivity)

def candS (fs : List (ℕ × ℕ)) : Bool :=
  (fs.map fun pe => psiF pe.1 pe.2).prod ≤ 15 * (fs.map fun pe => uMax pe.1 pe.2).prod

/-- Verdict against an arbitrary target list `L` (valid for every `n ≥ 2`). -/
def verdictL (L : List ℕ) (n : ℕ) (tbl : List (ℕ × ℕ × ℕ)) : Bool :=
  let fs := factorL n
  facB n fs && covers tbl (discGen n fs) &&
    (if n ∈ L then candS fs && posSearch n fs (hclOf tbl) else negCheck n fs (hclOf tbl))

theorem verdictL_sound {L : List ℕ} {n : ℕ} {tbl : List (ℕ × ℕ × ℕ)} (h2 : 2 ≤ n)
    (htab : tabOK tbl = true) (hv : verdictL L n tbl = true) :
    (n ∈ candidates ∧ flagged n ↔ n ∈ L) := by
  unfold verdictL at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨hfac, hcov⟩, hrest⟩ := hv
  have h := facB_sound hfac
  have hH := hcl_eq_all htab hcov
  by_cases hmem : n ∈ L
  · simp only [hmem, ↓reduceIte, Bool.and_eq_true] at hrest
    refine ⟨fun _ => hmem, fun _ => ⟨cand_small h h2 ?_, flagged_of_search h _ hH hrest.2⟩⟩
    have := hrest.1
    unfold candS at this
    simpa using this
  · simp only [hmem, ↓reduceIte] at hrest
    exact ⟨fun hc => absurd hc.2 (not_flagged h _ (fun D hD => (hH D hD).le) hrest),
      fun h' => absurd h' hmem⟩

set_option maxRecDepth 100000 in
theorem tab_ok : tabOK Data69.classSmall = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem range_ok :
    (List.range' 2 199).all (fun n => verdictL smallFails n Data69.classSmall) = true := by
  decide +kernel

/-- Every level `2 ≤ n ≤ 200`. -/
theorem small_iff : ∀ n : ℕ, 2 ≤ n → n ≤ 200 → (n ∈ candidates ∧ flagged n ↔ n ∈ smallFails) := by
  intro n h1 h2
  exact verdictL_sound h1 tab_ok
    (List.all_eq_true.mp range_ok n (List.mem_range'_1.mpr ⟨h1, by omega⟩))

/-- Levels `0` and `1` are not candidates. -/
theorem not_cand_lt_two {n : ℕ} (h : n < 2) : n ∉ candidates := fun hc => by
  have := hc.1; omega

theorem mem_smallFails_le {n : ℕ} (h : n ∈ smallFails) : 2 ≤ n ∧ n ≤ 200 := by
  simp only [smallFails, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- All levels `n ≤ 200`. -/
theorem le200_iff : ∀ n : ℕ, n ≤ 200 → (n ∈ candidates ∧ flagged n ↔ n ∈ smallFails) := by
  intro n h
  by_cases h2 : 2 ≤ n
  · exact small_iff n h2 h
  · constructor
    · rintro ⟨hc, -⟩; exact absurd hc (not_cand_lt_two (by omega))
    · intro hm; have := (mem_smallFails_le hm).1; omega

end Paper60.FullScanWork.Small69
