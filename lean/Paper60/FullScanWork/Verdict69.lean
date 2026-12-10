import Paper60.FullScanWork.Check69
import Paper60.FullScanWork.ClassTab69
import Paper60.FullScanWork.Cand69

/-! # Per-level verdicts for Proposition 6.9

`verdict n tbl = true` certifies `(n ∈ candidates ∧ flagged n ↔ n ∈ exactLevels)` for
`n ≥ 201` (`verdict_sound`):
* the factorization is produced by trial division and re-checked (`facB`);
* the class numbers of all generated discriminants come from a verified table (`tabOK`);
* for `n ∈ exactLevels`: crude real membership `cand_of` and an explicit even selection found
  by exhaustive search with `posCheck`;
* otherwise: `negCheck` refutes every even selection (no use of the candidate condition). -/

namespace Paper60.FullScanWork.Verdict69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Fac69
open Paper60.FullScanWork.Disc69 Paper60.FullScanWork.Check69
open Paper60.FullScanWork.ClassTab69 Paper60.FullScanWork.Cand69 Paper60.FullScanWork.Defs

/-! ## From a selection list to a function -/

def cOfSel (fs : List (ℕ × ℕ)) (cs : List ℕ) : ℕ → ℕ :=
  fun p => (((fs.map Prod.fst).zip cs).lookup p).getD 0

theorem map_lookup : ∀ (L cs : List ℕ), L.Nodup → cs.length = L.length →
    L.map (fun p => ((L.zip cs).lookup p).getD 0) = cs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: L, x :: cs, hnd, hl => by
    rw [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
      Option.getD_some, List.cons.injEq, true_and]
    refine Eq.trans ?_ (map_lookup L cs hnd.2 hl)
    apply List.map_congr_left
    intro q hq
    have : (q == p) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact hnd.1 hq
    simp [this]

theorem map_cOfSel {fs : List (ℕ × ℕ)} {cs : List ℕ} (hnd : (fs.map Prod.fst).Nodup)
    (hl : cs.length = fs.length) : fs.map (fun pe => cOfSel fs cs pe.1) = cs := by
  have := map_lookup (fs.map Prod.fst) cs hnd (by simpa using hl)
  rw [List.map_map] at this
  exact this

theorem prodL_length : ∀ (ls : List (List ℕ)) (cs : List ℕ), cs ∈ prodL ls →
    cs.length = ls.length
  | [], cs, h => by simp [prodL] at h; simp [h]
  | l :: ls, cs, h => by
    simp only [prodL, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, -, ys, hys, rfl⟩ := h
    simp [prodL_length ls ys hys]

def posSearch (n : ℕ) (fs : List (ℕ × ℕ)) (hcl : ℕ → ℕ) : Bool :=
  (allSels fs).any (posCheck n fs hcl)

theorem flagged_of_search {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hcl : ℕ → ℕ)
    (hH : ∀ D ∈ discGen n fs, classBound D = hcl D) (hs : posSearch n fs hcl = true) :
    flagged n := by
  obtain ⟨cs, hcs, hp⟩ := List.any_eq_true.mp hs
  have hl : cs.length = fs.length := by
    have := prodL_length _ cs hcs; simpa using this
  apply flagged_of h hcl hH (cOfSel fs cs)
  rw [map_cOfSel h.nodup hl]
  exact hp

/-! ## Trial-division factorization (re-checked by `facB`) -/

def stripF (d : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, m, k => (m, k)
  | f+1, m, k => if m % d = 0 then stripF d f (m / d) (k+1) else (m, k)

def factorAux : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, n, _, acc => if n > 1 then acc ++ [(n, 1)] else acc
  | fuel+1, n, d, acc =>
    if n ≤ 1 then acc
    else if d * d > n then acc ++ [(n, 1)]
    else if n % d = 0 then
      let r := stripF d n n 0
      factorAux fuel r.1 (d+1) (acc ++ [(d, r.2)])
    else factorAux fuel n (d+1) acc

def factorL (n : ℕ) : List (ℕ × ℕ) := factorAux n n 2 []

/-! ## Verdict -/

def candB (fs : List (ℕ × ℕ)) : Bool :=
  (fs.map fun pe => psiF pe.1 pe.2).prod ≤ 50 * (fs.map fun pe => uMax pe.1 pe.2).prod

def verdictF (n : ℕ) (fs : List (ℕ × ℕ)) (tbl : List (ℕ × ℕ × ℕ)) : Bool :=
  facB n fs && covers tbl (discGen n fs) &&
    (if n ∈ Levels.exactLevels then candB fs && posSearch n fs (hclOf tbl)
     else negCheck n fs (hclOf tbl))

def verdict (n : ℕ) (tbl : List (ℕ × ℕ × ℕ)) : Bool := verdictF n (factorL n) tbl

theorem verdictF_sound {n : ℕ} {fs : List (ℕ × ℕ)} {tbl : List (ℕ × ℕ × ℕ)} (h201 : 201 ≤ n)
    (htab : tabOK tbl = true) (hv : verdictF n fs tbl = true) :
    (n ∈ candidates ∧ flagged n ↔ n ∈ Levels.exactLevels) := by
  unfold verdictF at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨hfac, hcov⟩, hrest⟩ := hv
  have h := facB_sound hfac
  have hH := hcl_eq_all htab hcov
  by_cases hmem : n ∈ Levels.exactLevels
  · simp only [hmem, ↓reduceIte, Bool.and_eq_true] at hrest
    refine ⟨fun _ => hmem, fun _ => ⟨cand_of h h201 ?_, flagged_of_search h _ hH hrest.2⟩⟩
    have := hrest.1
    unfold candB at this
    simpa using this
  · simp only [hmem, ↓reduceIte] at hrest
    refine ⟨fun hc => absurd hc.2 (not_flagged h _ (fun D hD => (hH D hD).le) hrest),
      fun h' => absurd h' hmem⟩

theorem verdict_sound {n : ℕ} {tbl : List (ℕ × ℕ × ℕ)} (h201 : 201 ≤ n)
    (htab : tabOK tbl = true) (hv : verdict n tbl = true) :
    (n ∈ candidates ∧ flagged n ↔ n ∈ Levels.exactLevels) :=
  verdictF_sound h201 htab hv

theorem range_sound {a k : ℕ} {tbl : List (ℕ × ℕ × ℕ)} (ha : 201 ≤ a)
    (htab : tabOK tbl = true) (hv : (List.range' a k).all (fun n => verdict n tbl) = true) :
    ∀ n, a ≤ n → n < a + k → (n ∈ candidates ∧ flagged n ↔ n ∈ Levels.exactLevels) := by
  intro n h1 h2
  apply verdict_sound (by omega) htab
  exact List.all_eq_true.mp hv n (List.mem_range'_1.mpr ⟨h1, h2⟩)

end Paper60.FullScanWork.Verdict69
