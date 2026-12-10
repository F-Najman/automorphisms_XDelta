import Paper60.FullScanWork.Crude69
import Paper60.FullScanWork.Verdict69

/-! # Refuting `flagged` without class-number tables

`negVerdict n = true → ¬ flagged n`: factorization by trial division (re-checked), then the
selection-free bound or, failing that, the exhaustive parity-aware search, both with the uniform
class-number bound `formulaH` (`classBound_le_formula`). -/

namespace Paper60.FullScanWork.Neg69

open Paper60.FullScanSpec Paper60.FullScanWork.Fac69 Paper60.FullScanWork.Check69
open Paper60.FullScanWork.Crude69 Paper60.FullScanWork.ClassBound69 Paper60.FullScanWork.Verdict69

def negVerdictF (n : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  facB n fs && (crudeCheck n fs formulaK || negCheck n fs formulaK)

def negVerdict (n : ℕ) : Bool := negVerdictF n (factorL n)

theorem negVerdictF_sound {n : ℕ} {fs : List (ℕ × ℕ)} (hv : negVerdictF n fs = true) :
    ¬ flagged n := by
  unfold negVerdictF at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hv
  obtain ⟨hfac, hc | hc⟩ := hv
  · exact not_flagged_formula (facB_sound hfac) hc
  · exact not_flagged_formula_exh (facB_sound hfac) hc

theorem negVerdict_sound {n : ℕ} (hv : negVerdict n = true) : ¬ flagged n :=
  negVerdictF_sound hv

theorem list_sound {L : List ℕ} (hv : L.all negVerdict = true) : ∀ n ∈ L, ¬ flagged n :=
  fun n hn => negVerdict_sound (List.all_eq_true.mp hv n hn)

open Paper60.FullScanWork.ClassTab69 Paper60.FullScanWork.Disc69 in
/-- With a verified table of exact class numbers as last resort (small levels). -/
def negVerdictT (tbl : List (ℕ × ℕ × ℕ)) (n : ℕ) : Bool :=
  let fs := factorL n
  facB n fs && (crudeCheck n fs formulaK || negCheck n fs formulaK ||
    (covers tbl (discGen n fs) && negCheck n fs (hclOf tbl)))

open Paper60.FullScanWork.ClassTab69 in
theorem negVerdictT_sound {tbl : List (ℕ × ℕ × ℕ)} (htab : tabOK tbl = true) {n : ℕ}
    (hv : negVerdictT tbl n = true) : ¬ flagged n := by
  unfold negVerdictT at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hv
  obtain ⟨hfac, (hc | hc) | ⟨hcov, hc⟩⟩ := hv
  · exact not_flagged_formula (facB_sound hfac) hc
  · exact not_flagged_formula_exh (facB_sound hfac) hc
  · exact not_flagged (facB_sound hfac) _ (fun D hD => (hcl_eq_all htab hcov D hD).le) hc

open Paper60.FullScanWork.ClassTab69 in
theorem listT_sound {tbl : List (ℕ × ℕ × ℕ)} (htab : tabOK tbl = true) {L : List ℕ}
    (hv : L.all (negVerdictT tbl) = true) : ∀ n ∈ L, ¬ flagged n :=
  fun n hn => negVerdictT_sound htab (List.all_eq_true.mp hv n hn)

end Paper60.FullScanWork.Neg69
