import Paper60.FullScanWork.FixedPoint

/-! # Gluing table chunks

`TabOK` of a concatenation follows from `TabOK` of the pieces and a gap check at the seam. -/

namespace Paper60.FullScanWork.TableSound

open Paper60.FullScanWork.Checker Paper60.FullScanWork.FixedPoint

/-- Seam check between consecutive chunks. -/
def seamOK : Option PEnt → Option PEnt → Bool
  | some a, some b => decide (a.q < b.q) && gapOK a.q b.q b.q
  | _, _ => false

theorem seamOK_sound {a b : PEnt} (ha : 2 ≤ a.q) (h : seamOK (some a) (some b) = true) :
    a.q < b.q ∧ Gap a.q b.q := by
  simp only [seamOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, gapOK_sound a.q ha b.q b.q h.2⟩

theorem Consec_cons {d : PEnt} {l : List PEnt} (h : Consec (d :: l)) : Consec l := by
  cases l with
  | nil => trivial
  | cons d' l => exact h.2

theorem Consec_append : ∀ (l1 l2 : List PEnt), Consec l1 → Consec l2 →
    (∀ a ∈ l1.getLast?, ∀ b ∈ l2.head?, a.q < b.q ∧ Gap a.q b.q) → Consec (l1 ++ l2)
  | [], l2, _, h2, _ => by simpa using h2
  | [a], [], _, _, _ => trivial
  | [a], b :: l2, _, h2, hj => ⟨hj a (by simp) b (by simp), h2⟩
  | a :: a' :: l1, l2, h1, h2, hj => by
    refine ⟨h1.1, ?_⟩
    have := Consec_append (a' :: l1) l2 h1.2 h2 (by
      intro x hx y hy; apply hj x _ y hy
      simpa [List.getLast?_cons_cons] using hx)
    simpa using this

theorem TabOK_append {l1 l2 : List PEnt} (h1 : TabOK l1) (h2 : TabOK l2)
    (hs : seamOK l1.getLast? l2.head? = true) : TabOK (l1 ++ l2) := by
  refine ⟨?_, Consec_append l1 l2 h1.2 h2.2 ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact h1.1 d hd
    · exact h2.1 d hd
  · intro a ha b hb
    rw [Option.mem_def] at ha hb
    rw [ha, hb] at hs
    have hal : a ∈ l1 := List.mem_of_getLast? ha
    exact seamOK_sound (by have := (h1.1 a hal).ge11; omega) hs

end Paper60.FullScanWork.TableSound
