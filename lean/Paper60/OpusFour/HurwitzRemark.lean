import Paper60.AutomorphismLiftingWork.Level36
import Paper60.AutomorphismLiftingWork.Level48
import Paper60.AutomorphismLiftingWork.Level49
import Paper60.AutomorphismLiftingWork.Level50
import Paper60.AutomorphismLiftingWork.Level64
import Paper60.AutomorphismLiftingWork.Level72
import Paper60.NearHurwitzWork.Level75
import Paper60.NearHurwitzWork.Level144
import Paper60.NearHurwitzWork.Level192
import Paper60.NearHurwitzWork.Row39Full

/-! # The ten curves of the Hurwitz remark

The remark `rem:hurwitz` of the working manuscript (over revision `395e542`) treats ten curves of
Table 1 by Hurwitz, Riemann–Hurwitz and stabilizer arguments: the levels
`36, 48, 49, 50, 64, 72, 75, 128, 144, 192`, i.e. the zero-based Table 1 indices
`13, 24, 25, 26, 31, 35, 36, 39, 40, 41`. This file collects the existing classifications on the
exact subgroups `NormalizerLean.Table1.entries i`:

* `hurwitzRows_levels` and `hurwitzRows_generators`: the rows have the levels and generators of
  the remark (with `-1` adjoined in every row, so `63 ≡ -1` at 64 and `127 ≡ -1` at 128);
* `hurwitzRows_modularCount`: the listed orders are the modular counts of Table 1;
* `hurwitz_remark`: on each row the curve has the listed genus and exactly the listed number of
  automorphisms, all of them modular.

The remark also prints the centralizer orders `128` and `32` of `t⁴` and `y²` at level 128. The
Lean proof (`NearHurwitzWork.Row39Full`) uses only the bounds `|C_G(t⁴)| ≥ 65` and
`[G : C_G(y²)] ≥ 5`; the exact centralizer orders are not verified here. -/

namespace Paper60.OpusFour

open Paper60.NearHurwitzWork

/-- A row of Table 1 with genus `g` and exactly `n` automorphisms, all modular. -/
def Table1Full (i : Fin 42) (g n : ℕ) : Prop :=
  let r := NormalizerLean.Table1.entries i
  letI : NeZero r.level := ⟨r.level_ne_zero⟩
  Analytic.genus (gammaDelta r.level r.subgroup) = g ∧
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = n ∧
    ∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u

/-- The curves of the remark: zero-based Table 1 index, genus and order. -/
def hurwitzRows : List (Fin 42 × ℕ × ℕ) :=
  [(13, 3, 48), (24, 5, 96), (25, 3, 168), (26, 4, 120), (31, 5, 192), (35, 9, 192),
    (36, 17, 240), (39, 17, 256), (40, 25, 576), (41, 41, 384)]

theorem hurwitzRows_levels :
    hurwitzRows.map (fun x => (NormalizerLean.Table1.entries x.1).level) =
      [36, 48, 49, 50, 64, 72, 75, 128, 144, 192] := by
  decide

theorem hurwitzRows_generators :
    hurwitzRows.map (fun x => ((NormalizerLean.Table1.entries x.1).generator₁,
      (NormalizerLean.Table1.entries x.1).generator₂,
      (NormalizerLean.Table1.entries x.1).generator₃)) =
      [(23, 1, 1), (37, 47, 1), (27, 1, 1), (29, 1, 1), (25, 63, 1), (47, 37, 1), (59, 1, 1),
        (25, 127, 1), (11, 71, 1), (91, 191, 1)] := by
  decide

theorem hurwitzRows_modularCount :
    ∀ x ∈ hurwitzRows, (NormalizerLean.Table1.entries x.1).modularCount = x.2.2 := by
  decide

/-- **The ten curves of the Hurwitz remark**: each has the listed genus and exactly the listed
number of automorphisms, all of them modular. -/
theorem hurwitz_remark : ∀ x ∈ hurwitzRows, Table1Full x.1 x.2.1 x.2.2 := by
  intro x hx
  simp only [hurwitzRows, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table1_row13_genus_full_aut
  · exact table1_row24_genus_full_aut
  · exact table1_row25_genus_full_aut
  · exact table1_row26_genus_full_aut
  · exact table1_row31_genus_full_aut
  · exact table1_row35_genus_full_aut
  · exact table1_row36_genus_full_aut
  · exact table1_row39_genus_full_aut
  · exact table1_row40_genus_full_aut
  · exact table1_row41_genus_full_aut

end Paper60.OpusFour

#print axioms Paper60.OpusFour.hurwitzRows_levels
#print axioms Paper60.OpusFour.hurwitzRows_generators
#print axioms Paper60.OpusFour.hurwitzRows_modularCount
#print axioms Paper60.OpusFour.hurwitz_remark
