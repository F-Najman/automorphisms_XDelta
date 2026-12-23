import CheckDeltaOddTwists
import CheckDeltaOdd75T11
import CheckScanAllInert

/-! # The common inert prime 11 at levels 225, 300 and 675

At 225 we obtain six independent copies of eigenvalue −4 and three of 4.
At 300 there are nine independent copies of −4. In both cases the level-75
eigenform of eigenvalue 2 supplies the strict inequality.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8000

namespace Paper60.OggPort.Scan
open Paper60.SectionSeven Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open Paper60.CharacterHeckeWork.Hecke720
open Paper60.CharacterHeckeWork.Hecke1440
open scoped Matrix

private theorem strictTrace_of_nine {N : ℕ} [NeZero N]
    (hd : 75 ∣ N) (hg : Nat.Coprime 11 N)
    (h : 9 ≤ Module.finrank ℂ (eigenW N 11 (-4)) + Module.finrank ℂ (eigenW N 11 4)) :
    StrictTraceDelta N 11 := by
  obtain ⟨f, hf, he⟩ := DeltaOdd75T11.eigen
  have hc := card_le_finrank_eigen hd (by decide : Nat.Prime 11) hg hf he
  have hn : 0 < N / 75 := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hd) (by decide)
  have hc' : 1 ≤ Module.finrank ℂ (eigenW N 11 2) :=
    le_trans (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩) hc
  have h₁ : (9 : ℝ) ≤ (Module.finrank ℂ (eigenW N 11 (-4)) : ℝ) +
      (Module.finrank ℂ (eigenW N 11 4) : ℝ) := by exact_mod_cast h
  have h₂ : (1 : ℝ) ≤ Module.finrank ℂ (eigenW N 11 2) := by exact_mod_cast hc'
  have hb := (trace_sq_ge_sum_eigen hg {2, -4, 4}).1
  rw [Finset.sum_insert (by norm_num : (2 : ℝ) ∉ ({-4, 4} : Finset ℝ)),
      Finset.sum_pair (by norm_num : (-4 : ℝ) ≠ 4)] at hb
  apply strictTraceDelta_of_X0 (by decide)
  intro _ _
  norm_num at hb ⊢
  rw [Complex.ofReal_neg] at hb
  push_cast at hb
  linarith

theorem strictTrace225T11 : StrictTraceDelta 225 11 := by
  have hm := DeltaOdd.rank (N := 225) (s := 6) (-4) (by decide)
    ![(1, 1), (1, 3), (1, 5), (1, 15), (5, 1), (5, 3)] (by decide +kernel)
    ![1, 2, 3, 5, 6, 15] (by decide)
    ![![1, -1, 0, 0, 0, 0], ![1, -1, 1, 0, -1, 0], ![-1, 1, 0, 2, 0, 0],
      ![-1, 1, -1, 2, 1, 2], ![1, 1, 0, 0, 0, 0], ![-1, -1, 1, 0, 1, 0]]
    (by decide +kernel)
  have hp := DeltaOdd.rank (N := 225) (s := 3) 4 (by decide)
    ![(-3, 1), (-3, 5), (-15, 1)] (by decide +kernel) ![1, 2, 5] (by decide)
    ![![1, 1, 0], ![1, 1, 2], ![1, -1, 0]] (by decide +kernel)
  intro _ _
  exact strictTrace_of_nine (by decide) (by decide) (Nat.add_le_add hm hp)

theorem strictTrace675T11 : StrictTraceDelta 675 11 :=
  strictTraceDelta_of_dvd (by decide : 225 ∣ 675) (by decide) strictTrace225T11

theorem strictTrace300T11 : StrictTraceDelta 300 11 := by
  have hm := DeltaOdd.rank (N := 300) (s := 9) (-4) (by decide)
    ![(1, 1), (1, 2), (1, 4), (1, 5), (1, 10), (1, 20), (5, 1), (5, 2), (5, 4)]
    (by decide +kernel) ![1, 2, 3, 4, 5, 6, 8, 10, 20] (by decide)
    ![![1, 0, -1, 0, 0, 0, 0, 0, 0], ![1, 1, -1, 0, 0, -1, 0, 0, 0],
      ![2, -1, -2, 1, 0, -1, -1, 0, 0], ![-1, 0, 1, 0, 2, 0, 0, 0, 0],
      ![-1, -1, 1, 0, 2, 1, 0, 2, 0], ![-2, 1, 2, -1, 4, 1, 1, 2, 2],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0], ![-1, 1, -1, 0, 0, 1, 0, 0, 0],
      ![2, 1, 2, 1, 0, -1, 1, 0, 0]] (by decide +kernel)
  intro _ _
  exact strictTrace_of_nine (by decide) (by decide) (hm.trans (Nat.le_add_right _ _))

theorem allInert225T11 : allInert 225 11 [(3,2),(5,2)] := by decide +kernel
theorem allInert675T11 : allInert 675 11 [(3,3),(5,2)] := by decide +kernel
theorem allInert300T11 : allInert 300 11 [(2,2),(3,1),(5,2)] := by decide +kernel

#print axioms strictTrace225T11
#print axioms strictTrace675T11
#print axioms strictTrace300T11
#print axioms allInert225T11
#print axioms allInert675T11
#print axioms allInert300T11

end Paper60.OggPort.Scan
