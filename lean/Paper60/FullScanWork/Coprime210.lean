import Paper60.FullScanWork.DFSSound
import Paper60.FullScanWork.Data.TableOK

/-! # A complete concrete subtree of the Proposition 6.8 scan

The real candidates `n ≥ 2` coprime to `210` (all prime factors `≥ 11`) are exactly
`3752` numbers, the largest being `470327`.  This is the subtree of the DFS below the
root `x = 1` that uses only primes `≥ 11`.  The proof is the kernel run of the verified
checker `chkL` on the verified prime table, plus `chkL_sound`. -/

namespace Paper60.FullScanWork.Coprime210

open Paper60.FullScanSpec Paper60.FullScanWork.Checker Paper60.FullScanWork.DFSSound

theorem run : chkL 100000 rootSt Data.table = some (3752, 470327) := by decide +kernel

theorem head : Data.table.head?.map PEnt.q = some 11 := by decide +kernel

theorem summary : Summ (MS 1 11) (3752, 470327) := by
  have hh := head
  cases hT : Data.table.head? with
  | none => rw [hT] at hh; simp at hh
  | some d =>
    rw [hT] at hh
    simp only [Option.map_some, Option.some.injEq] at hh
    rw [← hh]
    exact chkL_sound_head run Data.table_ok NodeSound.root_ok hT
      (fun p hp hpd => absurd (Nat.le_of_dvd one_pos hpd) (by have := hp.two_le; omega))

/-- The candidates all of whose prime factors are at least `11`. -/
def large : Set ℕ := {n | n ∈ candidates ∧ ∀ p, p.Prime → p ∣ n → 11 ≤ p}

theorem large_eq : large = MS 1 11 := by
  ext n
  simp only [large, MS, candidates, Set.mem_setOf_eq, one_mul]
  constructor
  · rintro ⟨⟨h2, hG⟩, hp⟩; exact ⟨by omega, hp, hG⟩
  · rintro ⟨h1, hp, hG⟩; exact ⟨⟨by omega, hG⟩, hp⟩

theorem large_encard : large.encard = 3752 := by
  rw [large_eq]; exact summary.1

theorem large_greatest : IsGreatest large 470327 := by
  rw [large_eq]
  obtain ⟨_, hle, hmem⟩ := summary
  refine ⟨?_, fun m hm => hle m hm⟩
  rcases hmem with h | ⟨_, h⟩
  · exact h
  · simp at h

end Paper60.FullScanWork.Coprime210
