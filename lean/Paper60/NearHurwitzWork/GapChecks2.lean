import Paper60.NearHurwitzWork.GapChecks

/-! # Finite checks for Table 1, rows 10, 16, 17, 37

For a curve of genus `g` with `M = 32 (g - 1) / 4` modular automorphisms (rows 10 and 17:
`g = 5`, `M = 32`; row 16: `g = 9`, `M = 64`; row 37: `g = 17`, `M = 128`), the order
`n = 4 M = 32 (g - 1)` admits no branch data with `K = 2g - 2`: there is no solution of
`n/a + n/b + n/c + K = n` in divisors `≥ 2` of `n`.  The case `n = 512`, `K = 32` is
`GapChecks.triple_512_32`. -/

namespace Paper60.NearHurwitzWork

def Dv128 : List ℕ := [2, 4, 8, 16, 32, 64, 128]

theorem mem_Dv128 : ∀ x, 2 ≤ x → x ∣ 128 → x ∈ Dv128 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_128_8 : ∀ a ∈ Dv128, ∀ b ∈ Dv128, ∀ c ∈ Dv128,
    128 / a + 128 / b + 128 / c + 8 = 128 →
      False := by
  decide +kernel

def Dv256 : List ℕ := [2, 4, 8, 16, 32, 64, 128, 256]

theorem mem_Dv256 : ∀ x, 2 ≤ x → x ∣ 256 → x ∈ Dv256 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_256_16 : ∀ a ∈ Dv256, ∀ b ∈ Dv256, ∀ c ∈ Dv256,
    256 / a + 256 / b + 256 / c + 16 = 256 →
      False := by
  decide +kernel

end Paper60.NearHurwitzWork
