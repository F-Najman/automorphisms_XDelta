import Paper60.NearHurwitzWork.Gap

/-! # Finite checks for the near-Hurwitz signatures

For each pair `(n, K)` used below, `Dn` lists the divisors `≥ 2` of `n` (`mem_Dn`, by a bounded
search), and `triple_n_K` lists the solutions of `n/a + n/b + n/c + K = n` (all checked by the
kernel). -/

namespace Paper60.NearHurwitzWork

/-- Divisor lists are complete, from a bounded check. -/
theorem mem_of_bounded {n : ℕ} {D : List ℕ} (hn : 0 < n)
    (h : ∀ x < n + 1, x ∣ n → x ≤ 1 ∨ x ∈ D) : ∀ x, 2 ≤ x → x ∣ n → x ∈ D :=
  fun x h2 hd ↦ (h x (Nat.lt_succ_of_le (Nat.le_of_dvd hn hd)) hd).resolve_left (by omega)

def D1920 : List ℕ := [2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 32, 40, 48, 60, 64, 80, 96,
  120, 128, 160, 192, 240, 320, 384, 480, 640, 960, 1920]

theorem mem_D1920 : ∀ x, 2 ≤ x → x ∣ 1920 → x ∈ D1920 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_1920_80 : ∀ a ∈ D1920, ∀ b ∈ D1920, ∀ c ∈ D1920,
    1920 / a + 1920 / b + 1920 / c + 80 = 1920 →
      a ∈ ([2, 3, 8] : List ℕ) ∧ b ∈ ([2, 3, 8] : List ℕ) ∧ c ∈ ([2, 3, 8] : List ℕ) := by
  decide +kernel

def D768 : List ℕ := [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 768]

theorem mem_D768 : ∀ x, 2 ≤ x → x ∣ 768 → x ∈ D768 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_768_80 : ∀ a ∈ D768, ∀ b ∈ D768, ∀ c ∈ D768,
    768 / a + 768 / b + 768 / c + 80 = 768 →
      a ∈ ([2, 3, 16] : List ℕ) ∧ b ∈ ([2, 3, 16] : List ℕ) ∧ c ∈ ([2, 3, 16] : List ℕ) := by
  decide +kernel

def D1152 : List ℕ := [2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 128, 144, 192, 288,
  384, 576, 1152]

theorem mem_D1152 : ∀ x, 2 ≤ x → x ∣ 1152 → x ∈ D1152 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_1152_80 : ∀ a ∈ D1152, ∀ b ∈ D1152, ∀ c ∈ D1152,
    1152 / a + 1152 / b + 1152 / c + 80 = 1152 →
      False := by
  decide +kernel

def D1536 : List ℕ := [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768,
  1536]

theorem mem_D1536 : ∀ x, 2 ≤ x → x ∣ 1536 → x ∈ D1536 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_1536_80 : ∀ a ∈ D1536, ∀ b ∈ D1536, ∀ c ∈ D1536,
    1536 / a + 1536 / b + 1536 / c + 80 = 1536 →
      False := by
  decide +kernel

theorem triple_1152_48 : ∀ a ∈ D1152, ∀ b ∈ D1152, ∀ c ∈ D1152,
    1152 / a + 1152 / b + 1152 / c + 48 = 1152 →
      a ∈ ([2, 3, 8] : List ℕ) ∧ b ∈ ([2, 3, 8] : List ℕ) ∧ c ∈ ([2, 3, 8] : List ℕ) := by
  decide +kernel

def D480 : List ℕ := [2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 32, 40, 48, 60, 80, 96, 120,
  160, 240, 480]

theorem mem_D480 : ∀ x, 2 ≤ x → x ∣ 480 → x ∈ D480 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_480_32 : ∀ a ∈ D480, ∀ b ∈ D480, ∀ c ∈ D480,
    480 / a + 480 / b + 480 / c + 32 = 480 →
      a ∈ ([2, 3, 10] : List ℕ) ∧ b ∈ ([2, 3, 10] : List ℕ) ∧ c ∈ ([2, 3, 10] : List ℕ) := by
  decide +kernel

def D720 : List ℕ := [2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72,
  80, 90, 120, 144, 180, 240, 360, 720]

theorem mem_D720 : ∀ x, 2 ≤ x → x ∣ 720 → x ∈ D720 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_720_32 : ∀ a ∈ D720, ∀ b ∈ D720, ∀ c ∈ D720,
    720 / a + 720 / b + 720 / c + 32 = 720 →
      False := by
  decide +kernel

theorem triple_768_32 : ∀ a ∈ D768, ∀ b ∈ D768, ∀ c ∈ D768,
    768 / a + 768 / b + 768 / c + 32 = 768 →
      a ∈ ([2, 3, 8] : List ℕ) ∧ b ∈ ([2, 3, 8] : List ℕ) ∧ c ∈ ([2, 3, 8] : List ℕ) := by
  decide +kernel

def D512 : List ℕ := [2, 4, 8, 16, 32, 64, 128, 256, 512]

theorem mem_D512 : ∀ x, 2 ≤ x → x ∣ 512 → x ∈ D512 :=
  mem_of_bounded (by norm_num) (by decide +kernel)

theorem triple_512_32 : ∀ a ∈ D512, ∀ b ∈ D512, ∀ c ∈ D512,
    512 / a + 512 / b + 512 / c + 32 = 512 →
      False := by
  decide +kernel

end Paper60.NearHurwitzWork
