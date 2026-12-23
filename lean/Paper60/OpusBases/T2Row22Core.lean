import Paper60.OpusBases.T2Row22Cusp

/-! # Table 2, row 22: normalizer elements fixing the cusp `1/14`

The algebraic core of the hypothesis `hstab` of `T2Row22Stab`. Let `h ∈ SL(2, ℝ)` normalize
`Γ_Δ(196)` and fix `1/14`, i.e. `c = 14a − 14d + 196b` for `h = [[a, b], [c, d]]` (equivalently
`(A⁻¹hA)₁₀ = 0` with `A = [[1, 0], [14, 1]]`). Then `h = ±M(j)` for an integer `j`, where
`M(j) = A·T_{j/14}·A⁻¹ = [[1 − j, j/14], [−14j, 1 + j]]` (`fix_eq`).

Proof: with `α = a + 14b` one has `α(d − 14b) = 1`. Conjugating `P = G^28 = M(28) ∈ Γ_Δ(196)` by
`h^{±1}` gives integral `(0,1)` entries `m = 2α²` and `m' = 2α⁻²`, so `mm' = 4`, and lower-right
entries `1 + 14m`, `1 + 14m'` in `Δ`; since `15 ∉ Δ`, `m = 2` and `α = ±1`. Conjugating
`T₁ = [[1, 1], [0, 1]]` gives `a² ∈ ℤ` and `196 (14b)² ∈ 196ℤ`, hence `2·14b ∈ ℤ` and `(14b)² ∈ ℤ`,
so `14b ∈ ℤ`. -/

namespace Paper60.OpusBases.T2Row22Core

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
open Paper60.OpusFour.Table2Mask.T2Row22 (H)
open Paper60.OpusBases.T2Row22Cusp (K0 RS mem_H_iff' mem_K0_of G G_pow G_pow_mem coe_map)

noncomputable section

/-- `M(j) = A·T_{j/14}·A⁻¹`. -/
def Mm (j : ℤ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - j, j / 14; -14 * j, 1 + j]

theorem entry_of_mem {x : SL(2, ℝ)} (hx : x ∈ K0) :
    ∃ γ : SL(2, ℤ), γ ∈ H ∧ ∀ i j, (x : Matrix (Fin 2) (Fin 2) ℝ) i j = ((γ i j : ℤ) : ℝ) := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hx
  exact ⟨γ, hγ, fun i j ↦ by simp⟩

def T1 : SL(2, ℝ) := ⟨!![1, 1; 0, 1], by rw [det_fin_two_of]; norm_num⟩

theorem T1_mem : T1 ∈ K0 :=
  mem_K0_of _ 1 1 0 1 (by norm_num) (by ext i j; fin_cases i <;> fin_cases j <;> simp [T1]) (by simp)
    (by decide +kernel)

theorem coe_P : ((G ^ 28 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![-27, 2; -392, 29] := by
  rw [G_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem fix_eq (h : SL(2, ℝ)) (hN : h ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)))
    (hfix : (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      14 * (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - 14 * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 +
        196 * (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1) :
    ∃ j : ℤ, (h : Matrix (Fin 2) (Fin 2) ℝ) = Mm j ∨ (h : Matrix (Fin 2) (Fin 2) ℝ) = -Mm j := by
  have hNi : h⁻¹ ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := Subgroup.inv_mem _ hN
  have h1 : h * G ^ 28 * h⁻¹ ∈ K0 := (Subgroup.mem_normalizer_iff.mp hN _).mp G_pow_mem
  have h2 : h⁻¹ * G ^ 28 * h ∈ K0 := by
    have := (Subgroup.mem_normalizer_iff.mp hNi _).mp G_pow_mem
    rwa [inv_inv] at this
  have h3 : h * T1 * h⁻¹ ∈ K0 := (Subgroup.mem_normalizer_iff.mp hN _).mp T1_mem
  have hdet : (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  obtain ⟨γ₁, hγ₁, e₁⟩ := entry_of_mem h1
  obtain ⟨γ₂, hγ₂, e₂⟩ := entry_of_mem h2
  obtain ⟨γ₃, hγ₃, e₃⟩ := entry_of_mem h3
  have E : ∀ (x y : SL(2, ℝ)) (i j : Fin 2), ((x * y * x⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((x : Matrix (Fin 2) (Fin 2) ℝ) * (y : Matrix (Fin 2) (Fin 2) ℝ) *
        adjugate (x : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
    intro x y i j
    rw [coe_mul, coe_mul, coe_inv]
  have E' : ∀ (x y : SL(2, ℝ)) (i j : Fin 2), ((x⁻¹ * y * x : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (adjugate (x : Matrix (Fin 2) (Fin 2) ℝ) * (y : Matrix (Fin 2) (Fin 2) ℝ) *
        (x : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
    intro x y i j
    rw [coe_mul, coe_mul, coe_inv]
  set a := (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with ha
  set b := (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hb
  set c := (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 with hc
  set d := (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 with hd
  have hH : (h : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; c, d] := Matrix.eta_fin_two _
  have m01 : ((γ₁ 0 1 : ℤ) : ℝ) = 2 * (a + 14 * b) ^ 2 := by
    rw [← e₁, E, hH, coe_P, adjugate_fin_two_of]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    (try rw [hfix]); ring
  have m11 : ((γ₁ 1 1 : ℤ) : ℝ) = 1 + 14 * (2 * (a + 14 * b) ^ 2) := by
    rw [← e₁, E, hH, coe_P, adjugate_fin_two_of]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hfix] at hdet ⊢
    linear_combination hdet
  have n01 : ((γ₂ 0 1 : ℤ) : ℝ) = 2 * (d - 14 * b) ^ 2 := by
    rw [← e₂, E', hH, coe_P, adjugate_fin_two_of]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    (try rw [hfix]); ring
  have n11 : ((γ₂ 1 1 : ℤ) : ℝ) = 1 + 14 * (2 * (d - 14 * b) ^ 2) := by
    rw [← e₂, E', hH, coe_P, adjugate_fin_two_of]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hfix] at hdet ⊢
    linear_combination hdet
  have t01 : ((γ₃ 0 1 : ℤ) : ℝ) = a ^ 2 := by
    rw [← e₃, E, hH, adjugate_fin_two_of]
    simp [T1, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have t10 : ((γ₃ 1 0 : ℤ) : ℝ) = -196 * (a + 14 * b - d) ^ 2 := by
    rw [← e₃, E, hH, adjugate_fin_two_of]
    simp [T1, Matrix.mul_apply, Fin.sum_univ_two]
    (try rw [hfix]); ring
  have hαβ : (a + 14 * b) * (d - 14 * b) = 1 := by
    rw [hfix] at hdet
    linear_combination hdet
  -- `m m' = 4`
  have hmm : γ₁ 0 1 * γ₂ 0 1 = 4 := by
    have : ((γ₁ 0 1 * γ₂ 0 1 : ℤ) : ℝ) = 4 := by
      push_cast
      rw [m01, n01]
      linear_combination (4 * (a + 14 * b) * (d - 14 * b) + 4) * hαβ
    exact_mod_cast this
  have hm0 : 0 ≤ γ₁ 0 1 := by
    have : (0 : ℝ) ≤ ((γ₁ 0 1 : ℤ) : ℝ) := by rw [m01]; positivity
    exact_mod_cast this
  have hn0 : 0 ≤ γ₂ 0 1 := by
    have : (0 : ℝ) ≤ ((γ₂ 0 1 : ℤ) : ℝ) := by rw [n01]; positivity
    exact_mod_cast this
  have hR1 := ((mem_H_iff' γ₁).mp hγ₁).2
  have hR2 := ((mem_H_iff' γ₂).mp hγ₂).2
  have g11 : γ₁ 1 1 = 1 + 14 * γ₁ 0 1 := by
    have : ((γ₁ 1 1 : ℤ) : ℝ) = ((1 + 14 * γ₁ 0 1 : ℤ) : ℝ) := by push_cast; rw [m11, m01]
    exact_mod_cast this
  have g21 : γ₂ 1 1 = 1 + 14 * γ₂ 0 1 := by
    have : ((γ₂ 1 1 : ℤ) : ℝ) = ((1 + 14 * γ₂ 0 1 : ℤ) : ℝ) := by push_cast; rw [n11, n01]
    exact_mod_cast this
  rw [g11] at hR1
  rw [g21] at hR2
  have hm2 : γ₁ 0 1 = 2 := by
    generalize hmv : γ₁ 0 1 = mv at hmm hm0 hR1
    generalize hnv : γ₂ 0 1 = nv at hmm hn0 hR2
    have hnv1 : 0 < nv := by
      rcases hn0.lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hmm; omega
    have hle : mv ≤ 4 := by nlinarith
    interval_cases mv
    · omega
    · exact absurd hR1 (by decide +kernel)
    · rfl
    · omega
    · obtain rfl : nv = 1 := by omega
      exact absurd hR2 (by decide +kernel)
  have hα2 : (a + 14 * b) ^ 2 = 1 := by
    have h := m01
    rw [hm2] at h
    push_cast at h
    linarith
  -- integrality of `x = 14 b`
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 196).mp ((mem_H_iff' γ₃).mp hγ₃).1
  have hα : a + 14 * b = 1 ∨ a + 14 * b = -1 := by
    have : (a + 14 * b - 1) * (a + 14 * b + 1) = 0 := by linear_combination hα2
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → a + 14 * b = s → d - 14 * b = s →
      ∃ j : ℤ, 14 * b = j := by
    intro s hs has hds
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    -- `x² = -t`, `(s - x)² = γ₃ 0 1`
    have hx2 : (14 * b) ^ 2 = ((-t : ℤ) : ℝ) := by
      have h := t10
      rw [ht] at h
      push_cast at h ⊢
      have hd' : d = s + 14 * b := by linarith
      have ha' : a = s - 14 * b := by linarith
      rw [ha', hd'] at h
      linarith
    have hsx : (s - 14 * b) ^ 2 = ((γ₃ 0 1 : ℤ) : ℝ) := by
      rw [t01]
      congr 1
      linarith
    -- `2 s x = s² + x² - γ₃ 0 1 = 1 - t - γ₃ 0 1`
    have h2x : 2 * (s * (14 * b)) = ((1 - t - γ₃ 0 1 : ℤ) : ℝ) := by
      push_cast
      push_cast at hx2
      linear_combination hs2 + hx2 - hsx
    set k : ℤ := 1 - t - γ₃ 0 1 with hk
    -- `k² = 4 x² = -4 t`
    have hk2 : k ^ 2 = -4 * t := by
      have : ((k ^ 2 : ℤ) : ℝ) = ((-4 * t : ℤ) : ℝ) := by
        push_cast
        rw [← h2x]
        have : (2 * (s * (14 * b))) ^ 2 = 4 * s ^ 2 * (14 * b) ^ 2 := by ring
        rw [this, hs2, hx2]
        push_cast
        ring
      exact_mod_cast this
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := Int.even_or_odd k
    · have hsx' : s * (14 * b) = i := by
        have : ((k : ℤ) : ℝ) = 2 * i := by rw [hi]; push_cast; ring
        linarith
      rcases hs with rfl | rfl
      · exact ⟨i, by linarith⟩
      · exact ⟨-i, by push_cast; linarith⟩
    · exfalso
      rw [hi] at hk2
      have : 4 * (i ^ 2 + i) + 1 = -4 * t := by linear_combination hk2
      generalize i ^ 2 + i = w at this
      omega
  rcases hα with hs | hs
  · have hds : d - 14 * b = 1 := by rw [hs] at hαβ; linarith
    obtain ⟨j, hj⟩ := key 1 (Or.inl rfl) hs hds
    refine ⟨j, Or.inl ?_⟩
    rw [hH]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Mm] <;> linarith
  · have hds : d - 14 * b = -1 := by rw [hs] at hαβ; linarith
    obtain ⟨j, hj⟩ := key (-1) (Or.inr rfl) hs hds
    refine ⟨-j, Or.inr ?_⟩
    rw [hH]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Mm] <;> linarith

end

end Paper60.OpusBases.T2Row22Core

#print axioms Paper60.OpusBases.T2Row22Core.fix_eq
