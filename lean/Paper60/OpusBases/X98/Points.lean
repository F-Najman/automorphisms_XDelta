import Paper60.OpusBases.X98.Lie
import Paper60.OpusBases.X98.Z5

/-! # The four points of the curve on `F₃ = ⟨e₀, e₁, e₂⟩`

On `F₃` the ten quadrics restrict to the pencil spanned by `E₀ = xᵀ QC₀ x` and
`E₁ = 2(x₁² − 5x₁x₂ + 5x₂²)`; their common zeros are the multiples of the four points
`P_j = (−70 − 10ε√5 + 10δ√−2, 5 + ε√5, 2, 0, 0, 0, 0)`, `(ε, δ) = (±1, ±1)` (`C_F3`). The plane
`F₃` is preserved by every transport (`X98.Lie.flag3`), so a transport maps each `P_j` to a
nonzero multiple of some `P_k` (`image_P`). -/

namespace Paper60.OpusBases.X98

open Matrix Finset

def εP : Fin 4 → ℂ := ![1, 1, -1, -1]
def δP : Fin 4 → ℂ := ![1, -1, 1, -1]

/-- The four points. -/
noncomputable def P (j : Fin 4) : Fin 7 → ℂ :=
  ![-70 - 10 * εP j * s5 + 10 * δP j * s2, 5 + εP j * s5, 2, 0, 0, 0, 0]

/-- The vertex. -/
def e0 : Fin 7 → ℂ := Pi.single 0 1

/-- The two quadrics on `F₃`. -/
def E0f (x : Fin 7 → ℂ) : ℂ :=
  8192 * x 0 ^ 2 + 163840 * x 0 * x 1 - 1669120 * x 1 ^ 2 + 163840 * x 0 * x 2 +
    14080000 * x 1 * x 2 - 11212800 * x 2 ^ 2

def E1f (x : Fin 7 → ℂ) : ℂ := 2 * x 1 ^ 2 - 10 * x 1 * x 2 + 10 * x 2 ^ 2

set_option maxHeartbeats 1000000 in
theorem quadF3 (x : Fin 7 → ℂ) (h3 : x 3 = 0) (h4 : x 4 = 0) (h5 : x 5 = 0) (h6 : x 6 = 0)
    (k : Fin 10) :
    x ⬝ᵥ (QC k *ᵥ x) = if k = 0 then E0f x else if k = 1 then E1f x else 0 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_seven, h3, h4, h5, h6, QC_apply, mul_zero, zero_mul,
    add_zero]
  fin_cases k <;> simp [QZ, E0f, E1f] <;> ring

theorem P_quad (j : Fin 4) (k : Fin 10) : P j ⬝ᵥ (QC k *ᵥ P j) = 0 := by
  rw [quadF3 (P j) rfl rfl rfl rfl k]
  split_ifs
  · simp only [E0f, P]
    fin_cases j <;> simp [εP, δP] <;>
      linear_combination (-2488320 : ℂ) * s5_sq + 819200 * s2_sq
  · simp only [E1f, P]
    fin_cases j <;> simp [εP, δP] <;> linear_combination 2 * s5_sq
  · rfl

/-- **The common zeros of the quadrics on `F₃`.** -/
theorem C_F3 (x : Fin 7 → ℂ) (h3 : x 3 = 0) (h4 : x 4 = 0) (h5 : x 5 = 0) (h6 : x 6 = 0)
    (hq : ∀ k, x ⬝ᵥ (QC k *ᵥ x) = 0) : ∃ (j : Fin 4) (c : ℂ), x = c • P j := by
  have h0 : E0f x = 0 := by have := hq 0; rwa [quadF3 x h3 h4 h5 h6] at this
  have h1 : E1f x = 0 := by have := hq 1; rwa [quadF3 x h3 h4 h5 h6] at this
  simp only [E0f, E1f] at h0 h1
  have hf : (2 * x 1 - (5 + s5) * x 2) * (2 * x 1 - (5 - s5) * x 2) = 0 := by
    linear_combination 2 * h1 - x 2 ^ 2 * s5_sq
  have hx (j : Fin 4) (hj1 : 2 * x 1 = (5 + εP j * s5) * x 2)
      (hj0 : x 0 = (-70 - 10 * εP j * s5 + 10 * δP j * s2) * x 2 / 2) : x = (x 2 / 2) • P j := by
    funext i
    fin_cases i <;> simp [P, h3, h4, h5, h6]
    · rw [hj0]; ring
    · linear_combination hj1 / 2
  rcases mul_eq_zero.mp hf with ha | hb
  · have hx1 : 2 * x 1 = (5 + s5) * x 2 := by linear_combination ha
    have hg : (x 0 - (-70 - 10 * s5 + 10 * s2) * x 2 / 2) *
        (x 0 - (-70 - 10 * s5 - 10 * s2) * x 2 / 2) = 0 := by
      linear_combination (1 / 8192 : ℂ) * h0 +
        (815 / 16 * x 2 * s5 - 10 * x 0 + 815 / 8 * x 1 - 9675 / 16 * x 2) * hx1 +
        (1215 / 16 * x 2 ^ 2) * s5_sq + (-25 * x 2 ^ 2) * s2_sq
    rcases mul_eq_zero.mp hg with h | h
    · exact ⟨0, _, hx 0 (by simp [εP]; linear_combination hx1)
        (by simp [εP, δP]; linear_combination h)⟩
    · exact ⟨1, _, hx 1 (by simp [εP]; linear_combination hx1)
        (by simp [εP, δP]; linear_combination h)⟩
  · have hx1 : 2 * x 1 = (5 - s5) * x 2 := by linear_combination hb
    have hg : (x 0 - (-70 + 10 * s5 + 10 * s2) * x 2 / 2) *
        (x 0 - (-70 + 10 * s5 - 10 * s2) * x 2 / 2) = 0 := by
      linear_combination (1 / 8192 : ℂ) * h0 +
        (-815 / 16 * x 2 * s5 - 10 * x 0 + 815 / 8 * x 1 - 9675 / 16 * x 2) * hx1 +
        (1215 / 16 * x 2 ^ 2) * s5_sq + (-25 * x 2 ^ 2) * s2_sq
    rcases mul_eq_zero.mp hg with h | h
    · exact ⟨2, _, hx 2 (by simp [εP]; linear_combination hx1)
        (by simp [εP, δP]; linear_combination h)⟩
    · exact ⟨3, _, hx 3 (by simp [εP]; linear_combination hx1)
        (by simp [εP, δP]; linear_combination h)⟩

theorem P_two (j : Fin 4) : P j 2 = 2 := rfl

theorem P_ne (j : Fin 4) : P j ≠ 0 := fun h => by
  have := congrFun h 2
  simp [P] at this

/-- **A transport maps every `P_j` to a nonzero multiple of some `P_k`.** -/
theorem image_P {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) (j : Fin 4) :
    ∃ (k : Fin 4) (c : ℂ), c ≠ 0 ∧ A *ᵥ P j = c • P k := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hF (i : Fin 7) (hi : 3 ≤ i.val) : (A *ᵥ P j) i = 0 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_seven]
    have z (b : Fin 7) (hb : b.val ≤ 2) : A i b = 0 := flag3 hA hT i b hi hb
    rw [z 0 (by decide), z 1 (by decide), z 2 (by decide)]
    simp [P]
  have hq (l : Fin 10) : (A *ᵥ P j) ⬝ᵥ (QC l *ᵥ (A *ᵥ P j)) = 0 := by
    rw [bilin_transport hT l]
    simp [P_quad]
  obtain ⟨k, c, hc⟩ := C_F3 _ (hF 3 (by decide)) (hF 4 (by decide)) (hF 5 (by decide))
    (hF 6 (by decide)) hq
  refine ⟨k, c, fun h0 => P_ne j ?_, hc⟩
  rw [h0, zero_smul] at hc
  have := congrArg (fun v => A⁻¹ *ᵥ v) hc
  simpa [mulVec_mulVec, nonsing_inv_mul _ hAu] using this

end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.C_F3
#print axioms Paper60.OpusBases.X98.image_P
