import Paper60.IndependentWork.X13BranchStabilizer.Result

/-! Projective stabilizers of diagonal sextics and their changes of coordinate. -/

namespace Paper60.IndependentWork.DiagonalSextic

open X13BranchStabilizer OnePoint
open scoped MatrixGroups Pointwise

variable {K : Type*} [Field K] [DecidableEq K]

/-- The projective transformations preserving a set of points of the projective line. -/
def stabilizerMaps (S : Set (OnePoint K)) : Set (OnePoint K → OnePoint K) :=
  {φ | ∃ g : GL (Fin 2) K, g • S = S ∧ φ = fun p ↦ g • p}

theorem ncard_stabilizerMaps_smul (g : GL (Fin 2) K) (S : Set (OnePoint K)) :
    (stabilizerMaps (g • S)).ncard = (stabilizerMaps S).ncard := by
  let c (φ : OnePoint K → OnePoint K) (p : OnePoint K) := g • φ (g⁻¹ • p)
  have hc : Function.Injective c := by
    intro φ ψ h
    ext p
    have hp := congrFun h (g • p)
    simpa [c] using hp
  have hset : stabilizerMaps (g • S) = c '' stabilizerMaps S := by
    ext φ
    constructor
    · rintro ⟨A, hA, rfl⟩
      let B := g⁻¹ * A * g
      have hB : B • S = S := by
        simp only [B, mul_smul, hA, inv_smul_smul]
      refine ⟨fun p ↦ B • p, ⟨B, hB, rfl⟩, ?_⟩
      funext p
      simp [c, B, mul_smul]
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      refine ⟨g * B * g⁻¹, ?_, ?_⟩
      · simp [mul_smul, hB]
      · simp [c, mul_smul]
  rw [hset, Set.ncard_image_of_injective _ hc]

variable [CharZero K] {α β γ s κ : K}

private theorem cube_pow (hs : s ^ 2 = -3) (j : ℕ) : (ζs s ^ j) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, ζs_cube hs, one_pow]

private theorem uMob_mem (hs : s ^ 2 = -3) (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hκ : κ ≠ 0) (hκ3 : α * κ ^ 3 = γ) (i : Bool × Fin 3) :
    uMob (ζs s) κ (ζs_ne_zero hs) hκ i • branchPointsDiag α β γ = branchPointsDiag α β γ := by
  apply smul_eq_of_mem_iff
  obtain ⟨b, j⟩ := i
  cases b
  · exact diag_mem_iff (cube_pow hs j)
  · apply anti_mem_iff hα hγ
    rw [mul_pow, cube_pow hs, mul_one, hκ3]

private theorem uMob_cover [IsAlgClosed K] (hs : s ^ 2 = -3)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hD : β ^ 2 - 4 * α * γ ≠ 0)
    (hI : 50 * α * γ + β ^ 2 ≠ 0) (hκ : κ ≠ 0) (hκ3 : α * κ ^ 3 = γ)
    (g : GL (Fin 2) K) (hg : g • branchPointsDiag α β γ = branchPointsDiag α β γ) :
    ∃ i : Bool × Fin 3, ∀ p : OnePoint K, g • p = uMob (ζs s) κ (ζs_ne_zero hs) hκ i • p := by
  have hdet := det_ne_zero' g
  rcases diag_or_antidiag hα hβ hγ hD hI hdet (root_condition g hg.subset) with
    ⟨hb, hc, h3⟩ | ⟨ha, hd, h3⟩
  · have hd : g 1 1 ≠ 0 := by
      intro h0
      simp [h0, hb] at hdet
    have hr : (g 0 0 / g 1 1) ^ 3 = 1 ^ 3 := by
      rw [div_pow, h3, div_self (pow_ne_zero _ hd), one_pow]
    obtain ⟨j, hj⟩ := cube_eq hs hr
    refine ⟨(false, j), fun p ↦ ?_⟩
    rw [act_diag g hb hc hd]
    congr 1
    dsimp only [uMob]
    exact mk2_eq (by simpa using hj) rfl rfl rfl
  · have hc : g 1 0 ≠ 0 := by
      intro h0
      simp [h0, ha] at hdet
    have hr : (g 0 1 / g 1 0) ^ 3 = κ ^ 3 := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ hc)]
      apply mul_left_cancel₀ hα
      rw [← mul_assoc, hκ3]
      exact h3
    obtain ⟨j, hj⟩ := cube_eq hs hr
    refine ⟨(true, j), fun p ↦ ?_⟩
    rw [act_anti g ha hd hc]
    congr 1
    dsimp only [uMob]
    exact mk2_eq rfl hj rfl rfl

private theorem uMob_injective (hs : s ^ 2 = -3) (hκ : κ ≠ 0) :
    Function.Injective (fun i (p : OnePoint K) ↦ uMob (ζs s) κ (ζs_ne_zero hs) hκ i • p) := by
  rintro ⟨b, i⟩ ⟨b', j⟩ h
  have hinfty := congrFun h (∞ : OnePoint K)
  have hone := congrFun h ((1 : K) : OnePoint K)
  cases b <;> cases b'
  · simp [uMob, smul_some_eq_ite] at hone
    rw [ζs_pow_inj hs hone]
  · simp [uMob, smul_infty_eq_ite] at hinfty
  · simp [uMob, smul_infty_eq_ite] at hinfty
  · simp [uMob, smul_some_eq_ite, hκ] at hone
    rw [ζs_pow_inj hs hone]

/-- A separable sextic of shape `α X⁶ + β X³ + γ` with the stated nondegeneracy conditions
has six projective transformations preserving its roots. -/
theorem ncard_stabilizerMaps_diagonal [IsAlgClosed K] (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) (hD : β ^ 2 - 4 * α * γ ≠ 0) (hI : 50 * α * γ + β ^ 2 ≠ 0) :
    (stabilizerMaps (branchPointsDiag α β γ)).ncard = 6 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : K) (by decide : 0 < 2)
  obtain ⟨κ, hκ3⟩ := IsAlgClosed.exists_pow_nat_eq (γ / α) (by decide : 0 < 3)
  have hκ : κ ≠ 0 := by
    intro he
    exact div_ne_zero hγ hα (by simpa [he] using hκ3.symm)
  have hκ3' : α * κ ^ 3 = γ := by rw [hκ3]; field_simp
  let φ (i : Bool × Fin 3) (p : OnePoint K) := uMob (ζs s) κ (ζs_ne_zero hs) hκ i • p
  have hr : stabilizerMaps (branchPointsDiag α β γ) = Set.range φ := by
    ext t
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨i, hi⟩ := uMob_cover hs hα hβ hγ hD hI hκ hκ3' g hg
      exact ⟨i, (funext hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, uMob_mem hs hα hγ hκ hκ3' i, rfl⟩
  rw [hr, Set.ncard_range_of_injective (uMob_injective hs hκ)]
  simp

end Paper60.IndependentWork.DiagonalSextic
