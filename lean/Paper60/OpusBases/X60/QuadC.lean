import Mathlib

/-! # The ten quadrics of X₀(60): vertex, hyperplane and kernel

`QZ k` is twice the symmetric matrix of the `k`-th canonical quadric (integer entries), `QC k` its
complex version. An invertible `A` *transports* the quadrics if `Aᵀ QC_l A = Σₖ T l k • QC_k`.

* `vertex`: then `A` fixes the vertex `v = (2, 0, 1, 0, −1, 0, 1)` up to a scalar. The nine quadrics
  `QC_k` with `QC_k v = 0`, transported, are singular at `A⁻¹ v`; so the vectors `QC_a A⁻¹ v` are
  pairwise proportional, and a minor certificate shows `A⁻¹ v ∝ v`.
* `hyper_inv`: `A` preserves the hyperplane `h = x₀ + x₂ − x₄ + 2x₆ = 0` (`QC_0 v = h`).
* `dichotomy`: if two transports with the vertex fixed agree on the hyperplane up to `c`, then
  `A = c B` or `A = c B W` with `W` the reflection in the hyperplane. The proof evaluates the first
  quadric at `e₀`: no quadric contains `x₀²`.
-/

namespace Paper60.OpusBases.X60

open Matrix Finset

/-- Twice the symmetric matrices of the ten quadrics. -/
def QZ : Fin 10 → Matrix (Fin 7) (Fin 7) ℤ :=
  ![!![0, 0, 1, 0, 0, 0, 0; 0, -2, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 1, 0, 0, 0; 0, 0, -1, 0, -1, 0, 2],
  !![0, 0, 0, 1, 0, 0, 0; 0, 0, -1, 0, 0, 0, 1; 0, -1, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, -2; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, -2, 0, 0, 0],
  !![0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, -2, 0, 0, 0, 1; 0, 0, 0, 0, 0, -1, 0; 1, 0, 0, 0, 0, 0, -1; 0, 0, 0, -1, 0, 2, 0; 0, 0, 1, 0, -1, 0, -4],
  !![0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0; 0, 0, -1, 0, -1, 0, 0; 0, 0, 0, -1, 0, 0, 0; 1, 0, 0, 0, 0, 0, -2; 0, 0, 0, 0, 0, -2, 0],
  !![0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, -2, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 0, -1, 0, -2],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, -2, 0, 0, 0, 2; 0, 1, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0; 0, 0, 2, 0, 0, 0, -2],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, -1, 0, 0, 0; 0, 0, -1, 0, -1, 0, 0; 0, 1, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -2, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, -2, 0, -1, 0; 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, -1, 0, 2, 0; 0, 0, 1, 0, -1, 0, -2],
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, -1, 0, -1; 0, 0, 0, -1, 0, 0, 0; 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, -1, 0, -1, 0]]

/-- The complex quadrics. -/
def QC (k : Fin 10) : Matrix (Fin 7) (Fin 7) ℂ := (QZ k).map (Int.cast : ℤ → ℂ)

/-- The vertex. -/
def vZ : Fin 7 → ℤ := ![2, 0, 1, 0, -1, 0, 1]
/-- The hyperplane `h`. -/
def hZ : Fin 7 → ℤ := ![1, 0, 1, 0, -1, 0, 2]
/-- `QZ k v = svZ k • h`. -/
def svZ : Fin 10 → ℤ := ![1, 0, -1, 0, 1, 0, 0, 0, 0, 0]
/-- The pivot entry of each quadric. -/
def piv : Fin 10 → Fin 7 × Fin 7 :=
  ![(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5)]

theorem QZ_symm : ∀ k, (QZ k)ᵀ = QZ k := by decide
theorem QZ_v : ∀ k, QZ k *ᵥ vZ = svZ k • hZ := by decide
theorem QZ_00 : ∀ k, QZ k 0 0 = 0 := by decide
theorem QZ_piv : ∀ k l, QZ k (piv l).1 (piv l).2 = if k = l then 1 else 0 := by decide

def vC : Fin 7 → ℂ := fun i => (vZ i : ℂ)
def hC : Fin 7 → ℂ := fun i => (hZ i : ℂ)

theorem QC_symm (k : Fin 10) : (QC k)ᵀ = QC k := by
  rw [QC, ← transpose_map, QZ_symm]

theorem QC_v (k : Fin 10) : QC k *ᵥ vC = (svZ k : ℂ) • hC := by
  have := congrArg (fun w => fun i => ((w i : ℤ) : ℂ)) (QZ_v k)
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at this
  funext i
  simpa [QC, vC, hC, mulVec, dotProduct] using congrFun this i

theorem hC_vC : hC ⬝ᵥ vC = 6 := by
  simp [hC, vC, hZ, vZ, dotProduct, Fin.sum_univ_succ]
  norm_num

theorem hC_ne : hC ≠ 0 := fun h => by
  have := congrArg (· ⬝ᵥ vC) h
  simp [hC_vC] at this

/-- The quadrics are linearly independent (their pivot entries). -/
theorem QC_indep {d : Fin 10 → ℂ} (h : ∑ l, d l • QC l = 0) : d = 0 := by
  funext k
  have := congrFun (congrFun h (piv k).1) (piv k).2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, QC, Matrix.map_apply, QZ_piv,
    Matrix.zero_apply] at this
  simpa [apply_ite (Int.cast : ℤ → ℂ)] using this

/-- `A` transports the quadrics. -/
def Transports (A : Matrix (Fin 7) (Fin 7) ℂ) (T : Matrix (Fin 10) (Fin 10) ℂ) : Prop :=
  ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k

theorem T_det_ne {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0) {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) : T.det ≠ 0 := by
  intro h0
  obtain ⟨d, hd, hdT⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hd
  apply QC_indep
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hT' : ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k := hT
  have key : Aᵀ * (∑ l, d l • QC l) * A = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hT', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have : ∀ k, (∑ l, d l * T l k) = (d ᵥ* T) k := fun k => rfl
    simp only [this, hdT, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  calc ∑ l, d l • QC l = (Aᵀ)⁻¹ * (Aᵀ * (∑ l, d l • QC l) * A) * A⁻¹ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAt, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one]
    _ = 0 := by rw [key, Matrix.mul_zero, Matrix.zero_mul]

/-- The transported quadrics in `I₂(v)` are singular at `A⁻¹ v`. -/
theorem singular_combo {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) (y : Fin 10 → ℂ)
    (hy : y ⬝ᵥ (T⁻¹ *ᵥ fun k => (svZ k : ℂ)) = 0) :
    ∑ l, y l • (QC l *ᵥ (A⁻¹ *ᵥ vC)) = 0 := by
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr (T_det_ne hA hT)
  have hT' : ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k := hT
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  obtain ⟨d, hdd⟩ : ∃ d, d = y ᵥ* T⁻¹ := ⟨_, rfl⟩
  have hy' : y = d ᵥ* T := by rw [hdd, vecMul_vecMul, nonsing_inv_mul _ hTu, vecMul_one]
  have hd : ∑ m, d m * (svZ m : ℂ) = 0 := by
    have : d ⬝ᵥ (fun k => (svZ k : ℂ)) = y ⬝ᵥ (T⁻¹ *ᵥ fun k => (svZ k : ℂ)) := by
      rw [hdd, dotProduct_mulVec]
    rw [hy] at this
    simpa [dotProduct] using this
  have hsum : ∑ l, y l • QC l = ∑ m, d m • (Aᵀ * QC m * A) := by
    have e : ∑ m, d m • (Aᵀ * QC m * A) = ∑ k, (d ᵥ* T) k • QC k := by
      simp only [hT', Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      rfl
    rw [e, ← hy']
  have hAp : A *ᵥ (A⁻¹ *ᵥ vC) = vC := by rw [mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec]
  calc ∑ l, y l • (QC l *ᵥ (A⁻¹ *ᵥ vC)) = (∑ l, y l • QC l) *ᵥ (A⁻¹ *ᵥ vC) := by
        rw [Matrix.sum_mulVec]
        simp only [Matrix.smul_mulVec]
    _ = ∑ m, d m • (Aᵀ *ᵥ (QC m *ᵥ vC)) := by
        rw [hsum, Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hAp]
    _ = (∑ m, d m * (svZ m : ℂ)) • (Aᵀ *ᵥ hC) := by
        simp only [QC_v, mulVec_smul, smul_smul, Finset.sum_smul]
    _ = 0 := by rw [hd, zero_smul]

/-- **The vertex is fixed.** -/
theorem vertex {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0) {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) : ∃ c : ℂ, c ≠ 0 ∧ A *ᵥ vC = c • vC := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  obtain ⟨p, hpdef⟩ : ∃ p, p = A⁻¹ *ᵥ vC := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = T⁻¹ *ᵥ fun k => (svZ k : ℂ) := ⟨_, rfl⟩
  have hAp : A *ᵥ p = vC := by rw [hpdef, mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec]
  have sc (y : Fin 10 → ℂ) (hy : y ⬝ᵥ ψ = 0) : ∑ l, y l • (QC l *ᵥ p) = 0 := by
    rw [hpdef]
    exact singular_combo hA hT y (by rw [← hψ]; exact hy)
  -- pairwise proportionality
  have single (a : Fin 10) (ha : ψ a = 0) : QC a *ᵥ p = 0 := by
    have := sc (Pi.single a 1) (by simp [dotProduct, Pi.single_apply, ha])
    simpa [Pi.single_apply] using this
  have pair (a b : Fin 10) (hab : a ≠ b) : ψ b • (QC a *ᵥ p) = ψ a • (QC b *ᵥ p) := by
    have := sc (Pi.single a (ψ b) - Pi.single b (ψ a)) (by
      simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring)
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact sub_eq_zero.mp this
  have key (a b : Fin 10) (i j : Fin 7) :
      (QC a *ᵥ p) i * (QC b *ᵥ p) j - (QC a *ᵥ p) j * (QC b *ᵥ p) i = 0 := by
    by_cases hab : a = b
    · subst hab; ring
    by_cases ha : ψ a = 0
    · simp [single a ha]
    · have h := pair a b hab
      have hb : QC b *ᵥ p = (ψ b / ψ a) • (QC a *ᵥ p) := by
        rw [div_eq_mul_inv, mul_comm, ← smul_smul, h, smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [hb]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  have e0 : QC 0 *ᵥ p = ![p 2, -2 * p 1, p 0 - p 6, p 5, -p 6, p 3, -p 2 - p 4 + 2 * p 6] := by
    funext i; fin_cases i <;> simp [QC, QZ, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  have e1 : QC 1 *ᵥ p = ![p 3, -p 2 + p 6, -p 1, p 0 - 2 * p 6, 0, 0, p 1 - 2 * p 3] := by
    funext i; fin_cases i <;> simp [QC, QZ, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  have e2 : QC 2 *ᵥ p = ![p 4, 0, -2 * p 2 + p 6, -p 5, p 0 - p 6, -p 3 + 2 * p 5,
      p 2 - p 4 - 4 * p 6] := by
    funext i; fin_cases i <;> simp [QC, QZ, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  have m0101 : (p 2) * (-p 2 + p 6) - (-2 * p 1) * (p 3) = 0 := by
    have h := key 0 1 0 1
    rw [e0, e1] at h
    simpa using h
  have m0103 : (p 2) * (p 0 - 2 * p 6) - (p 5) * (p 3) = 0 := by
    have h := key 0 1 0 3
    rw [e0, e1] at h
    simpa using h
  have m0105 : (p 2) * (0) - (p 3) * (p 3) = 0 := by
    have h := key 0 1 0 5
    rw [e0, e1] at h
    simpa using h
  have m0112 : (-2 * p 1) * (-p 1) - (p 0 - p 6) * (-p 2 + p 6) = 0 := by
    have h := key 0 1 1 2
    rw [e0, e1] at h
    simpa using h
  have m0114 : (-2 * p 1) * (0) - (-p 6) * (-p 2 + p 6) = 0 := by
    have h := key 0 1 1 4
    rw [e0, e1] at h
    simpa using h
  have m0116 : (-2 * p 1) * (p 1 - 2 * p 3) - (-p 2 - p 4 + 2 * p 6) * (-p 2 + p 6) = 0 := by
    have h := key 0 1 1 6
    rw [e0, e1] at h
    simpa using h
  have m0123 : (p 0 - p 6) * (p 0 - 2 * p 6) - (p 5) * (-p 1) = 0 := by
    have h := key 0 1 2 3
    rw [e0, e1] at h
    simpa using h
  have m0125 : (p 0 - p 6) * (0) - (p 3) * (-p 1) = 0 := by
    have h := key 0 1 2 5
    rw [e0, e1] at h
    simpa using h
  have m0134 : (p 5) * (0) - (-p 6) * (p 0 - 2 * p 6) = 0 := by
    have h := key 0 1 3 4
    rw [e0, e1] at h
    simpa using h
  have m0136 : (p 5) * (p 1 - 2 * p 3) - (-p 2 - p 4 + 2 * p 6) * (p 0 - 2 * p 6) = 0 := by
    have h := key 0 1 3 6
    rw [e0, e1] at h
    simpa using h
  have m0202 : (p 2) * (-2 * p 2 + p 6) - (p 0 - p 6) * (p 4) = 0 := by
    have h := key 0 2 0 2
    rw [e0, e2] at h
    simpa using h
  have m0204 : (p 2) * (p 0 - p 6) - (-p 6) * (p 4) = 0 := by
    have h := key 0 2 0 4
    rw [e0, e2] at h
    simpa using h
  have m0206 : (p 2) * (p 2 - p 4 - 4 * p 6) - (-p 2 - p 4 + 2 * p 6) * (p 4) = 0 := by
    have h := key 0 2 0 6
    rw [e0, e2] at h
    simpa using h
  have m0235 : (p 5) * (-p 3 + 2 * p 5) - (p 3) * (-p 5) = 0 := by
    have h := key 0 2 3 5
    rw [e0, e2] at h
    simpa using h
  have m1201 : (p 3) * (0) - (-p 2 + p 6) * (p 4) = 0 := by
    have h := key 1 2 0 1
    rw [e1, e2] at h
    simpa using h
  have t1 : (p 1) ^ 2 = 0 := by linear_combination (1/2 : ℂ) * m0101 + (-1 : ℂ) * m0114 + (-1/2 : ℂ) * m0116 + (1 : ℂ) * m0125 + (-1/2 : ℂ) * m1201
  have t3 : (p 3) ^ 2 = 0 := by linear_combination (-1 : ℂ) * m0105
  have t5 : (p 5) ^ 2 = 0 := by linear_combination (1/2 : ℂ) * m0235
  have t0 : (p 0 - 2 * p 6) ^ 2 = 0 := by linear_combination (2 : ℂ) * m0101 + (2 : ℂ) * m0103 + (1 : ℂ) * m0123 + (-4 : ℂ) * m0125 + (-3 : ℂ) * m0134 + (-1 : ℂ) * m0136 + (-1 : ℂ) * m0202 + (-1 : ℂ) * m0204
  have t2 : (p 2 - p 6) ^ 2 = 0 := by linear_combination (-1 : ℂ) * m0101 + (1 : ℂ) * m0114 + (2 : ℂ) * m0125
  have t4 : (p 4 + p 6) ^ 2 = 0 := by linear_combination (5 : ℂ) * m0101 + (-4 : ℂ) * m0112 + (-11 : ℂ) * m0114 + (-4 : ℂ) * m0116 + (6 : ℂ) * m0125 + (-4 : ℂ) * m0134 + (4 : ℂ) * m0204 + (1 : ℂ) * m0206 + (-4 : ℂ) * m1201
  have hp : p = p 6 • vC := by
    funext i
    fin_cases i <;> simp [vC, vZ]
    · linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.mp t0
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp t1
    · linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.mp t2
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp t3
    · linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.mp t4
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp t5
  have hp6 : p 6 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hp
    have : vC = 0 := by rw [← hAp, hp, mulVec_zero]
    have := congrFun this 0
    simp [vC, vZ] at this
  generalize hc : p 6 = c at hp hp6
  refine ⟨c⁻¹, inv_ne_zero hp6, ?_⟩
  have : vC = c⁻¹ • p := by rw [hp, smul_smul, inv_mul_cancel₀ hp6, one_smul]
  conv_lhs => rw [this]
  rw [mulVec_smul, hAp]

theorem dot_QC_symm (k : Fin 10) (x y : Fin 7 → ℂ) : x ⬝ᵥ (QC k *ᵥ y) = (QC k *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, QC_symm]

/-- A transport evaluated on a quadric. -/
theorem quad_transport {A : Matrix (Fin 7) (Fin 7) ℂ} {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) (l : Fin 10) (x : Fin 7 → ℂ) :
    (A *ᵥ x) ⬝ᵥ (QC l *ᵥ (A *ᵥ x)) = ∑ k, T l k * (x ⬝ᵥ (QC k *ᵥ x)) := by
  have h := congrArg (fun M => x ⬝ᵥ (M *ᵥ x)) (hT l)
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul] at h
  rw [← h, ← mulVec_mulVec, ← mulVec_mulVec]
  conv_rhs => rw [dotProduct_mulVec, vecMul_transpose]

/-- **The hyperplane is preserved**, with the eigenvalue of the vertex. -/
theorem hyper_inv {A : Matrix (Fin 7) (Fin 7) ℂ} {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) {c : ℂ} (hc : c ≠ 0) (hv : A *ᵥ vC = c • vC) (x : Fin 7 → ℂ) :
    hC ⬝ᵥ (A *ᵥ x) = c * (hC ⬝ᵥ x) := by
  have hT' : ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k := hT
  set s := ∑ k, T 0 k * (svZ k : ℂ)
  have e1 : (Aᵀ * QC 0 * A) *ᵥ vC = c • (Aᵀ *ᵥ hC) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_smul, mulVec_smul, QC_v]
    simp [svZ]
  have e2 : (∑ k, T 0 k • QC k) *ᵥ vC = s • hC := by
    rw [Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, QC_v, smul_smul]
    rw [← Finset.sum_smul]
  have h1 : c • (Aᵀ *ᵥ hC) = s • hC := by rw [← e1, ← e2, hT' 0]
  have hAt : Aᵀ *ᵥ hC = (c⁻¹ * s) • hC := by
    rw [← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hdot (y : Fin 7 → ℂ) : hC ⬝ᵥ (A *ᵥ y) = (c⁻¹ * s) * (hC ⬝ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAt, smul_dotProduct, smul_eq_mul]
  have hμ : c⁻¹ * s = c := by
    have e := hdot vC
    rw [hv, dotProduct_smul, hC_vC, smul_eq_mul] at e
    have : (6 : ℂ) ≠ 0 := by norm_num
    exact (mul_right_cancel₀ this e).symm
  rw [hdot, hμ]

/-- **The kernel dichotomy.** -/
theorem dichotomy {A B : Matrix (Fin 7) (Fin 7) ℂ} {TA TB : Matrix (Fin 10) (Fin 10) ℂ}
    (hTA : Transports A TA) (hTB : Transports B TB) {a b c : ℂ}
    (hAv : A *ᵥ vC = a • vC) (hBv : B *ᵥ vC = b • vC)
    (hBh : ∀ x, hC ⬝ᵥ (B *ᵥ x) = b * (hC ⬝ᵥ x))
    (hAB : ∀ x, hC ⬝ᵥ x = 0 → A *ᵥ x = c • (B *ᵥ x)) :
    (∀ x, A *ᵥ x = c • (B *ᵥ x)) ∨
      (∀ x, A *ᵥ x = c • (B *ᵥ (x - ((hC ⬝ᵥ x) / 3) • vC))) := by
  set δ := a - c * b
  have hdec (x : Fin 7 → ℂ) : A *ᵥ x = c • (B *ᵥ x) + ((hC ⬝ᵥ x) / 6 * δ) • vC := by
    have hy : hC ⬝ᵥ (x - ((hC ⬝ᵥ x) / 6) • vC) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, hC_vC, smul_eq_mul]
      ring
    have e := hAB _ hy
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, hAv, hBv, sub_eq_iff_eq_add] at e
    rw [e]
    simp only [smul_sub, smul_smul]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- evaluate the first quadric at `e₀`
  set e0 : Fin 7 → ℂ := Pi.single 0 1
  have hq0 (M : Matrix (Fin 7) (Fin 7) ℂ) (T : Matrix (Fin 10) (Fin 10) ℂ) (hT : Transports M T) :
      (M *ᵥ e0) ⬝ᵥ (QC 0 *ᵥ (M *ᵥ e0)) = 0 := by
    rw [quad_transport hT]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : e0 ⬝ᵥ (QC k *ᵥ e0) = 0 := by
      simp [e0, QC, QZ_00, mulVec, dotProduct, Pi.single_apply]
    rw [this, mul_zero]
  have hA0 := hq0 A TA hTA
  have hB0 := hq0 B TB hTB
  have he0 : hC ⬝ᵥ e0 = 1 := by simp [e0, hC, hZ, dotProduct, Pi.single_apply]
  have hu : hC ⬝ᵥ (B *ᵥ e0) = b := by rw [hBh, he0, mul_one]
  rw [hdec, he0] at hA0
  have hvu : vC ⬝ᵥ (QC 0 *ᵥ (B *ᵥ e0)) = b := by
    rw [dot_QC_symm, QC_v]
    simp [svZ, hu]
  have hvv : vC ⬝ᵥ (QC 0 *ᵥ vC) = 6 := by
    rw [QC_v]
    simp [svZ, dotProduct_comm, hC_vC]
  have huv : (B *ᵥ e0) ⬝ᵥ (QC 0 *ᵥ vC) = b := by
    rw [QC_v]
    simp [svZ, dotProduct_comm, hu]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hvv] at hA0
  have key : δ * (2 * c * b + δ) = 0 := by
    linear_combination 6 * hA0 - 6 * c ^ 2 * hB0 - c * δ * hvu - c * δ * huv
  rcases mul_eq_zero.mp key with h | h
  · left
    intro x
    rw [hdec, h, mul_zero, zero_smul, add_zero]
  · right
    intro x
    have hδ : δ = -2 * c * b := by linear_combination h
    rw [hdec, hδ, mulVec_sub, mulVec_smul, hBv]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Paper60.OpusBases.X60
