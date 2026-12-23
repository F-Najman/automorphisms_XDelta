import Paper60.Row40.Lines

/-! # The discriminant of the level-40 net

The determinant factors as five linear forms. An invertible transformation
preserving this quintic up to scale must preserve the five lines as a set.
-/

namespace Paper60.Row40
open Matrix Lines

def PreservesDiscriminant (B : M3) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B *ᵥ t)).det = c * (net t).det

set_option maxHeartbeats 1500000 in
theorem det_net (t : V3) : (net t).det = 2 * ∏ i : Fin 5, line i ⬝ᵥ t := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero,
    Matrix.submatrix_apply, net, H₁, H₂, H₃]
  norm_num [Fin.succAbove, Fin.predAbove, Fin.prod_univ_succ, line, normals, dotProduct,
    Fin.sum_univ_three, map_ofNat,
    show embed Zsqrtd.sqrtd = w from rfl]
  linear_combination 2 * (t 0 + t 2) * (2 * t 0 + t 1 + 3 * t 2) * t 0 * t 2 ^ 2 * w_sq

noncomputable section

private def dual (u : V3) : V3 →ₗ[ℂ] ℂ where
  toFun x := u ⬝ᵥ x
  map_add' := dotProduct_add u
  map_smul' c x := dotProduct_smul c u x

private theorem component (u : V3)
    (hu : u ⬝ᵥ ![1,1,1] ≠ 0)
    (h : ∀ t : V3, u ⬝ᵥ t = 0 → ∃ j, line j ⬝ᵥ t = 0)
    (hne : ∀ j, line j ⬝ᵥ ![1,1,1] ≠ 0) :
    ∃ (j : Fin 5) (c : ℂ), c ≠ 0 ∧ u = c • line j := by
  let K := (dual u).ker
  let S (j : Fin 5) := ((dual (line j)).domRestrict K).ker
  have hc : ⋃ j, (S j : Set K) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨j,hj⟩ := h x.val x.property
    exact Set.mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨j,hj⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
  have hker (x : V3) (hx : u ⬝ᵥ x = 0) : line j ⬝ᵥ x = 0 := by
    change (⟨x,hx⟩ : K) ∈ S j
    rw [hj]
    exact Submodule.mem_top
  let v : V3 := ![1,1,1]
  refine ⟨j, (u ⬝ᵥ v) / (line j ⬝ᵥ v), div_ne_zero hu (hne j), ?_⟩
  funext k
  have he := hker (u k • v - (u ⬝ᵥ v) • Pi.single k 1) (by
    simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    ring)
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at he
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hne j)]
  exact sub_eq_zero.mp he

/-- The projective permutation on the discriminant lines together with its scales. -/
theorem disc_action {B : M3} (h : PreservesDiscriminant B) :
    ∃ (p : Fin 5 → Fin 5) (a : Fin 5 → ℂ), (∀ i, a i ≠ 0) ∧
      ∀ i, line i ᵥ* B = a i • line (p i) := by
  have hn : (net ![1,1,1]).det ≠ 0 := by
    rw [det_net]
    norm_num [Fin.prod_univ_succ, line, normals, dotProduct, Fin.sum_univ_three, map_ofNat,
      show embed Zsqrtd.sqrtd = w from rfl]
    constructor
    · intro he
      have hw := w_sq
      rw [show w = -1 by linear_combination he] at hw
      norm_num at hw
    · intro he
      have hw := w_sq
      rw [show w = 1 by linear_combination -he] at hw
      norm_num at hw
  obtain ⟨k,hk,h⟩ := h
  have hn' : (net (B *ᵥ ![1,1,1])).det ≠ 0 := by rw [h]; exact mul_ne_zero hk hn
  rw [det_net] at hn hn'
  have nz {t : V3} (ht : 2 * ∏ i : Fin 5, line i ⬝ᵥ t ≠ 0) (i : Fin 5) :
      line i ⬝ᵥ t ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) i (Finset.mem_univ _)
  have ex (i : Fin 5) : ∃ (j : Fin 5) (c : ℂ), c ≠ 0 ∧ line i ᵥ* B = c • line j := by
    refine component _ (by rw [← dotProduct_mulVec]; exact nz hn' i) ?_ (nz hn)
    intro t ht
    rw [← dotProduct_mulVec] at ht
    have hz : (net (B *ᵥ t)).det = 0 := by
      rw [det_net, Finset.prod_eq_zero (Finset.mem_univ i) ht, mul_zero]
    rw [h, det_net] at hz
    by_contra! hne
    exact mul_ne_zero hk (mul_ne_zero (by norm_num)
      (Finset.prod_ne_zero_iff.mpr (fun j _ => hne j))) hz
  choose p a ha he using ex
  exact ⟨p,a,ha,he⟩

end
end Paper60.Row40
