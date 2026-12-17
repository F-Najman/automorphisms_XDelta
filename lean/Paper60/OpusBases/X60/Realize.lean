import Paper60.OpusBases.X60.Points

/-! # Projectivities of the hyperplane permuting the twelve branch points

On the hyperplane `h = 0` we use the coordinates `x₀, x₁, x₂, x₃, x₅, x₆` (`H6`). A permutation `π`
of the twelve points `b6 i` is *realized* if some invertible `g` maps every `b6 i` to a nonzero
multiple of `b6 (π i)`. The realized permutations form a subgroup `R` of `Perm (Fin 12)`.

The basic identity (`det_mul_realize`): if `g` realizes `π` with multipliers `c`, then for every
6-tuple `S` of indices, `det(b6 ∘ S) · det g = (∏ c ∘ S) · det(b6 ∘ π ∘ S)`.
-/

namespace Paper60.OpusBases.X60

open Matrix Finset

/-- Coordinates on the hyperplane `h = 0`: drop `x₄ = x₀ + x₂ + 2x₆`. -/
def H6 : Fin 6 → Fin 7 := ![0, 1, 2, 3, 5, 6]

/-- The twelve points in hyperplane coordinates. -/
noncomputable def b6 (i : Fin 12) : Fin 6 → ℂ := fun a => β i (H6 a)

/-- The matrix with rows `b6 (S a)`. -/
noncomputable def MS (S : Fin 6 → Fin 12) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun a b => b6 (S a) b

/-- Its exact version over `K`. -/
def MK (S : Fin 6 → Fin 12) : Matrix (Fin 6) (Fin 6) K := Matrix.of fun a b => βK (S a) (H6 b)

theorem MS_eq_map (S : Fin 6 → Fin 12) : MS S = (MK S).map evalC := by
  ext a b
  rfl

theorem det_MS (S : Fin 6 → Fin 12) : (MS S).det = evalC (MK S).det := by
  rw [MS_eq_map, RingHom.map_det]
  rfl

/-- `g` realizes `π`. -/
def Realizes (g : Matrix (Fin 6) (Fin 6) ℂ) (π : Equiv.Perm (Fin 12)) : Prop :=
  g.det ≠ 0 ∧ ∀ i, ∃ c : ℂ, c ≠ 0 ∧ g *ᵥ b6 i = c • b6 (π i)

theorem Realizes.mul {g g' : Matrix (Fin 6) (Fin 6) ℂ} {π π' : Equiv.Perm (Fin 12)}
    (h : Realizes g π) (h' : Realizes g' π') : Realizes (g' * g) (π' * π) := by
  refine ⟨by rw [det_mul]; exact mul_ne_zero h'.1 h.1, fun i => ?_⟩
  obtain ⟨c, hc, hg⟩ := h.2 i
  obtain ⟨c', hc', hg'⟩ := h'.2 (π i)
  refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
  rw [← mulVec_mulVec, hg, mulVec_smul, hg', smul_smul, Equiv.Perm.mul_apply]

theorem Realizes.inv {g : Matrix (Fin 6) (Fin 6) ℂ} {π : Equiv.Perm (Fin 12)}
    (h : Realizes g π) : Realizes g⁻¹ π⁻¹ := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr h.1
  refine ⟨by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero h.1, fun j => ?_⟩
  obtain ⟨c, hc, hg⟩ := h.2 (π⁻¹ j)
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hg
  rw [Equiv.Perm.inv_def]
  have := congrArg (fun v => g⁻¹ *ᵥ v) hg
  simp only [mulVec_mulVec, nonsing_inv_mul g hu, one_mulVec, mulVec_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The realized permutations. -/
def R : Subgroup (Equiv.Perm (Fin 12)) where
  carrier := {π | ∃ g, Realizes g π}
  mul_mem' := by
    rintro π π' ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g * g', hg'.mul hg⟩
  one_mem' := ⟨1, ⟨by rw [det_one]; exact one_ne_zero, fun i => ⟨1, one_ne_zero, by rw [one_mulVec, one_smul]; rfl⟩⟩⟩
  inv_mem' := by
    rintro π ⟨g, hg⟩
    exact ⟨g⁻¹, hg.inv⟩

/-- **The basic identity.** -/
theorem det_mul_realize {g : Matrix (Fin 6) (Fin 6) ℂ} {π : Equiv.Perm (Fin 12)} {c : Fin 12 → ℂ}
    (hc : ∀ i, g *ᵥ b6 i = c i • b6 (π i)) (S : Fin 6 → Fin 12) :
    (MS S).det * g.det = (∏ a, c (S a)) * (MS (π ∘ S)).det := by
  have key : MS S * gᵀ = diagonal (fun a => c (S a)) * MS (π ∘ S) := by
    ext a b
    have := congrFun (hc (S a)) b
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, diagonal_mul]
    simp only [MS, of_apply, transpose_apply, Function.comp_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm (b6 (S a) k) (g b k)
  have := congrArg det key
  rwa [det_mul, det_transpose, det_mul, det_diagonal] at this

theorem det_eq_zero_iff_of_realizes {g : Matrix (Fin 6) (Fin 6) ℂ} {π : Equiv.Perm (Fin 12)}
    (h : Realizes g π) (S : Fin 6 → Fin 12) :
    (MS (π ∘ S)).det = 0 ↔ (MS S).det = 0 := by
  choose c hc0 hc using h.2
  have e := det_mul_realize hc S
  have hp : (∏ a, c (S a)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hc0 _
  constructor
  · intro h0
    rw [h0, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right h.1
  · intro h0
    rw [h0, zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hp

end Paper60.OpusBases.X60
