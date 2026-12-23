import Paper60.OpusBases.X38.Sections
import Paper60.OpusBases.X38.Tensor
import Paper60.OpusBases.X38.Bidegree
import Paper60.Level63CanonicalFieldGeneration
import Paper60.X0Batch.Genera

/-! # The bidegree-`(3, 3)` model of X₀(38)

The canonical quadric of X₀(38) splits over `ℚ(ω)`. With the split coordinates `Y' = P · r`
(`Yp`) we have `Y'₀Y'₃ = Y'₁Y'₂` (`Yp_quad`), and with `u = Y'₁/Y'₀`, `w = Y'₂/Y'₀` the curve is
`F'(u, w) = Σ φₖₗ uᵏwˡ = 0` (`curve`), `φ = Split.phi`.

Completeness comes from the independence statements of `X38.Sections`: a quadratic form
vanishing on `Y'` is a multiple of `y₀y₃ − y₁y₂` (`quad_on_Yp`), and a cubic form vanishing on `Y'`
agrees with a multiple of the cubic `C'` on the quadric (`cub_on_Yp`). Hence the monomials `uⁱwʲ`,
`i, j ≤ 2`, are independent (`indep22`), every relation of bidegree `(3, 3)` is a multiple of `F'`
(`complete33`), and `ℂ(u, w)` is the whole function field (`adjoin_eq_top`). -/

namespace Paper60.OpusBases.X38

open TauCeti TauCeti.RiemannSurface Polynomial
open Split Bidegree
open Paper60.L21 (ω ω_sq)
open Paper60.OpusBases.Genus4
open scoped IntermediateField

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L38 = 4 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus38)

theorem finite_field : Finite (L38 ≃ₐ[ℂ] L38) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_field]; decide)

/-! ### The change of coordinates -/

section generic

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem act_Pm (x : Fin 4 → A) :
    act Pm x 0 = Y0 (algebraMap ℂ A ω) (x 0) (x 1) (x 2) (x 3) ∧
    act Pm x 1 = Y1 (algebraMap ℂ A ω) (x 0) (x 1) (x 2) (x 3) ∧
    act Pm x 2 = Y2 (algebraMap ℂ A ω) (x 0) (x 1) (x 2) (x 3) ∧
    act Pm x 3 = Y3 (algebraMap ℂ A ω) (x 0) (x 1) (x 2) (x 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [act, Pm, Fin.sum_univ_four, Algebra.smul_def, Y0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_add, map_mul, map_neg, map_ofNat, map_one, map_zero]
    ring
  · simp only [act, Pm, Fin.sum_univ_four, Algebra.smul_def, Y1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_add, map_mul, map_neg, map_ofNat]
  · simp only [act, Pm, Fin.sum_univ_four, Algebra.smul_def, Y2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_add, map_mul, map_neg, map_one, map_zero]
    ring
  · simp only [act, Pm, Fin.sum_univ_four, Algebra.smul_def, Y3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_add, map_mul, map_neg, map_ofNat, map_one, map_zero]
    ring

/-- The coefficients of the monomials `uⁱwʲ`, `i, j ≤ 2`, as a quadratic form in
`(1, u, w, uw)`. -/
def mat22 (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![c00, c10, c01, c11], ![0, c20, 0, c21], ![0, 0, c02, c12], ![0, 0, 0, c22]]

theorem quad_mat22 (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℂ) (x : Fin 4 → A) :
    quad (fun p ↦ mat22 c00 c01 c02 c10 c11 c12 c20 c21 c22 p.1 p.2) x =
      algebraMap ℂ A c00 * x 0 ^ 2 + algebraMap ℂ A c10 * (x 0 * x 1) +
        algebraMap ℂ A c01 * (x 0 * x 2) + algebraMap ℂ A c11 * (x 0 * x 3) +
        algebraMap ℂ A c20 * x 1 ^ 2 + algebraMap ℂ A c21 * (x 1 * x 3) +
        algebraMap ℂ A c02 * x 2 ^ 2 + algebraMap ℂ A c12 * (x 2 * x 3) +
        algebraMap ℂ A c22 * x 3 ^ 2 := by
  simp [quad, Fintype.sum_prod_type, Fin.sum_univ_four, Algebra.smul_def, mat22]
  ring

/-- The coefficients of the monomials `uⁱwʲ`, `i, j ≤ 3`, as a cubic form in `(1, u, w, uw)`. -/
def ten33 (ψ : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → Fin 4 → ℂ :=
  ![![![ψ 0 0, ψ 1 0, ψ 0 1, ψ 1 1], ![0, ψ 2 0, 0, ψ 2 1], ![0, 0, ψ 0 2, ψ 1 2],
      ![0, 0, 0, ψ 2 2]],
    ![![0, 0, 0, 0], ![0, ψ 3 0, 0, ψ 3 1], ![0, 0, 0, 0], ![0, 0, 0, ψ 3 2]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, ψ 0 3, ψ 1 3], ![0, 0, 0, ψ 2 3]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, ψ 3 3]]]

theorem cub_ten33 (ψ : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → A) :
    cub (fun p ↦ ten33 ψ p.1 p.2.1 p.2.2) x =
      algebraMap ℂ A (ψ 0 0) * x 0 ^ 3 + algebraMap ℂ A (ψ 1 0) * (x 0 ^ 2 * x 1) +
        algebraMap ℂ A (ψ 0 1) * (x 0 ^ 2 * x 2) + algebraMap ℂ A (ψ 1 1) * (x 0 ^ 2 * x 3) +
        algebraMap ℂ A (ψ 2 0) * (x 0 * x 1 ^ 2) + algebraMap ℂ A (ψ 2 1) * (x 0 * x 1 * x 3) +
        algebraMap ℂ A (ψ 0 2) * (x 0 * x 2 ^ 2) + algebraMap ℂ A (ψ 1 2) * (x 0 * x 2 * x 3) +
        algebraMap ℂ A (ψ 2 2) * (x 0 * x 3 ^ 2) +
        algebraMap ℂ A (ψ 3 0) * x 1 ^ 3 + algebraMap ℂ A (ψ 3 1) * (x 1 ^ 2 * x 3) +
        algebraMap ℂ A (ψ 3 2) * (x 1 * x 3 ^ 2) +
        algebraMap ℂ A (ψ 0 3) * x 2 ^ 3 + algebraMap ℂ A (ψ 1 3) * (x 2 ^ 2 * x 3) +
        algebraMap ℂ A (ψ 2 3) * (x 2 * x 3 ^ 2) + algebraMap ℂ A (ψ 3 3) * x 3 ^ 3 := by
  simp [cub, Fintype.sum_prod_type, Fin.sum_univ_four, Algebra.smul_def, ten33]
  ring

end generic

theorem act_Pm_complex (x : Fin 4 → ℂ) :
    act Pm x 0 = Y0 ω (x 0) (x 1) (x 2) (x 3) ∧ act Pm x 1 = Y1 ω (x 0) (x 1) (x 2) (x 3) ∧
    act Pm x 2 = Y2 ω (x 0) (x 1) (x 2) (x 3) ∧ act Pm x 3 = Y3 ω (x 0) (x 1) (x 2) (x 3) :=
  act_Pm x

theorem quad_mat22_complex (c00 c01 c02 c10 c11 c12 c20 c21 c22 y0 y1 y2 y3 : ℂ) :
    quad (fun p ↦ mat22 c00 c01 c02 c10 c11 c12 c20 c21 c22 p.1 p.2) ![y0, y1, y2, y3] =
      c00 * y0 ^ 2 + c10 * (y0 * y1) + c01 * (y0 * y2) + c11 * (y0 * y3) + c20 * y1 ^ 2 +
        c21 * (y1 * y3) + c02 * y2 ^ 2 + c12 * (y2 * y3) + c22 * y3 ^ 2 :=
  quad_mat22 c00 c01 c02 c10 c11 c12 c20 c21 c22 ![y0, y1, y2, y3]

theorem cub_ten33_complex (ψ : Fin 4 → Fin 4 → ℂ) (y0 y1 y2 y3 : ℂ) :
    cub (fun p ↦ ten33 ψ p.1 p.2.1 p.2.2) ![y0, y1, y2, y3] =
      ψ 0 0 * y0 ^ 3 + ψ 1 0 * (y0 ^ 2 * y1) + ψ 0 1 * (y0 ^ 2 * y2) + ψ 1 1 * (y0 ^ 2 * y3) +
        ψ 2 0 * (y0 * y1 ^ 2) + ψ 2 1 * (y0 * y1 * y3) + ψ 0 2 * (y0 * y2 ^ 2) +
        ψ 1 2 * (y0 * y2 * y3) + ψ 2 2 * (y0 * y3 ^ 2) + ψ 3 0 * y1 ^ 3 + ψ 3 1 * (y1 ^ 2 * y3) +
        ψ 3 2 * (y1 * y3 ^ 2) + ψ 0 3 * y2 ^ 3 + ψ 1 3 * (y2 ^ 2 * y3) + ψ 2 3 * (y2 * y3 ^ 2) +
        ψ 3 3 * y3 ^ 3 :=
  cub_ten33 ψ ![y0, y1, y2, y3]

/-- The preimage of `y` under `P`. -/
def xOf (y : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![XN0 ω (y 0) (y 1) (y 2) (y 3) / 12, XN1 ω (y 0) (y 1) (y 2) (y 3) / 12,
    XN2 ω (y 0) (y 1) (y 2) (y 3) / 12, XN3 ω (y 0) (y 1) (y 2) (y 3) / 12]

theorem xOf_zero (y : Fin 4 → ℂ) : xOf y 0 = XN0 ω (y 0) (y 1) (y 2) (y 3) / 12 := rfl
theorem xOf_one (y : Fin 4 → ℂ) : xOf y 1 = XN1 ω (y 0) (y 1) (y 2) (y 3) / 12 := rfl
theorem xOf_two (y : Fin 4 → ℂ) : xOf y 2 = XN2 ω (y 0) (y 1) (y 2) (y 3) / 12 := rfl
theorem xOf_three (y : Fin 4 → ℂ) : xOf y 3 = XN3 ω (y 0) (y 1) (y 2) (y 3) / 12 := rfl

theorem act_xOf (y : Fin 4 → ℂ) : act Pm (xOf y) = y := by
  obtain ⟨h0, h1, h2, h3⟩ := act_Pm_complex (xOf y)
  have e0 := Y0_XN ω ω_sq (y 0) (y 1) (y 2) (y 3)
  have e1 := Y1_XN ω ω_sq (y 0) (y 1) (y 2) (y 3)
  have e2 := Y2_XN ω ω_sq (y 0) (y 1) (y 2) (y 3)
  have e3 := Y3_XN ω ω_sq (y 0) (y 1) (y 2) (y 3)
  have g0 : act Pm (xOf y) 0 = y 0 := by
    rw [h0, xOf_zero, xOf_one, xOf_two, xOf_three]
    simp only [Y0] at e0 ⊢
    linear_combination e0 / 12
  have g1 : act Pm (xOf y) 1 = y 1 := by
    rw [h1, xOf_zero, xOf_one, xOf_two, xOf_three]
    simp only [Y1] at e1 ⊢
    linear_combination e1 / 12
  have g2 : act Pm (xOf y) 2 = y 2 := by
    rw [h2, xOf_zero, xOf_one, xOf_two, xOf_three]
    simp only [Y2] at e2 ⊢
    linear_combination e2 / 12
  have g3 : act Pm (xOf y) 3 = y 3 := by
    rw [h3, xOf_zero, xOf_one, xOf_two, xOf_three]
    simp only [Y3] at e3 ⊢
    linear_combination e3 / 12
  funext a
  fin_cases a
  · exact g0
  · exact g1
  · exact g2
  · exact g3

/-- `P` is invertible. -/
theorem Pm_ker (c : Fin 4 → ℂ) (h : ∀ i, ∑ a, c a * Pm a i = 0) : c = 0 := by
  have key : ∀ x : Fin 4 → ℂ, ∑ a, c a * act Pm x a = 0 := by
    intro x
    simp only [act, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp only [← mul_assoc, ← Finset.sum_mul, h, zero_mul]
  funext b
  have := key (xOf (Pi.single b 1))
  rw [act_xOf] at this
  simpa [Pi.single_apply] using this

theorem four_omega_ne : (4 * ω + 8 : ℂ) ≠ 0 := by
  intro h
  have h2 : ω = -2 := by linear_combination h / 4
  have := ω_sq
  rw [h2] at this
  norm_num at this

/-! ### The split coordinates -/

local notation "ι" => algebraMap ℂ L38

/-- `ω` in the function field. -/
def Ω : L38 := ι ω

theorem Ω_sq : Ω ^ 2 = -Ω - 1 := by
  rw [Ω, ← map_pow, ω_sq, map_sub, map_neg, map_one]

/-- The split coordinates `Y' = P · r`. -/
def Yp : Fin 4 → L38 := act Pm r

theorem Yp_eq :
    Yp 0 = Y0 Ω (r 0) (r 1) (r 2) (r 3) ∧ Yp 1 = Y1 Ω (r 0) (r 1) (r 2) (r 3) ∧
    Yp 2 = Y2 Ω (r 0) (r 1) (r 2) (r 3) ∧ Yp 3 = Y3 Ω (r 0) (r 1) (r 2) (r 3) :=
  act_Pm r

theorem Qf_r : Qf (r 0) (r 1) (r 2) (r 3) = 0 := by
  simp only [Qf]
  linear_combination r_quad

theorem Cf_r : Cf (r 0) (r 1) (r 2) (r 3) = 0 := by
  simp only [Cf]
  linear_combination r_cubic

/-- The split quadric. -/
theorem Yp_quad : Yp 0 * Yp 3 = Yp 1 * Yp 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := Yp_eq
  have := quad_id Ω Ω_sq (r 0) (r 1) (r 2) (r 3)
  rw [Qf_r, mul_zero] at this
  rw [h0, h1, h2, h3]
  linear_combination this

theorem Yp_cubic : Cp Ω (Yp 0) (Yp 1) (Yp 2) (Yp 3) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := Yp_eq
  rw [h0, h1, h2, h3, cubic_id Ω Ω_sq, Qf_r, Cf_r]
  ring

theorem Yp_independent : LinearIndependent ℂ Yp := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : ∑ i, (∑ a, c a * Pm a i) • r i = 0 := by
    refine Eq.trans ?_ hc
    simp only [Yp, act, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
  have h := Fintype.linearIndependent_iff.mp r_independent _ hc'
  have := Pm_ker c h
  intro a
  rw [this]
  rfl

theorem Yp_mem (a : Fin 4) : Yp a ∈ riemannRochSpace poles := by
  show ∑ i, Pm a i • r i ∈ riemannRochSpace poles
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (r_mem i)

theorem Yp_zero_ne : Yp 0 ≠ 0 := Yp_independent.ne_zero 0

/-- `u = Y'₁/Y'₀`. -/
def u : L38 := Yp 1 / Yp 0

/-- `w = Y'₂/Y'₀`. -/
def w : L38 := Yp 2 / Yp 0

theorem Yp_one : Yp 1 = u * Yp 0 := by
  rw [u, div_mul_cancel₀ _ Yp_zero_ne]

theorem Yp_two : Yp 2 = w * Yp 0 := by
  rw [w, div_mul_cancel₀ _ Yp_zero_ne]

theorem Yp_three : Yp 3 = u * w * Yp 0 := by
  apply mul_left_cancel₀ Yp_zero_ne
  rw [Yp_quad, Yp_one, Yp_two]
  ring

/-! ### Completeness -/

/-- **Quadratic forms vanishing on the curve are multiples of the split quadric.** -/
theorem quad_on_Yp (q : Fin 4 × Fin 4 → ℂ) (h : quad q Yp = 0) :
    ∃ lam : ℂ, ∀ y0 y1 y2 y3 : ℂ, quad q ![y0, y1, y2, y3] = lam * (y0 * y3 - y1 * y2) := by
  rw [Yp, ← quad_subst] at h
  obtain ⟨lam, hlam⟩ := quad_complete r products_r_independent Qf_r _ h
  have gen : ∀ y : Fin 4 → ℂ, quad q y = lam / (4 * ω + 8) * (y 0 * y 3 - y 1 * y 2) := by
    intro y
    have h1 := hlam (xOf y)
    rw [quad_subst, act_xOf] at h1
    obtain ⟨a0, a1, a2, a3⟩ := act_Pm_complex (xOf y)
    have h2 := quad_id ω ω_sq (xOf y 0) (xOf y 1) (xOf y 2) (xOf y 3)
    rw [← a0, ← a1, ← a2, ← a3, act_xOf] at h2
    rw [h1, h2]
    have e := div_mul_cancel₀ lam four_omega_ne
    linear_combination (-(Qf (xOf y 0) (xOf y 1) (xOf y 2) (xOf y 3))) * e
  exact ⟨lam / (4 * ω + 8), fun y0 y1 y2 y3 ↦ gen ![y0, y1, y2, y3]⟩

/-- **Cubic forms vanishing on the curve agree on the quadric with multiples of the cubic.** -/
theorem cub_on_Yp (q : Fin 4 × Fin 4 × Fin 4 → ℂ) (h : cub q Yp = 0) :
    ∃ lam : ℂ, ∀ y0 y1 y2 y3 : ℂ, y0 * y3 = y1 * y2 →
      cub q ![y0, y1, y2, y3] = lam * Cp ω y0 y1 y2 y3 := by
  rw [Yp, ← cub_subst] at h
  obtain ⟨l0, l1, l2, l3, lam, hlam⟩ := cubic_complete r cubic_r_independent Qf_r Cf_r _ h
  have gen : ∀ y : Fin 4 → ℂ, y 0 * y 3 = y 1 * y 2 →
      cub q y = lam / 432 * Cp ω (y 0) (y 1) (y 2) (y 3) := by
    intro y hy
    have h1 := hlam (xOf y)
    rw [cub_subst, act_xOf] at h1
    obtain ⟨a0, a1, a2, a3⟩ := act_Pm_complex (xOf y)
    have h2 := quad_id ω ω_sq (xOf y 0) (xOf y 1) (xOf y 2) (xOf y 3)
    have h3 := cubic_id ω ω_sq (xOf y 0) (xOf y 1) (xOf y 2) (xOf y 3)
    rw [← a0, ← a1, ← a2, ← a3, act_xOf] at h2 h3
    have hQ : Qf (xOf y 0) (xOf y 1) (xOf y 2) (xOf y 3) = 0 := by
      have : (4 * ω + 8) * Qf (xOf y 0) (xOf y 1) (xOf y 2) (xOf y 3) = 0 := by
        rw [← h2]
        linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left four_omega_ne
    rw [hQ] at h1 h3
    rw [h1, h3]
    ring
  exact ⟨lam / 432, fun y0 y1 y2 y3 hy ↦ gen ![y0, y1, y2, y3] hy⟩

/-- **The monomials `uⁱwʲ`, `i, j ≤ 2`, are linearly independent.** -/
theorem indep22 : Indep22 u w := by
  intro c00 c01 c02 c10 c11 c12 c20 c21 c22 h
  obtain ⟨lam, hlam⟩ := quad_on_Yp (fun p ↦ mat22 c00 c01 c02 c10 c11 c12 c20 c21 c22 p.1 p.2) (by
    rw [quad_mat22, Yp_one, Yp_two, Yp_three]
    linear_combination (Yp 0 ^ 2) * h)
  have ev : ∀ y0 y1 y2 y3 : ℂ,
      c00 * y0 ^ 2 + c10 * (y0 * y1) + c01 * (y0 * y2) + c11 * (y0 * y3) + c20 * y1 ^ 2 +
        c21 * (y1 * y3) + c02 * y2 ^ 2 + c12 * (y2 * y3) + c22 * y3 ^ 2 =
      lam * (y0 * y3 - y1 * y2) := by
    intro y0 y1 y2 y3
    rw [← quad_mat22_complex]
    exact hlam y0 y1 y2 y3
  have h00 : c00 = 0 := by linear_combination ev 1 0 0 0
  have h20 : c20 = 0 := by linear_combination ev 0 1 0 0
  have h02 : c02 = 0 := by linear_combination ev 0 0 1 0
  have h22 : c22 = 0 := by linear_combination ev 0 0 0 1
  have h10 : c10 = 0 := by linear_combination ev 1 1 0 0 - ev 1 0 0 0 - ev 0 1 0 0
  have h01 : c01 = 0 := by linear_combination ev 1 0 1 0 - ev 1 0 0 0 - ev 0 0 1 0
  have h21 : c21 = 0 := by linear_combination ev 0 1 0 1 - ev 0 1 0 0 - ev 0 0 0 1
  have h12 : c12 = 0 := by linear_combination ev 0 0 1 1 - ev 0 0 1 0 - ev 0 0 0 1
  have hl : lam = 0 := by linear_combination ev 0 1 1 0 - ev 0 1 0 0 - ev 0 0 1 0
  have h11 : c11 = 0 := by linear_combination ev 1 0 0 1 - ev 1 0 0 0 - ev 0 0 0 1 + hl
  exact ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩

/-- **The curve** `F'(u, w) = 0`. -/
theorem curve : ev33 (fun i j ↦ ι (phi i j)) u w = 0 := by
  have h := Yp_cubic
  rw [Yp_one, Yp_two, Yp_three] at h
  have h' : ev33 (fun i j ↦ ι (phi i j)) u w * Yp 0 ^ 3 = 0 := by
    simp only [ev33, phi_00, phi_01, phi_02, phi_03, phi_10, phi_11, phi_12, phi_13, phi_20,
      phi_21, phi_22, phi_23, phi_30, phi_31, phi_32, phi_33, map_add, map_mul, map_neg,
      map_ofNat, map_one]
    simp only [Cp, Ω] at h
    linear_combination h
  exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero 3 Yp_zero_ne)

/-- **Every relation of bidegree `(3, 3)` is a multiple of `F'`.** -/
theorem complete33 : Complete33 phi u w := by
  intro ψ h
  obtain ⟨lam, hlam⟩ := cub_on_Yp (fun p ↦ ten33 ψ p.1 p.2.1 p.2.2) (by
    rw [cub_ten33, Yp_one, Yp_two, Yp_three]
    simp only [ev33] at h
    linear_combination (Yp 0 ^ 3) * h)
  refine ⟨lam, fun T W ↦ ?_⟩
  have e := hlam 1 T W (T * W) (by ring)
  rw [cub_ten33_complex, Cp_segre] at e
  rw [← e]
  simp only [evalF, coeffW]
  ring

/-! ### The function field is `ℂ(u, w)` -/

theorem lin_mem (K : IntermediateField ℂ L38) {x y : L38} (hx : x ∈ K) (hy : y ∈ K)
    (a b c d : ℂ) : ι a + ι b * x + ι c * y + ι d * (x * y) ∈ K :=
  add_mem (add_mem (add_mem (K.algebraMap_mem a) (mul_mem (K.algebraMap_mem b) hx))
    (mul_mem (K.algebraMap_mem c) hy)) (mul_mem (K.algebraMap_mem d) (mul_mem hx hy))

theorem twelve_ne : (12 : L38) ≠ 0 := by
  rw [← map_ofNat ι 12]
  exact (map_ne_zero ι).mpr (by norm_num)

theorem r_mem_adjoin (i : Fin 4) : r i ∈ ℂ⟮u, w⟯ := by
  have hu : u ∈ ℂ⟮u, w⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hw : w ∈ ℂ⟮u, w⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  obtain ⟨h0, h1, h2, h3⟩ := Yp_eq
  have e0 := XN0_Y Ω Ω_sq (r 0) (r 1) (r 2) (r 3)
  have e1 := XN1_Y Ω Ω_sq (r 0) (r 1) (r 2) (r 3)
  have e2 := XN2_Y Ω Ω_sq (r 0) (r 1) (r 2) (r 3)
  have e3 := XN3_Y Ω Ω_sq (r 0) (r 1) (r 2) (r 3)
  rw [← h0, ← h1, ← h2, ← h3, Yp_one, Yp_two, Yp_three] at e0 e1 e2 e3
  -- the inverse coordinates, as elements of `ℂ(u, w)`
  have m0 : XN0 Ω 1 u w (u * w) ∈ ℂ⟮u, w⟯ := by
    have : XN0 Ω 1 u w (u * w) =
        ι (2 * ω + 4) + ι ((-2) * ω) * u + ι (2 * ω + 10) * w + ι ((-2) * ω + (-2)) * (u * w) := by
      simp only [XN0, Ω, map_add, map_mul, map_neg, map_ofNat]
      ring
    rw [this]
    exact lin_mem _ hu hw _ _ _ _
  have m1 : XN1 Ω 1 u w (u * w) ∈ ℂ⟮u, w⟯ := by
    have : XN1 Ω 1 u w (u * w) =
        ι (5 * ω + 1) + ι (-ω - 1) * u + ι (5 * ω + 7) * w + ι (-ω - 3) * (u * w) := by
      simp only [XN1, Ω, map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]
      ring
    rw [this]
    exact lin_mem _ hu hw _ _ _ _
  have m2 : XN2 Ω 1 u w (u * w) ∈ ℂ⟮u, w⟯ := by
    have : XN2 Ω 1 u w (u * w) = ι 0 + ι 0 * u + ι (3 * ω + 9) * w + ι (ω - 1) * (u * w) := by
      simp only [XN2, Ω, map_add, map_sub, map_mul, map_ofNat, map_one, map_zero]
      ring
    rw [this]
    exact lin_mem _ hu hw _ _ _ _
  have m3 : XN3 Ω 1 u w (u * w) ∈ ℂ⟮u, w⟯ := by
    have : XN3 Ω 1 u w (u * w) = ι (-ω + 4) + ι ω * u + ι ((-4) * ω - 2) * w + ι 2 * (u * w) := by
      simp only [XN3, Ω, map_add, map_sub, map_mul, map_neg, map_ofNat]
      ring
    rw [this]
    exact lin_mem _ hu hw _ _ _ _
  have f0 : Yp 0 * XN0 Ω 1 u w (u * w) = 12 * r 0 := by
    rw [← e0]; simp only [XN0]; ring
  have f1 : Yp 0 * XN1 Ω 1 u w (u * w) = 12 * r 1 := by
    rw [← e1]; simp only [XN1]; ring
  have f2 : Yp 0 * XN2 Ω 1 u w (u * w) = 12 * r 2 := by
    rw [← e2]; simp only [XN2]; ring
  have f3 : Yp 0 * XN3 Ω 1 u w (u * w) = 12 * r 3 := by
    rw [← e3]; simp only [XN3]; ring
  rw [r_three, mul_one] at f3
  have hX3 : XN3 Ω 1 u w (u * w) ≠ 0 := by
    intro h
    rw [h, mul_zero] at f3
    exact twelve_ne f3.symm
  have key (j : Fin 4) (X : L38) (hX : X ∈ ℂ⟮u, w⟯) (f : Yp 0 * X = 12 * r j) :
      r j ∈ ℂ⟮u, w⟯ := by
    have : r j = X / XN3 Ω 1 u w (u * w) := by
      rw [eq_div_iff hX3]
      apply mul_left_cancel₀ twelve_ne
      linear_combination X * f3 - XN3 Ω 1 u w (u * w) * f
    rw [this]
    exact div_mem hX m3
  fin_cases i
  · exact key 0 _ m0 f0
  · exact key 1 _ m1 f1
  · exact key 2 _ m2 f2
  · exact key 3 _ m3 (by rw [r_three, mul_one]; exact f3)

/-- **`ℂ(u, w)` is the whole function field.** -/
theorem adjoin_eq_top : ℂ⟮u, w⟯ = ⊤ :=
  eq_top_of_coords MeromorphicFunction.isFunctionField poles_nonneg poles_degree r r_mem pairs
    products_r_independent _ r_mem_adjoin

end

end Paper60.OpusBases.X38

#print axioms Paper60.OpusBases.X38.indep22
#print axioms Paper60.OpusBases.X38.complete33
#print axioms Paper60.OpusBases.X38.curve
#print axioms Paper60.OpusBases.X38.adjoin_eq_top
#print axioms Paper60.OpusBases.X38.Yp_independent
#print axioms Paper60.OpusBases.X38.genus_field
#print axioms Paper60.OpusBases.X38.finite_field
