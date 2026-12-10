import Paper60.IndependentWork.SmallX1Models.Result
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Stage `X13BranchStabilizer` (parent P12)

`result`: over every algebraically closed field of characteristic zero, the Möbius
transformations of `ℙ¹` preserving the six branch points (roots of
`f₁₃ = x⁶ - 2x⁵ + x⁴ - 2x³ + 6x² - 4x + 1`, `SmallX1Models.f13`) form a set of exactly 6 maps.

Method: in the coordinate `u` with `x = ((1-s)u - (1+s))/(2u - 2)`, `s² = -3`, the sextic becomes
`32 (α u⁶ - 44 u³ + γ)` with `α = -5-3s`, `γ = -5+3s` (`F13_diag`). The quartic covariant
`(F,F)₄` of `α u⁶ + β u³v³ + γ v⁶` is `2592 (50αγ + β²) u²v²` (`covariant_one_zero`,
`covariant_zero_one`), and `50αγ + β² = 4536 ≠ 0`. Hence any stabilizing Möbius map fixes
`{0, ∞}` (`diag_or_antidiag`) and is `u ↦ ζʲu` or `u ↦ κζʲ/u` with `κ³ = γ/α` (`mob_cover`).
The six maps are distinct (`mob_injective`). This is the group `S₃`; the rotations are
`x ↦ 1/(1-x)` and its powers. `model_lift_diag` and `model_lift_anti` lift them to `y² = F₁₃`.
This is a statement about the published model. It is not compared with the modular curve here.
-/

namespace Paper60.IndependentWork.X13BranchStabilizer

open Polynomial
open Paper60.IndependentWork.SmallX1Models (f13)

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! ## Part 1. Pure algebra: the diagonalising coordinate and the quartic covariant -/

section Algebra

variable {K : Type*} [Field K]

/-- Homogenised `f₁₃`: `F₁₃(x, z) = z⁶ f₁₃(x/z)`. -/
def F13 (x z : K) : K :=
  x ^ 6 - 2 * x ^ 5 * z + x ^ 4 * z ^ 2 - 2 * x ^ 3 * z ^ 3 + 6 * x ^ 2 * z ^ 4 - 4 * x * z ^ 5 +
    z ^ 6

theorem F13_div (x z : K) (hz : z ≠ 0) : F13 x z = z ^ 6 * f13 (x / z) := by
  unfold F13 f13; field_simp

/-- The sextic `A x⁶ + B x³ z³ + C z⁶` (diagonal coordinates). -/
def Fd (A B C x z : K) : K := A * x ^ 6 + B * x ^ 3 * z ^ 3 + C * z ^ 6

/-- Coefficients `g₀,…,g₆` of `Fd(a x + b z, c x + d z) = ∑ gₖ x^{6-k} z^k`. -/
def gc (A B C a b c d : K) : Fin 7 → K
  | 0 => A * a ^ 6 + B * (a ^ 3 * c ^ 3) + C * c ^ 6
  | 1 => A * (6 * a ^ 5 * b) + B * (3 * a ^ 2 * b * c ^ 3 + 3 * a ^ 3 * c ^ 2 * d) +
      C * (6 * c ^ 5 * d)
  | 2 => A * (15 * a ^ 4 * b ^ 2) +
      B * (3 * a * b ^ 2 * c ^ 3 + 9 * a ^ 2 * b * c ^ 2 * d + 3 * a ^ 3 * c * d ^ 2) +
      C * (15 * c ^ 4 * d ^ 2)
  | 3 => A * (20 * a ^ 3 * b ^ 3) +
      B * (b ^ 3 * c ^ 3 + 9 * a * b ^ 2 * c ^ 2 * d + 9 * a ^ 2 * b * c * d ^ 2 + a ^ 3 * d ^ 3) +
      C * (20 * c ^ 3 * d ^ 3)
  | 4 => A * (15 * a ^ 2 * b ^ 4) +
      B * (3 * b ^ 3 * c ^ 2 * d + 9 * a * b ^ 2 * c * d ^ 2 + 3 * a ^ 2 * b * d ^ 3) +
      C * (15 * c ^ 2 * d ^ 4)
  | 5 => A * (6 * a * b ^ 5) + B * (3 * b ^ 3 * c * d ^ 2 + 3 * a * b ^ 2 * d ^ 3) +
      C * (6 * c * d ^ 5)
  | 6 => A * b ^ 6 + B * (b ^ 3 * d ^ 3) + C * d ^ 6

theorem Fd_subst (A B C a b c d x z : K) :
    Fd A B C (a * x + b * z) (c * x + d * z) =
      gc A B C a b c d 0 * x ^ 6 + gc A B C a b c d 1 * x ^ 5 * z +
      gc A B C a b c d 2 * x ^ 4 * z ^ 2 + gc A B C a b c d 3 * x ^ 3 * z ^ 3 +
      gc A B C a b c d 4 * x ^ 2 * z ^ 4 + gc A B C a b c d 5 * x * z ^ 5 +
      gc A B C a b c d 6 * z ^ 6 := by
  simp only [Fd, gc]; ring

/-- **Quartic covariant `(F,F)₄` at `(1,0)`.** For a sextic with coefficients `gₖ`, the value of
`t₀t₄ - 4t₁t₃ + 3t₂²` (fourth partial derivatives) at `(1,0)` is `864 (10 g₀g₄ - 5 g₁g₃ + 2 g₂²)`.
For the transformed sextic it equals `det⁴` times the covariant of `Fd`, which is
`2592 (50AC + B²) x² z²`, evaluated at `(a, c)`. -/
theorem covariant_one_zero (A B C a b c d : K) :
    10 * gc A B C a b c d 0 * gc A B C a b c d 4 - 5 * gc A B C a b c d 1 * gc A B C a b c d 3 +
      2 * gc A B C a b c d 2 ^ 2 =
        3 * (a * d - b * c) ^ 4 * (50 * A * C + B ^ 2) * a ^ 2 * c ^ 2 := by
  simp only [gc]; ring

theorem covariant_zero_one (A B C a b c d : K) :
    10 * gc A B C a b c d 2 * gc A B C a b c d 6 - 5 * gc A B C a b c d 3 * gc A B C a b c d 5 +
      2 * gc A B C a b c d 4 ^ 2 =
        3 * (a * d - b * c) ^ 4 * (50 * A * C + B ^ 2) * b ^ 2 * d ^ 2 := by
  simp only [gc]; ring

/-- Diagonalising coordinates. With `s² = -3`, `x = (1-s)u - (1+s)v`, `z = 2u - 2v` sends the
fixed points `u = 0, ∞` of `u ↦ ζu` to the fixed points of `x ↦ 1/(1-x)`. -/
theorem F13_diag (s u v : K) (hs : s ^ 2 = -3) :
    F13 ((1 - s) * u - (1 + s) * v) (2 * u - 2 * v) =
      32 * Fd (-5 - 3 * s) (-44) (-5 + 3 * s) u v := by
  have h3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  have h4 : s ^ 4 = 9 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]; norm_num
  have h5 : s ^ 5 = 9 * s := by rw [pow_succ, h4]
  have h6 : s ^ 6 = -27 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs]; norm_num
  simp only [F13, Fd]
  ring_nf
  rw [hs, h3, h4, h5, h6]
  ring

end Algebra

/-! ## Part 2. A Möbius map preserving the roots of `α u⁶ + β u³ + γ` is diagonal or antidiagonal -/

section Classification

variable {K : Type*} [Field K]

/-- `fdPoly α β γ = α X⁶ + β X³ + γ`. -/
noncomputable def fdPoly (α β γ : K) : K[X] := C α * X ^ 6 + C β * X ^ 3 + C γ

theorem eval_fdPoly (α β γ u : K) : (fdPoly α β γ).eval u = Fd α β γ u 1 := by
  simp [fdPoly, Fd]

theorem derivative_fdPoly (α β γ : K) :
    derivative (fdPoly α β γ) = C α * C 6 * X ^ 5 + C β * C 3 * X ^ 2 := by
  simp only [fdPoly, derivative_add, derivative_mul, derivative_C, derivative_X_pow, zero_mul,
    zero_add, add_zero, Nat.cast_ofNat, Nat.reduceSub]
  ring

/-- Explicit Bézout certificate: `fdPoly` is separable if `γ ≠ 0` and `β² - 4αγ ≠ 0`. -/
theorem fdPoly_separable [CharZero K] {α β γ : K} (hγ : γ ≠ 0) (hD : β ^ 2 - 4 * α * γ ≠ 0) :
    (fdPoly α β γ).Separable := by
  have key : (9 * (C β ^ 2 - 4 * C α * C γ) - 36 * C α ^ 2 * X ^ 6) * fdPoly α β γ +
      (-3 * (C β ^ 2 - 4 * C α * C γ) * X + C α * X ^ 2 * derivative (fdPoly α β γ)) *
        derivative (fdPoly α β γ) = C (9 * γ * (β ^ 2 - 4 * α * γ)) := by
    rw [derivative_fdPoly]; simp only [fdPoly, map_mul, map_sub, map_pow, map_ofNat]; ring
  have hk : (9 * γ * (β ^ 2 - 4 * α * γ)) ≠ 0 := by
    have : (9 : K) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero this hγ) hD
  refine ⟨C (9 * γ * (β ^ 2 - 4 * α * γ))⁻¹ *
      (9 * (C β ^ 2 - 4 * C α * C γ) - 36 * C α ^ 2 * X ^ 6),
    C (9 * γ * (β ^ 2 - 4 * α * γ))⁻¹ *
      (-3 * (C β ^ 2 - 4 * C α * C γ) * X + C α * X ^ 2 * derivative (fdPoly α β γ)), ?_⟩
  have hC : C (9 * γ * (β ^ 2 - 4 * α * γ))⁻¹ * C (9 * γ * (β ^ 2 - 4 * α * γ)) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hk, C_1]
  linear_combination C (9 * γ * (β ^ 2 - 4 * α * γ))⁻¹ * key + hC

theorem natDegree_fdPoly {α β γ : K} (hα : α ≠ 0) : (fdPoly α β γ).natDegree = 6 := by
  unfold fdPoly; compute_degree!

/-- **Coefficient extraction.** If `Fd(aρ+b, cρ+d) = 0` at every root `ρ` of `α u⁶ + β u³ + γ`,
then the substituted sextic is `λ · Fd` with `λ = g₀/α`. -/
theorem coeff_eqs [IsAlgClosed K] [CharZero K] {α β γ a b c d : K} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hD : β ^ 2 - 4 * α * γ ≠ 0)
    (h : ∀ ρ, Fd α β γ ρ 1 = 0 → Fd α β γ (a * ρ + b) (c * ρ + d) = 0) :
    gc α β γ a b c d 1 = 0 ∧ gc α β γ a b c d 2 = 0 ∧
      gc α β γ a b c d 3 = gc α β γ a b c d 0 / α * β ∧ gc α β γ a b c d 4 = 0 ∧
      gc α β γ a b c d 5 = 0 ∧ gc α β γ a b c d 6 = gc α β γ a b c d 0 / α * γ := by
  classical
  set g := gc α β γ a b c d with hg
  set l := g 0 / α with hl
  have hlα : l * α = g 0 := div_mul_cancel₀ _ hα
  set e3 := g 3 - l * β with he3
  set e6 := g 6 - l * γ with he6
  let E : K[X] := C (g 1) * X ^ 5 + C (g 2) * X ^ 4 + C e3 * X ^ 3 + C (g 4) * X ^ 2 +
    C (g 5) * X + C e6
  have hEdeg : E.natDegree ≤ 5 := by simp only [E]; compute_degree
  have hsep := fdPoly_separable (α := α) hγ hD
  have hcard : (fdPoly α β γ).roots.toFinset.card = 6 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      natDegree_fdPoly hα]
  have hne : fdPoly α β γ ≠ 0 := by
    intro h0; have := natDegree_fdPoly (β := β) (γ := γ) hα; rw [h0] at this; simp at this
  have hE : E = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' E (fdPoly α β γ).roots.toFinset ?_
      (by omega)
    intro ρ hρ
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_fdPoly] at hρ
    have h1 := h ρ hρ
    have h2 := Fd_subst α β γ a b c d ρ 1
    simp only [mul_one, one_pow] at h2
    rw [h1] at h2
    simp only [Fd, one_pow, mul_one] at hρ
    simp only [E, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination -h2 - l * hρ + ρ ^ 6 * hlα
  have c5 := congrArg (fun p : K[X] => p.coeff 5) hE
  have c4 := congrArg (fun p : K[X] => p.coeff 4) hE
  have c3 := congrArg (fun p : K[X] => p.coeff 3) hE
  have c2 := congrArg (fun p : K[X] => p.coeff 2) hE
  have c1 := congrArg (fun p : K[X] => p.coeff 1) hE
  have c0 := congrArg (fun p : K[X] => p.coeff 0) hE
  simp [E, coeff_X, coeff_C, coeff_X_pow] at c5 c4 c3 c2 c1 c0
  refine ⟨c5, c4, ?_, c2, c1, ?_⟩
  · linear_combination c3 - he3
  · linear_combination c0 - he6

/-- **Classification in diagonal coordinates.** -/
theorem diag_or_antidiag [IsAlgClosed K] [CharZero K] {α β γ a b c d : K} (hα : α ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hD : β ^ 2 - 4 * α * γ ≠ 0) (hI : 50 * α * γ + β ^ 2 ≠ 0)
    (hdet : a * d - b * c ≠ 0)
    (h : ∀ ρ, Fd α β γ ρ 1 = 0 → Fd α β γ (a * ρ + b) (c * ρ + d) = 0) :
    (b = 0 ∧ c = 0 ∧ a ^ 3 = d ^ 3) ∨ (a = 0 ∧ d = 0 ∧ α * b ^ 3 = γ * c ^ 3) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := coeff_eqs hα hγ hD h
  have k1 := covariant_one_zero α β γ a b c d
  have k2 := covariant_zero_one α β γ a b c d
  rw [e1, e2, e4] at k1
  rw [e2, e4, e5] at k2
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hac : a * c = 0 := by
    have : 3 * (a * d - b * c) ^ 4 * (50 * α * γ + β ^ 2) * (a * c) ^ 2 = 0 := by
      linear_combination -k1
    simpa [h3, hdet, hI] using this
  have hbd : b * d = 0 := by
    have : 3 * (a * d - b * c) ^ 4 * (50 * α * γ + β ^ 2) * (b * d) ^ 2 = 0 := by
      linear_combination -k2
    simpa [h3, hdet, hI] using this
  rcases mul_eq_zero.mp hac with ha | hc
  · subst ha
    have hb : b ≠ 0 := by rintro rfl; simp at hdet
    have hc : c ≠ 0 := by rintro rfl; simp at hdet
    have hd : d = 0 := by simpa [hb] using hbd
    subst hd
    right
    refine ⟨rfl, rfl, ?_⟩
    have hl : gc α β γ 0 b c 0 0 / α * α = gc α β γ 0 b c 0 0 := div_mul_cancel₀ _ hα
    simp only [gc] at e3 hl
    have : c ^ 3 * (β * (α * b ^ 3 - γ * c ^ 3)) = 0 := by
      linear_combination α * e3 + β * hl
    simpa [hc, hβ, sub_eq_zero] using this
  · subst hc
    have ha : a ≠ 0 := by rintro rfl; simp at hdet
    have hd : d ≠ 0 := by rintro rfl; simp at hdet
    have hb : b = 0 := by simpa [hd] using hbd
    subst hb
    left
    refine ⟨rfl, rfl, ?_⟩
    have hl : gc α β γ a 0 0 d 0 / α * α = gc α β γ a 0 0 d 0 := div_mul_cancel₀ _ hα
    simp only [gc] at e3 hl
    have : α * (a ^ 3 * (β * (d ^ 3 - a ^ 3))) = 0 := by
      linear_combination α * e3 + β * hl
    have := (by simpa [hα, ha, hβ, sub_eq_zero] using this : d ^ 3 = a ^ 3)
    exact this.symm

end Classification

/-! ## Part 3. The action on `ℙ¹(K) = OnePoint K` -/

section Projective

open OnePoint
open scoped Pointwise

variable {K : Type*} [Field K] [DecidableEq K]

/-- Points of `ℙ¹(K)` that are affine zeros of `P`. -/
def zeroSet (P : K → Prop) : Set (OnePoint K) := {p | ∃ x : K, p = (x : OnePoint K) ∧ P x}

@[simp] theorem coe_mem_zeroSet {P : K → Prop} {x : K} : (x : OnePoint K) ∈ zeroSet P ↔ P x := by
  simp [zeroSet]

@[simp] theorem infty_not_mem_zeroSet {P : K → Prop} : (∞ : OnePoint K) ∉ zeroSet P := by
  simp [zeroSet]

/-- **The six branch points** of `y² = f₁₃(x)` in `ℙ¹(K)`: the affine roots of `f₁₃`. Since
`deg f₁₃ = 6` is even, `∞` is not a branch point. -/
def branchPoints (K : Type*) [Field K] : Set (OnePoint K) := zeroSet (fun x : K => f13 x = 0)

/-- The branch points in the diagonal coordinate `u`: roots of `α u⁶ + β u³ + γ`. -/
def branchPointsDiag (α β γ : K) : Set (OnePoint K) := zeroSet (fun u : K => Fd α β γ u 1 = 0)

/-- **The geometric projective stabilizer**: Möbius transformations of `ℙ¹(K)` (maps induced by
`GL₂(K)`) preserving the set of six branch points. Working with the induced maps identifies
elements of `GL₂(K)` that differ by a scalar, so this is the stabilizer in `PGL₂(K)`. -/
def projStab (K : Type*) [Field K] [DecidableEq K] : Set (OnePoint K → OnePoint K) :=
  {φ | ∃ g : GL (Fin 2) K, g • branchPoints K = branchPoints K ∧ φ = fun p => g • p}

/-- A `GL₂` element from its entries. -/
def mk2 (a b c d : K) (h : a * d - b * c ≠ 0) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [Matrix.det_fin_two_of])

section mk2
variable {a b c d : K} {h : a * d - b * c ≠ 0}
@[simp] theorem mk2_00 : (mk2 a b c d h) 0 0 = a := rfl
@[simp] theorem mk2_01 : (mk2 a b c d h) 0 1 = b := rfl
@[simp] theorem mk2_10 : (mk2 a b c d h) 1 0 = c := rfl
@[simp] theorem mk2_11 : (mk2 a b c d h) 1 1 = d := rfl
end mk2

theorem det_ne_zero' (g : GL (Fin 2) K) : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
  have := g.det_ne_zero
  rwa [Matrix.det_fin_two] at this

theorem Fd_div (α β γ x z : K) (hz : z ≠ 0) : Fd α β γ x z = z ^ 6 * Fd α β γ (x / z) 1 := by
  unfold Fd; field_simp

/-- If `g` maps the diagonal branch set into itself, the substituted sextic vanishes at every root. -/
theorem root_condition {α β γ : K} (g : GL (Fin 2) K)
    (hg : g • branchPointsDiag α β γ ⊆ branchPointsDiag α β γ) (ρ : K) (hρ : Fd α β γ ρ 1 = 0) :
    Fd α β γ (g 0 0 * ρ + g 0 1) (g 1 0 * ρ + g 1 1) = 0 := by
  have hm : g • (ρ : OnePoint K) ∈ branchPointsDiag α β γ :=
    hg (Set.smul_mem_smul_set (by simpa [branchPointsDiag] using hρ))
  rw [smul_some_eq_ite] at hm
  split_ifs at hm with hcd
  · simp [branchPointsDiag] at hm
  · simp only [branchPointsDiag, coe_mem_zeroSet] at hm
    rw [Fd_div _ _ _ _ _ hcd, hm, mul_zero]

theorem act_diag (g : GL (Fin 2) K) (hb : g 0 1 = 0) (hc : g 1 0 = 0) (hd : g 1 1 ≠ 0) (p : OnePoint K) :
    g • p = mk2 (g 0 0 / g 1 1) 0 0 1 (by
      have := det_ne_zero' g; rw [hb, hc] at this; simp only [mul_zero, sub_zero, mul_one]
      exact div_ne_zero (left_ne_zero_of_mul (by simpa using this)) hd) • p := by
  induction p using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite, hc]
  | coe x =>
    rw [smul_some_eq_ite, smul_some_eq_ite]
    simp [hb, hc, hd]
    field_simp

theorem act_anti (g : GL (Fin 2) K) (ha : g 0 0 = 0) (hd : g 1 1 = 0) (hc : g 1 0 ≠ 0) (p : OnePoint K) :
    g • p = mk2 0 (g 0 1 / g 1 0) 1 0 (by
      have := det_ne_zero' g; rw [ha, hd] at this
      simp only [zero_mul, zero_sub, neg_ne_zero, mul_one, mul_zero] at this ⊢
      exact div_ne_zero (left_ne_zero_of_mul this) hc) • p := by
  induction p using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite, ha, hc]
  | coe x =>
    rw [smul_some_eq_ite, smul_some_eq_ite]
    by_cases hx : x = 0
    · simp [ha, hd, hc, hx]
    · simp [ha, hd, hc, hx]
      field_simp

theorem diag_mem_iff {α β γ r : K} (hr : r ^ 3 = 1) (p : OnePoint K) :
    p ∈ branchPointsDiag α β γ ↔ mk2 r 0 0 1 (by
      simp only [mul_one, mul_zero, sub_zero]; rintro rfl; simp at hr) • p ∈
        branchPointsDiag α β γ := by
  induction p using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite, branchPointsDiag]
  | coe u =>
    rw [smul_some_eq_ite]
    simp only [branchPointsDiag, mk2_00, mk2_01, mk2_10, mk2_11, zero_mul, zero_add, one_ne_zero,
      if_false, add_zero, div_one, coe_mem_zeroSet]
    have : Fd α β γ (r * u) 1 = Fd α β γ u 1 := by
      simp only [Fd]
      linear_combination (α * u ^ 6 * (r ^ 3 + 1) + β * u ^ 3) * hr
    rw [this]

theorem anti_mem_iff {α β γ t : K} (hα : α ≠ 0) (hγ : γ ≠ 0) (ht : α * t ^ 3 = γ)
    (p : OnePoint K) :
    p ∈ branchPointsDiag α β γ ↔ mk2 0 t 1 0 (by
      simp only [mul_one, mul_zero, zero_sub, neg_ne_zero]; rintro rfl; simp at ht
      exact hγ ht.symm) • p ∈ branchPointsDiag α β γ := by
  induction p using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite, branchPointsDiag, Fd, hγ]
  | coe u =>
    rw [smul_some_eq_ite]
    by_cases hu : u = 0
    · simp [hu, branchPointsDiag, Fd, hγ]
    · simp only [branchPointsDiag, mk2_00, mk2_01, mk2_10, mk2_11, one_mul, add_zero, zero_mul,
        zero_add, hu, if_false, coe_mem_zeroSet]
      have key : u ^ 6 * α * Fd α β γ (t / u) 1 = γ * Fd α β γ u 1 := by
        simp only [Fd, div_pow]
        field_simp
        linear_combination (α * t ^ 3 + γ + β * u ^ 3) * ht
      constructor
      · intro h0
        have : u ^ 6 * α * Fd α β γ (t / u) 1 = 0 := by rw [key, h0, mul_zero]
        simpa [hu, hα] using this
      · intro h0
        have : γ * Fd α β γ u 1 = 0 := by rw [← key, h0, mul_zero]
        simpa [hγ] using this

theorem smul_eq_of_mem_iff {S : Set (OnePoint K)} (M : GL (Fin 2) K)
    (hM : ∀ p, p ∈ S ↔ M • p ∈ S) : M • S = S := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, hM, smul_inv_smul]

theorem mk2_eq {a b c d a' b' c' d' : K} {h : a * d - b * c ≠ 0} {h' : a' * d' - b' * c' ≠ 0}
    (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') : mk2 a b c d h = mk2 a' b' c' d' h' := by
  subst h1 h2 h3 h4; rfl

end Projective

/-! ## Part 4. The explicit coordinate change and the six elements -/

section Assembly

open OnePoint
open scoped Pointwise

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- `α = -5 - 3s` -/
def αs (s : K) : K := -5 - 3 * s
/-- `γ = -5 + 3s` -/
def γs (s : K) : K := -5 + 3 * s

variable {s : K}

theorem αs_ne (hs : s ^ 2 = -3) : αs s ≠ 0 := by
  intro h
  have : (52 : K) = 0 := by unfold αs at h; linear_combination (-5 + 3 * s) * h + 9 * hs
  norm_num at this

theorem γs_ne (hs : s ^ 2 = -3) : γs s ≠ 0 := by
  intro h
  have : (52 : K) = 0 := by unfold γs at h; linear_combination (-5 - 3 * s) * h + 9 * hs
  norm_num at this

theorem s_ne (hs : s ^ 2 = -3) : s ≠ 0 := by
  rintro rfl; norm_num at hs

theorem disc_ne (hs : s ^ 2 = -3) : (-44 : K) ^ 2 - 4 * αs s * γs s ≠ 0 := by
  have : (-44 : K) ^ 2 - 4 * αs s * γs s = 1728 := by unfold αs γs; linear_combination 36 * hs
  rw [this]; norm_num

theorem inv_ne (hs : s ^ 2 = -3) : 50 * αs s * γs s + (-44 : K) ^ 2 ≠ 0 := by
  have : 50 * αs s * γs s + (-44 : K) ^ 2 = 4536 := by
    unfold αs γs; linear_combination -450 * hs
  rw [this]; norm_num

/-- The diagonalising Möbius map `u ↦ ((1-s)u - (1+s))/(2u - 2)`; it sends `0, ∞` to the two
fixed points `(1 ± s)/2` of `x ↦ 1/(1-x)`. -/
def P0 (s : K) (hs : s ^ 2 = -3) : GL (Fin 2) K :=
  mk2 (1 - s) (-(1 + s)) 2 (-2) (by
    have h4 : (1 - s) * -2 - -(1 + s) * 2 = 4 * s := by ring
    rw [h4]; exact mul_ne_zero (by norm_num) (s_ne hs))

theorem P0_mem_iff (hs : s ^ 2 = -3) (p : OnePoint K) :
    p ∈ branchPointsDiag (αs s) (-44) (γs s) ↔ P0 s hs • p ∈ branchPoints K := by
  induction p using OnePoint.rec with
  | infty =>
    simp only [infty_not_mem_zeroSet, branchPointsDiag, false_iff]
    rw [smul_infty_eq_ite]
    simp only [P0, mk2_10, mk2_00, two_ne_zero, ite_false, branchPoints, coe_mem_zeroSet]
    intro h0
    have h1 := F13_diag s 1 0 hs
    rw [F13_div _ _ (by norm_num : (2 : K) * 1 - 2 * 0 ≠ 0)] at h1
    simp only [mul_one, mul_zero, sub_zero] at h1
    rw [h0] at h1
    simp only [Fd] at h1
    exact αs_ne hs (by unfold αs; linear_combination -h1 / 32)
  | coe u =>
    rw [smul_some_eq_ite]
    simp only [P0, mk2_00, mk2_01, mk2_10, mk2_11, branchPointsDiag, coe_mem_zeroSet]
    by_cases hu : 2 * u + -2 = 0
    · simp only [hu, ↓reduceIte]
      have hu1 : u = 1 := by linear_combination hu / 2
      subst hu1
      simp only [infty_not_mem_zeroSet, branchPoints, iff_false]
      intro h
      have : (-54 : K) = 0 := by simp only [Fd, αs, γs] at h; linear_combination h
      norm_num at this
    · simp only [hu, ↓reduceIte, branchPoints, coe_mem_zeroSet]
      have h1 : F13 ((1 - s) * u - (1 + s) * 1) (2 * u - 2 * 1) =
          32 * Fd (αs s) (-44) (γs s) u 1 := F13_diag s u 1 hs
      rw [F13_div _ _ (by intro h; apply hu; linear_combination h)] at h1
      have e1 : (1 - s) * u - (1 + s) * 1 = (1 - s) * u + -(1 + s) := by ring
      have e2 : 2 * u - 2 * 1 = 2 * u + -2 := by ring
      rw [e1, e2] at h1
      have hz : (2 * u + -2) ^ 6 ≠ 0 := pow_ne_zero _ hu
      constructor
      · intro h0
        rw [h0, mul_zero] at h1
        have : f13 (((1 - s) * u + -(1 + s)) / (2 * u + -2)) * (2 * u + -2) ^ 6 = 0 := by
          linear_combination h1
        simpa [hz] using this
      · intro h0
        rw [h0, mul_zero] at h1
        have : (32 : K) * Fd (αs s) (-44) (γs s) u 1 = 0 := by linear_combination -h1
        simpa using this

theorem branchPoints_eq (hs : s ^ 2 = -3) :
    branchPoints K = P0 s hs • branchPointsDiag (αs s) (-44) (γs s) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, P0_mem_iff hs, smul_inv_smul]

/-- The primitive cube root of unity `ζ = (-1 + s)/2`. -/
def ζs (s : K) : K := (-1 + s) / 2

theorem ζs_rel (hs : s ^ 2 = -3) : ζs s ^ 2 + ζs s + 1 = 0 := by
  unfold ζs; linear_combination hs / 4

theorem ζs_cube (hs : s ^ 2 = -3) : ζs s ^ 3 = 1 := by
  linear_combination (ζs s - 1) * ζs_rel hs

theorem ζs_ne_zero (hs : s ^ 2 = -3) : ζs s ≠ 0 := by
  intro h; have := ζs_rel hs; rw [h] at this; norm_num at this

/-- Cube roots: if `r³ = w³` then `r ∈ {w, wζ, wζ²}`. -/
theorem cube_eq (hs : s ^ 2 = -3) {r w : K} (h : r ^ 3 = w ^ 3) :
    ∃ j : Fin 3, r = w * ζs s ^ (j : ℕ) := by
  have hz := ζs_rel hs
  have : (r - w) * (r - w * ζs s) * (r - w * ζs s ^ 2) = 0 := by
    linear_combination h + (-r ^ 2 * w + r * w ^ 2 * ζs s - w ^ 3 * (ζs s - 1)) * hz
  rcases mul_eq_zero.mp this with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact ⟨0, by simp; linear_combination h1⟩
    · exact ⟨1, by simp; linear_combination h2⟩
  · exact ⟨2, by simp; linear_combination h3⟩

/-- The six elements in the diagonal coordinate: `u ↦ ζʲ u` and `u ↦ κ ζʲ / u`. -/
def uMob (ζ κ : K) (hζ : ζ ≠ 0) (hκ : κ ≠ 0) : Bool × Fin 3 → GL (Fin 2) K
  | (false, j) => mk2 (ζ ^ (j : ℕ)) 0 0 1 (by
      simp only [mul_one, mul_zero, sub_zero]; exact pow_ne_zero _ hζ)
  | (true, j) => mk2 0 (κ * ζ ^ (j : ℕ)) 1 0 (by
      simp only [mul_zero, zero_sub, mul_one, neg_ne_zero]; exact mul_ne_zero hκ (pow_ne_zero _ hζ))

/-- The six Möbius maps of `ℙ¹(K)` in the original coordinate `x`. -/
def mob (hs : s ^ 2 = -3) (κ : K) (hκ : κ ≠ 0) (i : Bool × Fin 3) : OnePoint K → OnePoint K :=
  fun p => (P0 s hs * uMob (ζs s) κ (ζs_ne_zero hs) hκ i * (P0 s hs)⁻¹) • p

theorem uMob_stab (hs : s ^ 2 = -3) {κ : K} (hκ : κ ≠ 0) (hκ3 : κ ^ 3 = γs s / αs s)
    (i : Bool × Fin 3) :
    uMob (ζs s) κ (ζs_ne_zero hs) hκ i • branchPointsDiag (αs s) (-44) (γs s) =
      branchPointsDiag (αs s) (-44) (γs s) := by
  apply smul_eq_of_mem_iff
  obtain ⟨b, j⟩ := i
  cases b
  · refine diag_mem_iff ?_
    rw [← pow_mul, mul_comm, pow_mul, ζs_cube hs, one_pow]
  · refine anti_mem_iff (αs_ne hs) (γs_ne hs) ?_
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ), pow_mul, ζs_cube hs, one_pow, mul_one, hκ3]
    field_simp [αs_ne hs]

theorem mob_mem (hs : s ^ 2 = -3) {κ : K} (hκ : κ ≠ 0) (hκ3 : κ ^ 3 = γs s / αs s)
    (i : Bool × Fin 3) : mob hs κ hκ i ∈ projStab K := by
  refine ⟨_, ?_, rfl⟩
  rw [branchPoints_eq hs, mul_smul, mul_smul, inv_smul_smul, uMob_stab hs hκ hκ3]

theorem mob_cover [IsAlgClosed K] (hs : s ^ 2 = -3) {κ : K} (hκ : κ ≠ 0)
    (hκ3 : κ ^ 3 = γs s / αs s) {φ : OnePoint K → OnePoint K} (hφ : φ ∈ projStab K) :
    ∃ i, φ = mob hs κ hκ i := by
  obtain ⟨g, hg, rfl⟩ := hφ
  obtain ⟨g', rfl⟩ : ∃ g', g = P0 s hs * g' * (P0 s hs)⁻¹ :=
    ⟨(P0 s hs)⁻¹ * g * P0 s hs, by group⟩
  have hB' : (P0 s hs)⁻¹ • branchPoints K = branchPointsDiag (αs s) (-44) (γs s) := by
    rw [branchPoints_eq hs, inv_smul_smul]
  have hg' : g' • branchPointsDiag (αs s) (-44) (γs s) = branchPointsDiag (αs s) (-44) (γs s) := by
    rw [← hB']
    have := congrArg ((P0 s hs)⁻¹ • ·) hg
    simpa [mul_smul] using this
  have hcl := diag_or_antidiag (αs_ne hs) (by norm_num) (γs_ne hs) (disc_ne hs) (inv_ne hs)
    (det_ne_zero' g') (root_condition g' hg'.subset)
  have hdet := det_ne_zero' g'
  rcases hcl with ⟨hb, hc, h3⟩ | ⟨ha, hd, h3⟩
  · have hd : g' 1 1 ≠ 0 := by
      intro h0; rw [h0, hb] at hdet; simp at hdet
    have hr : (g' 0 0 / g' 1 1) ^ 3 = 1 ^ 3 := by
      rw [div_pow, h3, div_self (pow_ne_zero _ hd), one_pow]
    obtain ⟨j, hj⟩ := cube_eq hs hr
    refine ⟨(false, j), funext fun p => ?_⟩
    simp only [mob, mul_smul]
    rw [act_diag g' hb hc hd]
    congr 2
    dsimp only [uMob]
    exact mk2_eq (by rw [hj, one_mul]) rfl rfl rfl
  · have hc : g' 1 0 ≠ 0 := by
      intro h0; rw [h0, ha] at hdet; simp at hdet
    have hr : (g' 0 1 / g' 1 0) ^ 3 = κ ^ 3 := by
      rw [hκ3, div_pow]
      field_simp [αs_ne hs]
      linear_combination h3
    obtain ⟨j, hj⟩ := cube_eq hs hr
    refine ⟨(true, j), funext fun p => ?_⟩
    simp only [mob, mul_smul]
    rw [act_anti g' ha hd hc]
    congr 2
    dsimp only [uMob]
    exact mk2_eq rfl hj rfl rfl

theorem ζs_pow_inj (hs : s ^ 2 = -3) {i j : Fin 3} (h : ζs s ^ (i : ℕ) = ζs s ^ (j : ℕ)) :
    i = j := by
  have hz := ζs_rel hs
  have h1 : ζs s ≠ 1 := by intro h1; rw [h1] at hz; norm_num at hz
  have h2 : ζs s ^ 2 ≠ 1 := by
    intro h2
    have : ζs s = -2 := by linear_combination hz - h2
    rw [this] at hz; norm_num at hz
  have h21 : ζs s ^ 2 ≠ ζs s := by
    intro h21
    have : ζs s * (ζs s - 1) = 0 := by linear_combination h21
    rcases mul_eq_zero.mp this with h0 | h0
    · exact ζs_ne_zero hs h0
    · exact h1 (by linear_combination h0)
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  apply Fin.ext
  simp only at h ⊢
  interval_cases i <;> interval_cases j <;> simp only [pow_zero, pow_one] at h <;>
    first
    | rfl
    | exact absurd h h1 | exact absurd h.symm h1 | exact absurd h h2 | exact absurd h.symm h2
    | exact absurd h h21 | exact absurd h.symm h21

theorem mob_injective (hs : s ^ 2 = -3) {κ : K} (hκ : κ ≠ 0) (hκ3 : κ ^ 3 = γs s / αs s) :
    Function.Injective (mob hs κ hκ) := by
  have hζ3 := ζs_cube hs
  have hpow : ∀ j : ℕ, (ζs s ^ j) ^ 3 = 1 := fun j => by
    rw [← pow_mul, mul_comm, pow_mul, hζ3, one_pow]
  have hκ1 : κ ^ 3 ≠ 1 := by
    rw [hκ3]; intro h
    rw [div_eq_one_iff_eq (αs_ne hs)] at h
    unfold αs γs at h
    exact s_ne hs (by linear_combination h / 6)
  have hmix : ∀ i j : ℕ, κ * ζs s ^ i ≠ ζs s ^ j := by
    intro i j h
    apply hκ1
    have := congrArg (· ^ 3) h
    simp only [mul_pow, hpow, mul_one] at this
    exact this
  intro i i' h
  have h1 := congrFun h (P0 s hs • ((1 : K) : OnePoint K))
  simp only [mob, mul_smul, inv_smul_smul, smul_left_cancel_iff] at h1
  obtain ⟨b, j⟩ := i
  obtain ⟨b', j'⟩ := i'
  cases b <;> cases b' <;> simp only [uMob] at h1 <;>
    rw [smul_some_eq_ite, smul_some_eq_ite] at h1 <;> simp at h1
  · rw [ζs_pow_inj hs h1]
  · exact absurd h1.symm (hmix _ _)
  · exact absurd h1 (hmix _ _)
  · rcases h1 with h1 | h1
    · rw [ζs_pow_inj hs h1]
    · exact absurd h1 hκ

theorem projStab_eq [IsAlgClosed K] (hs : s ^ 2 = -3) {κ : K} (hκ : κ ≠ 0)
    (hκ3 : κ ^ 3 = γs s / αs s) : projStab K = Set.range (mob hs κ hκ) := by
  ext φ
  constructor
  · intro hφ
    obtain ⟨i, rfl⟩ := mob_cover hs hκ hκ3 hφ
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact mob_mem hs hκ hκ3 i

/-! ### Lifting to the model `y² = F₁₃(x, z)` (weighted projective, weights `1, 3, 1`) -/

/-- Rotations preserve the diagonal sextic exactly (`λ = 1`). -/
theorem lift_diag {α β γ r : K} (hr : r ^ 3 = 1) (u v : K) :
    Fd α β γ (r * u) v = Fd α β γ u v := by
  simp only [Fd]; linear_combination (α * u ^ 6 * (r ^ 3 + 1) + β * u ^ 3 * v ^ 3) * hr

/-- Involutions `(u : v) ↦ (t v : u)` with `α t³ = γ` multiply it by `λ = t³`. -/
theorem lift_anti {α β γ t : K} (ht : α * t ^ 3 = γ) (u v : K) :
    Fd α β γ (t * v) u = t ^ 3 * Fd α β γ u v := by
  simp only [Fd]; linear_combination (t ^ 3 * v ^ 6 - u ^ 6) * ht

/-- **Lift of the rotations to the model.** In the coordinates `x = (1-s)u - (1+s)v`,
`z = 2u - 2v`, the rotation `u ↦ ζʲu` lifts to the model via `y ↦ ±y`. -/
theorem model_lift_diag (hs : s ^ 2 = -3) {r : K} (hr : r ^ 3 = 1) (u v y ε : K) (hε : ε ^ 2 = 1)
    (hy : y ^ 2 = F13 ((1 - s) * u - (1 + s) * v) (2 * u - 2 * v)) :
    (ε * y) ^ 2 = F13 ((1 - s) * (r * u) - (1 + s) * v) (2 * (r * u) - 2 * v) := by
  rw [F13_diag _ _ _ hs] at hy ⊢
  rw [lift_diag hr, mul_pow, hε, one_mul, hy]

/-- **Lift of the involutions to the model.** If `α t³ = γ` and `μ² = t³`, then
`(u : v : y) ↦ (t v : u : μ y)` maps the model to itself. -/
theorem model_lift_anti (hs : s ^ 2 = -3) {t μ : K} (ht : αs s * t ^ 3 = γs s) (hμ : μ ^ 2 = t ^ 3)
    (u v y : K) (hy : y ^ 2 = F13 ((1 - s) * u - (1 + s) * v) (2 * u - 2 * v)) :
    (μ * y) ^ 2 = F13 ((1 - s) * (t * v) - (1 + s) * u) (2 * (t * v) - 2 * u) := by
  have h1 : F13 ((1 - s) * u - (1 + s) * v) (2 * u - 2 * v) =
      32 * Fd (αs s) (-44) (γs s) u v := F13_diag s u v hs
  have h2 : F13 ((1 - s) * (t * v) - (1 + s) * u) (2 * (t * v) - 2 * u) =
      32 * Fd (αs s) (-44) (γs s) (t * v) u := F13_diag s _ _ hs
  rw [h2, lift_anti ht, mul_pow, hμ, hy, h1]; ring

end Assembly

/-- **Endpoint.** Over every algebraically closed field `K` of characteristic zero, the group of
Möbius transformations of `ℙ¹(K)` preserving the six branch points of the published model
`y² = x⁶ - 2x⁵ + x⁴ - 2x³ + 6x² - 4x + 1` of `X₁(13)` has exactly six elements. -/
theorem result (K : Type*) [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K] :
    (projStab K).ncard = 6 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-3 : K)
  have hs' : s ^ 2 = -3 := by rw [hs]; ring
  obtain ⟨κ, hκ3⟩ := IsAlgClosed.exists_pow_nat_eq (γs s / αs s) (by norm_num : 0 < 3)
  have hκ : κ ≠ 0 := by
    rintro rfl
    rw [eq_comm, zero_pow (by norm_num), div_eq_zero_iff] at hκ3
    rcases hκ3 with h | h
    · exact γs_ne hs' h
    · exact αs_ne hs' h
  rw [projStab_eq hs' hκ hκ3, Set.ncard_range_of_injective (mob_injective hs' hκ hκ3)]
  simp

end Paper60.IndependentWork.X13BranchStabilizer
