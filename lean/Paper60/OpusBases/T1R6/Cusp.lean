import Paper60.OpusBases.T1R6.Forms

/-! # Table 1 row 6: `g` and `ḡ` are cusp forms

`X2 = g` and `X3 = ḡ` are modular forms on `Γ_Δ(28)`; the eta quotients `X0`, `X1` are cusp forms.
For `s ∈ SL₂(ℤ)` write `Fᵢ = Xᵢ|₂s`. The quadric and the cubic are homogeneous, so they hold for
the slashes as well:

  `F₂F₃ = F₀² + 3F₁² =: A`,   `cF₂³ + c'F₃³ = −F₀³ + 9F₀F₁² =: B`   (`c = 1+3ω`, `c' = −2−3ω`).

`A` and `B` tend to `0` at `i∞`. Hence `(cF₂³ − c'F₃³)² = B² − 4cc'A³ → 0`, so
`2cF₂³ = B + (cF₂³ − c'F₃³) → 0` and `F₂ → 0`; symmetrically `F₃ → 0`. No existence of limits of
`F₂`, `F₃` is used. This gives the four cusp forms `x : Fin 4 → CuspForm HG 2`. -/

namespace Paper60.OpusBases.T1R6

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.L21 Filter Topology
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

theorem tendsto_zero_of_pow {α : Type*} {l : Filter α} {f : α → ℂ} (n : ℕ)
    (h : Tendsto (fun x => f x ^ n) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ n) (pow_pos hε n)] with x hx
  rw [dist_zero_right] at hx ⊢
  rw [norm_pow] at hx
  exact lt_of_pow_lt_pow_left₀ n hε.le hx

/-- If `uv = A → 0` and `cu³ + c'v³ = B → 0` with `c ≠ 0`, then `u → 0`. -/
theorem tendsto_zero_of_relations {α : Type*} {l : Filter α} {A B u v : α → ℂ} {c c' : ℂ}
    (hc : c ≠ 0) (hA : Tendsto A l (𝓝 0)) (hB : Tendsto B l (𝓝 0))
    (hq : ∀ x, u x * v x = A x) (hcub : ∀ x, c * u x ^ 3 + c' * v x ^ 3 = B x) :
    Tendsto u l (𝓝 0) := by
  have h1 : Tendsto (fun x => (c * u x ^ 3 - c' * v x ^ 3) ^ 2) l (𝓝 0) := by
    have h := (hB.pow 2).sub ((hA.pow 3).const_mul (4 * c * c'))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h
    refine h.congr fun x => ?_
    rw [← hq x, ← hcub x]
    ring
  have h2 := tendsto_zero_of_pow 2 h1
  have h3 : Tendsto (fun x => u x ^ 3) l (𝓝 0) := by
    have h := (hB.add h2).const_mul (2 * c)⁻¹
    rw [add_zero, mul_zero] at h
    refine h.congr fun x => ?_
    rw [← hcub x]
    field_simp
    ring
  exact tendsto_zero_of_pow 3 h3

theorem c_mul_c' : toC (1, 3) * toC (-2, -3) = 7 := by
  rw [← toC_wmul, show wmul (1, 3) (-2, -3) = ((7 : ℤ), (0 : ℤ)) by decide, toC_int]
  norm_num

theorem c_ne_zero : toC (1, 3) ≠ 0 := fun h => by
  have := c_mul_c'
  rw [h, zero_mul] at this
  norm_num at this

theorem c'_ne_zero : toC (-2, -3) ≠ 0 := fun h => by
  have := c_mul_c'
  rw [h, mul_zero] at this
  norm_num at this

/-- The slashes of the four forms by `s ∈ SL₂(ℤ)`. -/
def Fs (i : Fin 4) (s : SL(2, ℤ)) : ℍ → ℂ := ⇑(X' i) ∣[(2 : ℤ)] s

theorem Fs_apply (i : Fin 4) (s : SL(2, ℤ)) (τ : ℍ) :
    Fs i s τ = X' i (s • τ) * denom s τ ^ (-2 : ℤ) := ModularForm.SL_slash_apply _ _ _

theorem slash_quad (s : SL(2, ℤ)) (τ : ℍ) :
    Fs 2 s τ * Fs 3 s τ = Fs 0 s τ ^ 2 + 3 * Fs 1 s τ ^ 2 := by
  simp only [Fs_apply]
  have h : X' 2 (s • τ) * X' 3 (s • τ) = X' 0 (s • τ) ^ 2 + 3 * X' 1 (s • τ) ^ 2 := X_quad (s • τ)
  linear_combination (denom s τ ^ (-2 : ℤ)) ^ 2 * h

theorem slash_cubic (s : SL(2, ℤ)) (τ : ℍ) :
    toC (1, 3) * Fs 2 s τ ^ 3 + toC (-2, -3) * Fs 3 s τ ^ 3 =
      -Fs 0 s τ ^ 3 + 9 * Fs 0 s τ * Fs 1 s τ ^ 2 := by
  simp only [Fs_apply]
  have h : X' 0 (s • τ) ^ 3 - 9 * X' 0 (s • τ) * X' 1 (s • τ) ^ 2 +
      toC (1, 3) * X' 2 (s • τ) ^ 3 + toC (-2, -3) * X' 3 (s • τ) ^ 3 = 0 := X_cubic (s • τ)
  linear_combination (denom s τ ^ (-2 : ℤ)) ^ 3 * h

/-- `x₀` as a cusp form. -/
def x0c : CuspForm HG 2 := cusp 0 + cusp 1

theorem zero_F0 (s : SL(2, ℤ)) : Tendsto (Fs 0 s) atImInfty (𝓝 0) :=
  CuspFormClass.zero_at_infty_slash x0c s

theorem zero_F1 (s : SL(2, ℤ)) : Tendsto (Fs 1 s) atImInfty (𝓝 0) :=
  CuspFormClass.zero_at_infty_slash (cusp 1) s

private theorem zero_A (s : SL(2, ℤ)) :
    Tendsto (fun τ => Fs 0 s τ ^ 2 + 3 * Fs 1 s τ ^ 2) atImInfty (𝓝 0) := by
  have h := ((zero_F0 s).pow 2).add (((zero_F1 s).pow 2).const_mul 3)
  simpa using h

private theorem zero_B (s : SL(2, ℤ)) :
    Tendsto (fun τ => -Fs 0 s τ ^ 3 + 9 * Fs 0 s τ * Fs 1 s τ ^ 2) atImInfty (𝓝 0) := by
  have h := ((zero_F0 s).pow 3).neg.add ((((zero_F0 s).const_mul 9)).mul ((zero_F1 s).pow 2))
  simpa using h

/-- `g|₂s → 0` at `i∞` for every `s ∈ SL₂(ℤ)`. -/
theorem zero_F2 (s : SL(2, ℤ)) : IsZeroAtImInfty (⇑X2 ∣[(2 : ℤ)] s) :=
  tendsto_zero_of_relations (u := Fs 2 s) (v := Fs 3 s) c_ne_zero (zero_A s) (zero_B s)
    (slash_quad s) (slash_cubic s)

/-- `ḡ|₂s → 0` at `i∞` for every `s ∈ SL₂(ℤ)`. -/
theorem zero_F3 (s : SL(2, ℤ)) : IsZeroAtImInfty (⇑X3 ∣[(2 : ℤ)] s) :=
  tendsto_zero_of_relations (u := Fs 3 s) (v := Fs 2 s) c'_ne_zero (zero_A s) (zero_B s)
    (fun τ => by rw [mul_comm, slash_quad]) (fun τ => by rw [add_comm, slash_cubic])

/-- A modular form on `Γ_Δ(28)` all of whose `SL₂(ℤ)`-slashes vanish at `i∞`, as a cusp form. -/
def cuspOf (f : ModularForm HG 2) (h : ∀ s : SL(2, ℤ), IsZeroAtImInfty (⇑f ∣[(2 : ℤ)] s)) :
    CuspForm HG 2 where
  toSlashInvariantForm := f.toSlashInvariantForm
  holo' := f.holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ h γ

/-- **The four cusp forms** `x₀ = η₁η₂η₇η₁₄ + η₂η₄η₁₄η₂₈`, `x₁ = η₂η₄η₁₄η₂₈`, `x₂ = g`, `x₃ = ḡ`
on `Γ_Δ(28)`. -/
def x : Fin 4 → CuspForm HG 2 := ![x0c, cusp 1, cuspOf X2 zero_F2, cuspOf X3 zero_F3]

theorem coe_x (i : Fin 4) : ⇑(x i) = ⇑(X' i) := by
  fin_cases i <;> rfl

theorem x_apply (i : Fin 4) (τ : ℍ) : x i τ = X' i τ := congrFun (coe_x i) τ

/-- `x₁` is the eta quotient `η₂η₄η₁₄η₂₈`. -/
theorem x_one : x 1 = cusp 1 := rfl

/-- **The quadric** on `ℍ`: `x₂x₃ = x₀² + 3x₁²`. -/
theorem x_quad (τ : ℍ) : x 2 τ * x 3 τ = x 0 τ ^ 2 + 3 * x 1 τ ^ 2 := by
  simp only [x_apply]
  exact X_quad τ

/-- **The cubic** on `ℍ`: `x₀³ − 9x₀x₁² + (1+3ω)x₂³ − (2+3ω)x₃³ = 0`. -/
theorem x_cubic (τ : ℍ) :
    x 0 τ ^ 3 - 9 * x 0 τ * x 1 τ ^ 2 + toC (1, 3) * x 2 τ ^ 3 + toC (-2, -3) * x 3 τ ^ 3 = 0 := by
  simp only [x_apply]
  exact X_cubic τ

end

end Paper60.OpusBases.T1R6

#print axioms Paper60.OpusBases.T1R6.x
#print axioms Paper60.OpusBases.T1R6.x_quad
#print axioms Paper60.OpusBases.T1R6.x_cubic
