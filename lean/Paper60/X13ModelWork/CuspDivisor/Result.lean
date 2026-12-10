import Paper60.X13ModelWork.CompactDescent.Result
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Growth
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics
import TauCeti.AlgebraicGeometry.WeilDivisor.Basic

/-!
# The pole divisor of `x = U13` on `X₁(13)` (stage `CuspDivisor`, parent P12)

`X₁(13) = Analytic.Curve (Gamma1 13)` is the compactified analytic quotient of Paper 60, and
`xMero` is the meromorphic function on it with pullback `xCoord = U13` to `ℍ`
(stage `CompactDescent`). In Yang's notation `U = E₄E₆/(E₁E₅)`, a level-13 generalized eta
quotient, written as a product of Siegel functions `g_{(a/13,0)}` in the variable `w = 13 τ`.

We prove that the polar divisor of `xMero` is `[∞] + [5/13]`. More precisely:

* `xMero` has order exactly `-1` at the cusps `∞ = 1 • ∞` and `5/13 = γ₅ • ∞`, with
  `γ₅ = (5 3; 13 8)`. Both cusps have width one. The normalized cusp data
  `datumInfty` and `datumFive` have scalings `1` and `γ₅⁻¹`, width `1`, and generators `T` and
  `γ₅ T γ₅⁻¹`.
* These two cusps are distinct.
* `xMero` has nonnegative order at every other point of `X₁(13)`: at every point of `Y₁(13)`,
  since `U13` is holomorphic on `ℍ`, and at the ten remaining cusps.

## Method

* **Exact Laurent orders.** TauCeti's `tendsto_norm_siegelFunction_div_rpow` gives the leading
  absolute value of a Siegel function. From it we prove that
  `‖∏ g_{(a/13,0)}(γ w)^{n_a}‖ · exp (π E Im w)` tends to a positive constant
  (`tendsto_norm_prod_sg_smul_mul_exp`). Here `E = ∑ n_a B₂({a γ₀₀ / 13})`.
  By TauCeti's `isBigO_exp_iff_neg_le_meromorphicOrderAt_cuspExtension`, the order in the
  cusp parameter `q = e^{2π i τ / width}` is at least `-k` exactly when the function is
  `O(exp (2πk Im τ / width))`. So the order is `-1` at the two width-one cusps
  where `13 E / 2 = -1`.
* **Exhausting the cusp classes.** Every cusp is `γ ∞` (`cuspOrbitOfSL2Z_surjective`). Using
  `13 · γτ = γ' (a τ + b)`, the bound at `γ ∞` reduces to the exponent `E(γ'₀₀)`. If
  `13 ∤ γ₁₀` then `13 ∣ γ'₀₀` and `E = 0`. If `13 ∣ γ₁₀` then `γ'₀₀ = γ₀₀`, and the finite check
  `expoU_nonneg` gives `E ≥ 0` unless `γ₀₀ ≡ ±1, ±5 (mod 13)`. In the remaining four residue
  classes, TauCeti's `Γ₁(N)` cusp criterion identifies the cusp with `∞` or `5/13`.
-/

namespace Paper60.X13ModelWork.CuspDivisor

open Complex Filter Asymptotics TauCeti TauCeti.ModularForm CongruenceSubgroup
open Paper60.IndependentWork.X13Hyperelliptic Paper60.X13ModelWork.CompactDescent
open Subgroup.CompactifiedQuotient
open _root_.UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups Matrix

noncomputable section

/-! ## 1. Two-sided asymptotics of Siegel functions -/

section Siegel

/-- The representative `({r₀}, r₁)` of `r` modulo `ℤ × 0`. -/
def fvec (r : Fin 2 → ℝ) : Fin 2 → ℝ := ![Int.fract (r 0), r 1]

theorem eq_fvec_add (r : Fin 2 → ℝ) :
    r = fvec r + fun i ↦ ((![⌊r 0⌋, 0] : Fin 2 → ℤ) i : ℝ) := by
  ext i; fin_cases i <;> simp [fvec, Int.fract_add_floor]

theorem fvec_not_int {r : Fin 2 → ℝ} (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) :
    ∀ s : Fin 2 → ℤ, fvec r ≠ fun i ↦ (s i : ℝ) := fun s h ↦
  hr (s + ![⌊r 0⌋, 0]) <| (eq_fvec_add r).trans <| by rw [h]; ext i; simp

theorem norm_siegelFunction_fvec (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖siegelFunction r τ‖ = ‖siegelFunction (fvec r) τ‖ := by
  conv_lhs => rw [eq_fvec_add r, siegelFunction_add_intCast _ _ hτ]
  simp [Complex.norm_exp]

/-- The leading absolute value of `g_r` at `i∞`, for `0 ≤ r₀ < 1`. -/
def lead (r : Fin 2 → ℝ) : ℝ := if r 0 = 0 then ‖1 - cexp (2 * π * I * r 1)‖ else 1

theorem lead_pos {r : Fin 2 → ℝ} (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) :
    0 < lead r := by
  unfold lead
  split_ifs with hz
  · refine norm_pos_iff.mpr ?_
    rw [sub_ne_zero, ne_comm, Ne, Complex.exp_eq_one_iff]
    rintro ⟨k, hk⟩
    have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hk' : (r 1 : ℂ) = k := mul_left_cancel₀ h2π (by rw [hk]; ring)
    refine hr ![0, k] ?_
    ext i
    fin_cases i
    · simp [hz]
    · simpa using (by exact_mod_cast hk' : r 1 = k)
  · exact one_pos

/-- **Two-sided asymptotics of a Siegel function.** `‖g_r(τ)‖ · exp (π B₂({r₀}) Im τ)` tends
to `lead (fvec r)` at `i∞`. This limit is positive for `r ∉ ℤ²`. -/
theorem tendsto_norm_siegelFunction_mul_exp (r : Fin 2 → ℝ) :
    Tendsto (fun τ : ℍ ↦ ‖siegelFunction r τ‖ *
      Real.exp (π * bernoulliFun 2 (Int.fract (r 0)) * τ.im)) atImInfty
      (𝓝 (lead (fvec r))) := by
  have h : Tendsto (fun τ : ℍ ↦ ‖siegelFunction (fvec r) τ‖ /
      ‖cexp (2 * π * I * (τ : ℂ))‖ ^ (bernoulliFun 2 (fvec r 0) / 2)) atImInfty
      (𝓝 (lead (fvec r))) :=
    tendsto_norm_siegelFunction_div_rpow (r := fvec r) (Int.fract_nonneg _) (Int.fract_lt_one _)
  refine h.congr fun τ ↦ ?_
  rw [← norm_siegelFunction_fvec r τ.im_pos, TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul,
    ← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg]
  congr 2
  simp only [fvec, Matrix.cons_val_zero, UpperHalfPlane.coe_im]
  ring

theorem exp_zpow (x : ℝ) (n : ℤ) : Real.exp x ^ n = Real.exp (n * x) := by
  rw [← Real.rpow_intCast, ← Real.exp_mul, mul_comm]

/-- **Two-sided asymptotics of a level-13 Siegel monomial at the cusp `γ ∞`.** With
`E = ∑ n_a B₂({a γ₀₀/13})`, the product `‖∏ g_{(a/13,0)}(γ w)^{n_a}‖ · exp (π E Im w)` tends to
a positive constant at `i∞`. -/
theorem tendsto_norm_prod_sg_smul_mul_exp (γ : SL(2, ℤ)) (n : Fin 6 → ℤ) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun w : ℍ ↦ ‖∏ a : Fin 6, sg (idx a) (γ • w) ^ n a‖ *
      Real.exp (π * (∑ a : Fin 6, (n a : ℝ) *
        bernoulliFun 2 (((idx a * γ 0 0 % 13 : ℤ) : ℝ) / 13)) * w.im)) atImInfty (𝓝 C) := by
  obtain ⟨ε, hε12, hε⟩ := exists_siegelFunction_smul_eq_mul γ
  set M := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  have hεn : ‖ε‖ = 1 := by
    have : ‖ε‖ ^ 12 = 1 := by rw [← norm_pow, hε12, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hidx : ∀ a : Fin 6, 1 ≤ idx a ∧ idx a ≤ 6 := by decide
  have h0 : ∀ a : Fin 6,
      Int.fract ((rv (idx a) ᵥ* M) 0) = ((idx a * γ 0 0 % 13 : ℤ) : ℝ) / 13 := by
    intro a
    rw [← fract_intCast_div_thirteen]
    congr 1
    simp [rv, M, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  have hr : ∀ a : Fin 6, ∀ s : Fin 2 → ℤ, rv (idx a) ᵥ* M ≠ fun i ↦ (s i : ℝ) :=
    fun a ↦ vecMul_rv_ne_intCast (hidx a).1 (hidx a).2 γ
  have hpos : ∀ a : Fin 6, 0 < lead (fvec (rv (idx a) ᵥ* M)) :=
    fun a ↦ lead_pos (fvec_not_int (hr a))
  refine ⟨∏ a, lead (fvec (rv (idx a) ᵥ* M)) ^ n a,
    Finset.prod_pos fun a _ ↦ zpow_pos (hpos a) _, ?_⟩
  refine (tendsto_finsetProd _ fun a _ ↦
    (tendsto_norm_siegelFunction_mul_exp (rv (idx a) ᵥ* M)).zpow₀ (n a)
      (Or.inl (hpos a).ne')).congr fun w ↦ ?_
  simp only [norm_prod, norm_zpow, sg, hε, norm_mul, hεn, one_zpow, mul_zpow,
    Finset.prod_mul_distrib, h0, exp_zpow, Finset.prod_const_one, one_mul]
  congr 1
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

end Siegel

/-! ## 2. The exponent of `U` at the cusps -/

section Exponent

/-- The exponent `E(t) = ∑ₐ eU(a) B₂((a t mod 13)/13)` of `U = g₄g₆/(g₁g₅)` at a cusp `γ ∞`
of the `w`-variable with `γ₀₀ = t`. -/
def expoU (t : ℤ) : ℝ :=
  ∑ a : Fin 6, (eU a : ℝ) * bernoulliFun 2 (((idx a * t % 13 : ℤ) : ℝ) / 13)

theorem expoU_emod (t : ℤ) : expoU t = expoU (t % 13) := by
  unfold expoU
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Int.mul_emod (idx a) (t % 13), Int.emod_emod, ← Int.mul_emod]

/-- At `γ₀₀ ≡ ±1, ±5 (mod 13)` the exponent is `-2/13`, so `13 E / 2 = -1`. -/
theorem expoU_pole {t : ℤ} (ht : t = 1 ∨ t = 5 ∨ t = 8 ∨ t = 12) : expoU t = -2 / 13 := by
  simp only [expoU, Fin.sum_univ_six, bernoulliFun_two]
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num [eU, idx]

/-- **The finite exponent check.** In every other residue class the exponent is nonnegative. -/
theorem expoU_nonneg {t : ℤ} (ht0 : 0 ≤ t) (ht : t < 13) (h1 : t ≠ 1) (h5 : t ≠ 5) (h8 : t ≠ 8)
    (h12 : t ≠ 12) : 0 ≤ expoU t := by
  simp only [expoU, Fin.sum_univ_six, bernoulliFun_two]
  interval_cases t <;> (try omega) <;> norm_num [eU, idx]

theorem expoU_thirteen_mul (t : ℤ) : expoU (13 * t) = 0 := by
  have h : ∀ a : Fin 6, idx a * (13 * t) % 13 = 0 := fun a ↦ by
    rw [show idx a * (13 * t) = 13 * (idx a * t) by ring]
    exact Int.mul_emod_right _ _
  simp only [expoU, h, Fin.sum_univ_six, bernoulliFun_two]
  norm_num [eU]

end Exponent

/-! ## 3. The change of variable `w = 13 τ`, keeping track of `γ'₀₀` -/

section Scale

theorem det_eq_one (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe γ
  rwa [Matrix.det_fin_two] at h

/-- If `13 ∣ γ₁₀`, then `13 · γ τ = γ' (13 τ)` with `γ' = (γ₀₀, 13 γ₀₁; γ₁₀ / 13, γ₁₁)`. -/
theorem scale_smul_of_dvd (γ : SL(2, ℤ)) (h13 : (13 : ℤ) ∣ γ 1 0) :
    ∃ γ' : SL(2, ℤ), γ' 0 0 = γ 0 0 ∧ ∀ τ : ℍ, scale 13 (γ • τ) = γ' • scale 13 τ := by
  have hdet := det_eq_one γ
  obtain ⟨k, hk⟩ := h13
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, 13 * γ 0 1; k, γ 1 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination hdet + (γ 0 1) * hk⟩
  refine ⟨γ', rfl, fun τ ↦ ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_scale, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_scale]
  simp [γ', hk]
  ring

/-- If `13 ∤ γ₁₀`, then `13 · γ τ = γ' (τ/13 + b)` with `γ'₀₀ = 13 γ₀₀`. -/
theorem scale_smul_of_not_dvd (γ : SL(2, ℤ)) (h13 : ¬ (13 : ℤ) ∣ γ 1 0) :
    ∃ (γ' : SL(2, ℤ)) (b : ℝ), γ' 0 0 = 13 * γ 0 0 ∧
      ∀ τ : ℍ, scale 13 (γ • τ) = γ' • aff (1 / 13) b (by norm_num) τ := by
  have hdet := det_eq_one γ
  have hp : Prime (13 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h1 : IsCoprime (13 : ℤ) (γ 1 0) := (hp.irreducible.coprime_iff_not_dvd).mpr h13
  have h2 : IsCoprime (γ 0 0) (γ 1 0) := ⟨γ 1 1, -γ 0 1, by linear_combination hdet⟩
  obtain ⟨u, v, huv⟩ := h1.mul_left h2
  set b : ℤ := 13 * γ 0 1 * u + γ 1 1 * v with hb
  let γ' : SL(2, ℤ) := ⟨!![13 * γ 0 0, -v; γ 1 0, u], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  have e1 : γ 0 0 * b - v = γ 0 1 := by
    rw [hb]; linear_combination (γ 0 1) * huv + v * hdet
  have e2 : γ 1 0 * b + 13 * u = γ 1 1 := by
    rw [hb]; linear_combination (γ 1 1) * huv - 13 * u * hdet
  have e1' : ((γ 0 0 : ℤ) : ℂ) * b - v = γ 0 1 := by exact_mod_cast e1
  have e2' : ((γ 1 0 : ℤ) : ℂ) * b + 13 * u = γ 1 1 := by exact_mod_cast e2
  refine ⟨γ', b / 13, rfl, fun τ ↦ ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_scale, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_aff]
  simp only [γ', Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    algebraMap_int_eq, eq_intCast]
  push_cast
  have hnum : (13 * (γ 0 0 : ℂ)) * ((1 / 13 : ℂ) * τ + b / 13) + -(v : ℂ) =
      (γ 0 0 : ℂ) * τ + γ 0 1 := by
    rw [← e1']; ring
  have hden : (γ 1 0 : ℂ) * ((1 / 13 : ℂ) * τ + b / 13) + u =
      ((γ 1 0 : ℂ) * τ + γ 1 1) / 13 := by
    rw [← e2']; ring
  rw [hnum, hden, div_div_eq_mul_div]
  ring

theorem scale_eq_aff : scale 13 = aff 13 0 (by norm_num) :=
  funext fun τ ↦ UpperHalfPlane.ext (by simp [coe_scale])

theorem tendsto_scale : Tendsto (scale 13) atImInfty atImInfty := by
  rw [scale_eq_aff]; exact tendsto_aff _ _ _

theorem scale_im (τ : ℍ) : (scale 13 τ).im = 13 * τ.im := by
  rw [scale_eq_aff, aff_im]

theorem U13_eq_prod (τ : ℍ) : U13 τ = ∏ a : Fin 6, sg (idx a) (scale 13 τ) ^ eU a := by
  rw [U13_eq, Ut, siegelProd_eq]

end Scale

/-! ## 4. Growth of `U13` at every cusp -/

section Growth

theorem isBigO_one_comp {F : ℍ → ℂ} {E : ℝ} (hE : 0 ≤ E)
    (hF : F =O[atImInfty] fun w ↦ Real.exp (-(π * E) * w.im)) {A : ℍ → ℍ}
    (hA : Tendsto A atImInfty atImInfty) :
    (fun τ ↦ F (A τ)) =O[atImInfty] fun _ ↦ (1 : ℝ) := by
  have hb : (fun w : ℍ ↦ Real.exp (-(π * E) * w.im)) =O[atImInfty] fun _ ↦ (1 : ℝ) :=
    IsBigO.of_bound 1 (.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, one_mul]
      exact exp_neg_mul_im_le_one hE w)
  exact (hF.trans hb).comp_tendsto hA

/-- **Boundedness at the other cusps.** If `γ ∞` is not in the classes `γ₀₀ ≡ ±1, ±5` with
`13 ∣ γ₁₀`, then `U13 ∘ γ` is bounded at `i∞`. -/
theorem U13_smul_isBigO_one (γ : SL(2, ℤ))
    (h : ¬ ((13 : ℤ) ∣ γ 1 0 ∧
      (γ 0 0 % 13 = 1 ∨ γ 0 0 % 13 = 5 ∨ γ 0 0 % 13 = 8 ∨ γ 0 0 % 13 = 12))) :
    (fun τ ↦ U13 (γ • τ)) =O[atImInfty] fun _ ↦ (1 : ℝ) := by
  by_cases h13 : (13 : ℤ) ∣ γ 1 0
  · obtain ⟨γ', h00, hγ'⟩ := scale_smul_of_dvd γ h13
    have ht0 : 0 ≤ γ 0 0 % 13 := Int.emod_nonneg _ (by norm_num)
    have ht : γ 0 0 % 13 < 13 := Int.emod_lt_of_pos _ (by norm_num)
    have hE : 0 ≤ expoU (γ' 0 0) := by
      rw [h00, expoU_emod]
      have h' : ¬ (γ 0 0 % 13 = 1 ∨ γ 0 0 % 13 = 5 ∨ γ 0 0 % 13 = 8 ∨ γ 0 0 % 13 = 12) :=
        fun h' ↦ h ⟨h13, h'⟩
      push Not at h'
      exact expoU_nonneg ht0 ht h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
    refine (isBigO_one_comp hE (prod_sg_smul_isBigO γ' eU) tendsto_scale).congr_left
      fun τ ↦ ?_
    rw [U13_eq_prod, hγ']
  · obtain ⟨γ', b, h00, hγ'⟩ := scale_smul_of_not_dvd γ h13
    have hE : 0 ≤ expoU (γ' 0 0) := by rw [h00, expoU_thirteen_mul]
    refine (isBigO_one_comp hE (prod_sg_smul_isBigO γ' eU)
      (tendsto_aff (1 / 13) b (by norm_num))).congr_left
      fun τ ↦ ?_
    rw [U13_eq_prod, hγ']

/-- **The exact growth at the polar cusps.** If `13 ∣ γ₁₀` and `γ₀₀ ≡ ±1, ±5 (mod 13)`, then
`‖U13 (γ τ)‖ · exp (-2π Im τ)` tends to a positive constant. -/
theorem tendsto_U13_smul_mul_exp {γ : SL(2, ℤ)} (h13 : (13 : ℤ) ∣ γ 1 0)
    (ht : γ 0 0 % 13 = 1 ∨ γ 0 0 % 13 = 5 ∨ γ 0 0 % 13 = 8 ∨ γ 0 0 % 13 = 12) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun τ : ℍ ↦ ‖U13 (γ • τ)‖ * Real.exp (-(2 * π) * τ.im))
      atImInfty (𝓝 C) := by
  obtain ⟨γ', h00, hγ'⟩ := scale_smul_of_dvd γ h13
  obtain ⟨C, hC, hlim⟩ := tendsto_norm_prod_sg_smul_mul_exp γ' eU
  have hE : expoU (γ' 0 0) = -2 / 13 := by rw [h00, expoU_emod]; exact expoU_pole ht
  refine ⟨C, hC, (hlim.comp tendsto_scale).congr fun τ ↦ ?_⟩
  change ‖∏ a : Fin 6, sg (idx a) (γ' • scale 13 τ) ^ eU a‖ *
      Real.exp (π * expoU (γ' 0 0) * (scale 13 τ).im) = _
  rw [hE, scale_im, U13_eq_prod, hγ']
  congr 2
  ring

theorem isBigO_exp_of_tendsto {f : ℍ → ℂ} {C κ : ℝ}
    (h : Tendsto (fun τ : ℍ ↦ ‖f τ‖ * Real.exp (-κ * τ.im)) atImInfty (𝓝 C)) :
    f =O[atImInfty] fun τ ↦ Real.exp (κ * τ.im) := by
  have h1 := (h.isBigO_one ℝ).mul (isBigO_refl (fun τ : ℍ ↦ Real.exp (κ * τ.im)) atImInfty)
  refine isBigO_norm_left.mp (h1.congr (fun τ ↦ ?_) (fun τ ↦ one_mul _))
  rw [mul_assoc, ← Real.exp_add, show -κ * τ.im + κ * τ.im = 0 by ring, Real.exp_zero, mul_one]

theorem not_isBigO_one_of_tendsto {f : ℍ → ℂ} {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (h : Tendsto (fun τ : ℍ ↦ ‖f τ‖ * Real.exp (-κ * τ.im)) atImInfty (𝓝 C)) :
    ¬ f =O[atImInfty] fun _ ↦ (1 : ℝ) := by
  intro hO
  have h1 : (fun τ : ℍ ↦ ‖f τ‖ * Real.exp (-κ * τ.im)) =O[atImInfty]
      fun τ ↦ (1 : ℝ) * Real.exp (-κ * τ.im) :=
    hO.norm_left.mul (isBigO_refl _ _)
  have h0 := h1.trans_tendsto (by simpa using tendsto_exp_neg_mul_im hκ)
  exact hC.ne' (tendsto_nhds_unique h h0)

end Growth

/-! ## 5. Width-one cusp data and the cusp classes -/

section Cusps

open Matrix.ProjectiveSpecialLinearGroup MulAction OnePoint

/-- The projective image of `Γ₁(13)`, whose compactified quotient is `X₁(13)`. -/
abbrev Γ13 : Subgroup PSL(2, ℝ) := Analytic.projectiveGroup (Gamma1 13)

/-- **A normalized cusp datum of width one** at `γ ∞` for `H ≤ SL(2, ℤ)`, when `γ T γ⁻¹ ∈ H`:
scaling `γ⁻¹`, generator `γ T γ⁻¹`, width `1`. -/
def cuspDatumWidthOne (H : Subgroup SL(2, ℤ)) (γ : SL(2, ℤ))
    (hT : γ * ModularGroup.T * γ⁻¹ ∈ H) : (H.map sl2zToPSL2R).CuspDatum where
  cusp := sl2zToPSL2R γ • ∞
  scaling := (sl2zToPSL2R γ)⁻¹
  generator := ⟨sl2zToPSL2R (γ * ModularGroup.T * γ⁻¹), Subgroup.mem_map_of_mem _ hT⟩
  width := 1
  width_pos := one_pos
  zpowers_generator := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.zpowers_le, mem_stabilizer_iff, Subgroup.smul_def, Subgroup.coe_mk, map_mul,
        map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul, ← zpow_one ModularGroup.T,
        UpperHalfPlane.sl2zToPSL2R_T_zpow]
      simp
    · rintro ⟨_, a, ha, rfl⟩ hg
      have hc : (γ⁻¹ * a * γ) 1 0 = 0 := by
        rw [← sl2zToPSL2R_smul_infty_eq_infty_iff, map_mul, map_mul, map_inv, mul_smul, mul_smul,
          inv_smul_eq_iff]
        exact mem_stabilizer_iff.mp hg
      have key : ∃ m : ℤ, sl2zToPSL2R a = sl2zToPSL2R (γ * ModularGroup.T * γ⁻¹) ^ m := by
        rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h
        · refine ⟨(γ⁻¹ * a * γ) 0 1, ?_⟩
          have e : γ * ModularGroup.T ^ ((γ⁻¹ * a * γ) 0 1) * γ⁻¹ = a := by rw [← h]; group
          rw [← map_zpow, conj_zpow, e]
        · refine ⟨-(γ⁻¹ * a * γ) 0 1, ?_⟩
          have e : γ * (-ModularGroup.T ^ (-(γ⁻¹ * a * γ) 0 1)) * γ⁻¹ = a := by
            rw [← h]; group
          rw [mul_neg, neg_mul] at e
          rw [← map_zpow, conj_zpow,
            ← sl2zToPSL2R_neg (γ * ModularGroup.T ^ (-(γ⁻¹ * a * γ) 0 1) * γ⁻¹), e]
      obtain ⟨m, hm⟩ := key
      exact Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext (by simp [hm])⟩
  scaling_mul_generator_mul_inv := by
    rw [Subgroup.coe_mk, map_mul, map_mul, map_inv, inv_inv, ← zpow_one ModularGroup.T,
      UpperHalfPlane.sl2zToPSL2R_T_zpow]
    simp [mul_assoc]

theorem cuspOrbit_cuspDatumWidthOne (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (γ : SL(2, ℤ))
    (hT : γ * ModularGroup.T * γ⁻¹ ∈ H) :
    (cuspDatumWidthOne H γ hT).cuspOrbit = H.cuspOrbitOfSL2Z γ :=
  Subtype.ext (by rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val]; rfl)

/-- The width of a cusp is determined by the scaling: every cusp datum with scaling `γ⁻¹`
has width one when `γ T γ⁻¹ ∈ H`. -/
theorem width_eq_one_of_scaling_eq {H : Subgroup SL(2, ℤ)} {γ : SL(2, ℤ)}
    (hT : γ * ModularGroup.T * γ⁻¹ ∈ H) (D : (H.map sl2zToPSL2R).CuspDatum)
    (hD : D.scaling = (sl2zToPSL2R γ)⁻¹) : D.width = 1 := by
  have : D = cuspDatumWidthOne H γ hT := Subgroup.CuspDatum.ext hD
  rw [this]; rfl

/-- `γ₅ = (5 3; 13 8) ∈ SL(2, ℤ)`, so that `γ₅ ∞ = 5/13`. -/
def γ5 : SL(2, ℤ) := ⟨!![5, 3; 13, 8], by norm_num [Matrix.det_fin_two_of]⟩

theorem γ5_apply : γ5 0 0 = 5 ∧ γ5 0 1 = 3 ∧ γ5 1 0 = 13 ∧ γ5 1 1 = 8 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem one_T_mem : 1 * ModularGroup.T * 1⁻¹ ∈ Gamma1 13 := by
  simp

/-- `γ₅ T γ₅⁻¹ = (-64 25; -169 66) ∈ Γ₁(13)`. -/
theorem γ5_T_mem : γ5 * ModularGroup.T * γ5⁻¹ ∈ Gamma1 13 := by
  rw [Gamma1_mem]
  simp [γ5, Matrix.mul_apply, Fin.sum_univ_two]
  decide

/-- The normalized cusp datum at `∞`: scaling `1`, generator `T`, width `1`. -/
def datumInfty : Γ13.CuspDatum := cuspDatumWidthOne (Gamma1 13) 1 one_T_mem

/-- The normalized cusp datum at `5/13`: scaling `γ₅⁻¹`, generator `γ₅ T γ₅⁻¹`, width `1`. -/
def datumFive : Γ13.CuspDatum := cuspDatumWidthOne (Gamma1 13) γ5 γ5_T_mem

/-- The cusp `∞` of `X₁(13)`. -/
def cuspInfty : Analytic.Curve (Gamma1 13) := ofCusp ((Gamma1 13).cuspOrbitOfSL2Z 1)

/-- The cusp `5/13` of `X₁(13)`. -/
def cuspFive : Analytic.Curve (Gamma1 13) := ofCusp ((Gamma1 13).cuspOrbitOfSL2Z γ5)

theorem ofCusp_datumInfty : ofCusp datumInfty.cuspOrbit = cuspInfty :=
  congrArg ofCusp (cuspOrbit_cuspDatumWidthOne _ _ _)

theorem ofCusp_datumFive : ofCusp datumFive.cuspOrbit = cuspFive :=
  congrArg ofCusp (cuspOrbit_cuspDatumWidthOne _ _ _)

theorem zmod_of_dvd (γ : SL(2, ℤ)) (h13 : (13 : ℤ) ∣ γ 1 0) :
    ((γ 1 0 : ℤ) : ZMod 13) = 0 ∧ ((γ 0 0 : ℤ) : ZMod 13) * ((γ 1 1 : ℤ) : ZMod 13) = 1 := by
  have h10 : ((γ 1 0 : ℤ) : ZMod 13) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr (by exact_mod_cast h13)
  refine ⟨h10, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod 13) (det_eq_one γ)
  push_cast at this
  rw [h10, mul_zero, sub_zero] at this
  exact this

/-- **The class of `∞`.** If `13 ∣ γ₁₀` and `γ₀₀ ≡ ±1 (mod 13)`, then `γ ∞` is the cusp `∞`
of `Γ₁(13)`. -/
theorem cuspOrbit_eq_infty {γ : SL(2, ℤ)} (h13 : (13 : ℤ) ∣ γ 1 0)
    (ht : γ 0 0 % 13 = 1 ∨ γ 0 0 % 13 = 12) :
    (Gamma1 13).cuspOrbitOfSL2Z γ = (Gamma1 13).cuspOrbitOfSL2Z 1 := by
  obtain ⟨h10, hd⟩ := zmod_of_dvd γ h13
  have key : ∀ x y : ZMod 13, x * y = 1 → x = 1 ∨ x = 12 → y = 1 ∨ y = -1 := by decide
  have hx : ((γ 0 0 : ℤ) : ZMod 13) = 1 ∨ ((γ 0 0 : ℤ) : ZMod 13) = 12 := by
    rcases ht with ht | ht
    · left; simpa using intCast_zmod_of_emod ht
    · right; simpa using intCast_zmod_of_emod ht
  refine ((cuspOrbitOfSL2Z_Gamma1_eq_iff 1 γ).mpr ⟨0, ?_⟩).symm
  rcases key _ _ hd hx with hy | hy
  · left; simp [h10, hy]
  · right; simp [h10, hy]

/-- **The class of `5/13`.** If `13 ∣ γ₁₀` and `γ₀₀ ≡ ±5 (mod 13)`, then `γ ∞` is the cusp
`5/13` of `Γ₁(13)`. -/
theorem cuspOrbit_eq_five {γ : SL(2, ℤ)} (h13 : (13 : ℤ) ∣ γ 1 0)
    (ht : γ 0 0 % 13 = 5 ∨ γ 0 0 % 13 = 8) :
    (Gamma1 13).cuspOrbitOfSL2Z γ = (Gamma1 13).cuspOrbitOfSL2Z γ5 := by
  obtain ⟨h10, hd⟩ := zmod_of_dvd γ h13
  have key : ∀ x y : ZMod 13, x * y = 1 → x = 5 ∨ x = 8 → y = 8 ∨ y = -8 := by decide
  have hx : ((γ 0 0 : ℤ) : ZMod 13) = 5 ∨ ((γ 0 0 : ℤ) : ZMod 13) = 8 := by
    rcases ht with ht | ht
    · left; simpa using intCast_zmod_of_emod ht
    · right; simpa using intCast_zmod_of_emod ht
  have h13z : (13 : ZMod 13) = 0 := by decide
  refine ((cuspOrbitOfSL2Z_Gamma1_eq_iff γ5 γ).mpr ⟨0, ?_⟩).symm
  rcases key _ _ hd hx with hy | hy
  · left; simp [γ5, h10, hy, h13z]
  · right; simp [γ5, h10, hy, h13z]

/-- **The cusps `∞` and `5/13` of `Γ₁(13)` are distinct**, by TauCeti's `Γ₁(N)` criterion. -/
theorem cuspOrbit_one_ne_five :
    (Gamma1 13).cuspOrbitOfSL2Z 1 ≠ (Gamma1 13).cuspOrbitOfSL2Z γ5 := by
  rw [Ne, cuspOrbitOfSL2Z_Gamma1_eq_iff]
  rintro ⟨j, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> simp [γ5] at h <;> revert h <;> decide

/-- **Independent check of distinctness**, directly from the orbit criterion
`Subgroup.cuspOrbitOfSL2Z_eq_iff`: if `h ∈ Γ₁(13)` and `M = h γ₅` has `M₁₀ = 0`, then
`M₁₁ = ±1`. But `M₁₁ = 3 h₁₀ + 8 h₁₁ ≡ 8 (mod 13)`. -/
theorem cuspOrbit_one_ne_five' :
    (Gamma1 13).cuspOrbitOfSL2Z 1 ≠ (Gamma1 13).cuspOrbitOfSL2Z γ5 := by
  rw [Ne, Subgroup.cuspOrbitOfSL2Z_eq_iff]
  rintro ⟨h, hh, hc⟩
  have hM := det_eq_one (1⁻¹ * h * γ5)
  rw [hc, mul_zero, sub_zero] at hM
  have h11 : (1⁻¹ * h * γ5) 1 1 = h 1 0 * 3 + h 1 1 * 8 := by
    rw [inv_one, one_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  rw [Gamma1_mem] at hh
  obtain ⟨-, hh11, hh10⟩ := hh
  have hz : (((1⁻¹ * h * γ5) 1 1 : ℤ) : ZMod 13) = 8 := by
    rw [h11]; push_cast; rw [hh11, hh10]; ring
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hM with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
    rw [h1] at hz <;> revert hz <;> decide

theorem cuspInfty_ne_cuspFive : cuspInfty ≠ cuspFive := fun h ↦
  cuspOrbit_one_ne_five (Subgroup.CompactifiedQuotient.ofCusp.inj h)

/-- `Γ₁(13)` has `12` cusps. -/
theorem card_cuspOrbit : Nat.card Γ13.CuspOrbit = 12 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  simpa using card_cuspOrbit_Gamma1_of_prime (p := 13) (by norm_num)

end Cusps

/-! ## 6. Orders of `xMero` on `X₁(13)` -/

section Orders

open TauCeti.RiemannSurface (MeromorphicFunction)

/-- The descended function `X₁(13) → ℂ` underlying `xMero`, with value `0` at the cusps. -/
def Fx : Analytic.Curve (Gamma1 13) → ℂ :=
  compactifiedOfInvariant (Gamma1 13) xCoord (fun _ hγ τ ↦ xCoord_smul hγ τ)

theorem order_xMero_eq (x : Analytic.Curve (Gamma1 13)) :
    MeromorphicFunction.order x xMero = TauCeti.RiemannSurface.meromorphicOrderAt Fx x := by
  rw [MeromorphicFunction.order_apply]
  exact TauCeti.RiemannSurface.meromorphicOrderAt_congr
    (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq
      (meromorphicAt_compactifiedOfInvariant (Gamma1 13) mdifferentiable_xCoord
        (fun _ hγ τ ↦ xCoord_smul hγ τ) cuspGrowth_xCoord) x)

/-- **No poles on `Y₁(13)`.** -/
theorem order_xMero_ofQuotient_nonneg (p : MulAction.orbitRel.Quotient Γ13 ℍ) :
    0 ≤ MeromorphicFunction.order (ofQuotient p : Analytic.Curve (Gamma1 13)) xMero := by
  rw [order_xMero_eq]
  exact TauCeti.RiemannSurface.meromorphicOrderAt_nonneg_of_continuousAt
    (continuousAt_compactifiedOfInvariant_ofQuotient _ mdifferentiable_xCoord _ p)

theorem xCoord_stab (D : Γ13.CuspDatum) :
    ∀ (g : MulAction.stabilizer Γ13 D.cusp) (z : ℍ), xCoord (g • z) = xCoord z :=
  fun g z ↦ apply_smul_of_mem_map (Gamma1 13) (fun _ hγ τ ↦ xCoord_smul hγ τ) (g : Γ13).2 z

theorem meromorphicAt_cuspExtension_xCoord (D : Γ13.CuspDatum) :
    MeromorphicAt (TauCeti.Subgroup.CuspDatum.cuspExtension D xCoord) 0 :=
  (meromorphicAt_ofCusp_iff D (F := Fx) fun _ ↦ rfl).mp
    (meromorphicAt_compactifiedOfInvariant (Gamma1 13) mdifferentiable_xCoord _ cuspGrowth_xCoord _)

/-- The order of `xMero` at a cusp is the order at `q = 0` of its Laurent expansion in the cusp
parameter `q = exp (2π i D.scaling τ / D.width)` of any normalized cusp datum `D`. -/
theorem order_xMero_ofCusp (D : Γ13.CuspDatum) :
    MeromorphicFunction.order (ofCusp D.cuspOrbit) xMero =
      meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D xCoord) 0 := by
  rw [order_xMero_eq]; exact meromorphicOrderAt_ofCusp D fun _ ↦ rfl

/-- **A simple pole at a width-one cusp** from the exact growth `‖x‖ ~ C exp (2π Im τ)`. -/
theorem order_xMero_ofCusp_eq_neg_one (D : Γ13.CuspDatum) (hw : D.width = 1) {C : ℝ}
    (hC : 0 < C) (hlim : Tendsto (fun τ : ℍ ↦ ‖xCoord (D.scaling⁻¹ • τ)‖ *
      Real.exp (-(2 * π) * τ.im)) atImInfty (𝓝 C)) :
    meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D xCoord) 0 =
      ((-1 : ℤ) : WithTop ℤ) := by
  have hiff := fun k : ℤ ↦
    TauCeti.Subgroup.CuspDatum.isBigO_exp_iff_neg_le_meromorphicOrderAt_cuspExtension D k xCoord
      (xCoord_stab D) (meromorphicAt_cuspExtension_xCoord D)
  have h1 := (hiff 1).mp (by simpa [hw] using isBigO_exp_of_tendsto hlim)
  have h0 : ¬ ((-(0 : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D xCoord) 0 := fun h ↦
    not_isBigO_one_of_tendsto hC (by positivity) hlim (by simpa [hw] using (hiff 0).mpr h)
  generalize meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D xCoord) 0 = o
    at h1 h0
  induction o using WithTop.recTopCoe with
  | top => exact absurd le_top h0
  | coe m =>
    have hm1 : -1 ≤ m := by exact_mod_cast h1
    have hm0 : ¬ 0 ≤ m := fun h ↦ h0 (by exact_mod_cast h)
    have : m = -1 := by omega
    rw [this]

/-- The exact Laurent order in the local parameter at the cusp `γ ∞`, for `γ ∞` in the class
of `∞` or of `5/13`, when `γ T γ⁻¹ ∈ Γ₁(13)`. -/
theorem laurentOrder_widthOne_pole {γ : SL(2, ℤ)} (hT : γ * ModularGroup.T * γ⁻¹ ∈ Gamma1 13)
    (h13 : (13 : ℤ) ∣ γ 1 0)
    (ht : γ 0 0 % 13 = 1 ∨ γ 0 0 % 13 = 5 ∨ γ 0 0 % 13 = 8 ∨ γ 0 0 % 13 = 12) :
    meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension
      (cuspDatumWidthOne (Gamma1 13) γ hT) xCoord) 0 = ((-1 : ℤ) : WithTop ℤ) := by
  obtain ⟨C, hC, hlim⟩ := tendsto_U13_smul_mul_exp h13 ht
  refine order_xMero_ofCusp_eq_neg_one _ rfl hC (hlim.congr fun τ ↦ ?_)
  simp [cuspDatumWidthOne, xCoord]

/-- **Exact Laurent order at `∞`** in the local parameter `q = e^{2π i τ}`: `-1`. -/
theorem laurentOrder_infty :
    meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension datumInfty xCoord) 0 =
      ((-1 : ℤ) : WithTop ℤ) :=
  laurentOrder_widthOne_pole one_T_mem ⟨0, rfl⟩ (Or.inl rfl)

/-- **Exact Laurent order at `5/13`** in the local parameter `q = e^{2π i γ₅⁻¹ τ}`: `-1`. -/
theorem laurentOrder_five :
    meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension datumFive xCoord) 0 =
      ((-1 : ℤ) : WithTop ℤ) :=
  laurentOrder_widthOne_pole γ5_T_mem ⟨1, rfl⟩ (Or.inr (Or.inl rfl))

theorem order_xMero_cuspInfty :
    MeromorphicFunction.order cuspInfty xMero = ((-1 : ℤ) : WithTop ℤ) := by
  rw [← ofCusp_datumInfty, order_xMero_ofCusp, laurentOrder_infty]

theorem order_xMero_cuspFive :
    MeromorphicFunction.order cuspFive xMero = ((-1 : ℤ) : WithTop ℤ) := by
  rw [← ofCusp_datumFive, order_xMero_ofCusp, laurentOrder_five]

/-- **No pole at a cusp where `U13 ∘ γ` is bounded.** -/
theorem order_xMero_cusp_nonneg (γ : SL(2, ℤ))
    (hb : (fun τ ↦ U13 (γ • τ)) =O[atImInfty] fun _ ↦ (1 : ℝ)) :
    0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 13).cuspOrbitOfSL2Z γ)) xMero := by
  obtain ⟨D, hDc, hDs⟩ := ((Gamma1 13).isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
    (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul _ _)
  have he : D.cuspOrbit = (Gamma1 13).cuspOrbitOfSL2Z γ := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hDc]
  rw [← he, order_xMero_ofCusp]
  have h := (TauCeti.Subgroup.CuspDatum.isBigO_exp_iff_neg_le_meromorphicOrderAt_cuspExtension
    D 0 xCoord (xCoord_stab D) (meromorphicAt_cuspExtension_xCoord D)).mp (by
      rw [hDs, inv_inv]
      simpa [UpperHalfPlane.sl2zToPSL2R_smul, xCoord] using hb)
  simpa using h

/-- **No further poles.** At every point other than `∞` and `5/13`, the order of `xMero` is
nonnegative. -/
theorem order_xMero_nonneg_of_ne (P : Analytic.Curve (Gamma1 13)) (h1 : P ≠ cuspInfty)
    (h5 : P ≠ cuspFive) : 0 ≤ MeromorphicFunction.order P xMero := by
  cases P with
  | ofQuotient p => exact order_xMero_ofQuotient_nonneg p
  | ofCusp C =>
    obtain ⟨γ, rfl⟩ := (Gamma1 13).cuspOrbitOfSL2Z_surjective C
    refine order_xMero_cusp_nonneg γ (U13_smul_isBigO_one γ ?_)
    rintro ⟨h13, ht | ht | ht | ht⟩
    · exact h1 (congrArg ofCusp (cuspOrbit_eq_infty h13 (Or.inl ht)))
    · exact h5 (congrArg ofCusp (cuspOrbit_eq_five h13 (Or.inl ht)))
    · exact h5 (congrArg ofCusp (cuspOrbit_eq_five h13 (Or.inr ht)))
    · exact h1 (congrArg ofCusp (cuspOrbit_eq_infty h13 (Or.inr ht)))

/-- The poles of `xMero` are exactly `∞` and `5/13`. -/
theorem xMero_eq_infty_iff (P : Analytic.Curve (Gamma1 13)) :
    xMero P = OnePoint.infty ↔ P = cuspInfty ∨ P = cuspFive := by
  rw [← MeromorphicFunction.order_neg_iff]
  have hneg : ((-1 : ℤ) : WithTop ℤ) < 0 := by exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact (not_le.mpr h) (order_xMero_nonneg_of_ne P hne.1 hne.2)
  · rintro (rfl | rfl)
    · rw [order_xMero_cuspInfty]; exact hneg
    · rw [order_xMero_cuspFive]; exact hneg

/-- **The polar divisor** `[∞] + [5/13]`. -/
def poleDivisor : TauCeti.AlgebraicGeometry.WeilDivisor (Analytic.Curve (Gamma1 13)) :=
  TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint cuspInfty +
    TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint cuspFive

/-- The negative part of the divisor of `xMero` is `-([∞] + [5/13])`. -/
theorem order_xMero_inf_zero (P : Analytic.Curve (Gamma1 13)) :
    MeromorphicFunction.order P xMero ⊓ 0 =
      ((-(TauCeti.AlgebraicGeometry.WeilDivisor.coeff poleDivisor P) : ℤ) : WithTop ℤ) := by
  have hne := cuspInfty_ne_cuspFive
  have hneg : ((-1 : ℤ) : WithTop ℤ) ≤ 0 := by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0)
  by_cases h1 : P = cuspInfty
  · subst h1
    rw [order_xMero_cuspInfty, inf_eq_left.mpr hneg]
    simp [poleDivisor, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hne]
  by_cases h5 : P = cuspFive
  · subst h5
    rw [order_xMero_cuspFive, inf_eq_left.mpr hneg]
    simp [poleDivisor, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hne)]
  · rw [inf_eq_right.mpr (order_xMero_nonneg_of_ne P h1 h5)]
    simp [poleDivisor, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne h1,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne h5]

end Orders

/-! ## 7. The stage endpoint -/

open TauCeti.RiemannSurface (MeromorphicFunction) in
/-- **Stage endpoint: the pole divisor of `x = U13` on the actual `X₁(13)`.**

On `X₁(13) = Analytic.Curve (Gamma1 13)`, the meromorphic function `xMero` with pullback `U13`
has exactly two poles. They are at the distinct cusps `∞` and `5/13 = γ₅ ∞`, and both are
simple. Elsewhere its order is nonnegative, so its polar divisor is `[∞] + [5/13]`. Both cusps
have width one: the normalized cusp data `datumInfty` and `datumFive` represent them, with
scalings `1` and `γ₅⁻¹` and width `1`. The orders are the Laurent orders in their cusp parameters.
`Γ₁(13)` has `12` cusps in all. -/
theorem result :
    cuspInfty ≠ cuspFive ∧
    MeromorphicFunction.order cuspInfty xMero = ((-1 : ℤ) : WithTop ℤ) ∧
    MeromorphicFunction.order cuspFive xMero = ((-1 : ℤ) : WithTop ℤ) ∧
    (∀ P, P ≠ cuspInfty → P ≠ cuspFive → 0 ≤ MeromorphicFunction.order P xMero) ∧
    (∀ P, xMero P = OnePoint.infty ↔ P = cuspInfty ∨ P = cuspFive) ∧
    (∀ P, MeromorphicFunction.order P xMero ⊓ 0 =
      ((-(TauCeti.AlgebraicGeometry.WeilDivisor.coeff poleDivisor P) : ℤ) : WithTop ℤ)) ∧
    ofCusp datumInfty.cuspOrbit = cuspInfty ∧ ofCusp datumFive.cuspOrbit = cuspFive ∧
    datumInfty.scaling = (sl2zToPSL2R 1)⁻¹ ∧ datumFive.scaling = (sl2zToPSL2R γ5)⁻¹ ∧
    datumInfty.width = 1 ∧ datumFive.width = 1 ∧
    meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension datumInfty xCoord) 0 =
      ((-1 : ℤ) : WithTop ℤ) ∧
    meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension datumFive xCoord) 0 =
      ((-1 : ℤ) : WithTop ℤ) ∧
    Nat.card Γ13.CuspOrbit = 12 :=
  ⟨cuspInfty_ne_cuspFive, order_xMero_cuspInfty, order_xMero_cuspFive, order_xMero_nonneg_of_ne,
    xMero_eq_infty_iff, order_xMero_inf_zero, ofCusp_datumInfty, ofCusp_datumFive, rfl, rfl,
    rfl, rfl, laurentOrder_infty, laurentOrder_five, card_cuspOrbit⟩

end

end Paper60.X13ModelWork.CuspDivisor
