import Paper60.IndependentWork.SmallX1Models.Result
import TauCeti.NumberTheory.ModularForms.SiegelFunction.ModularUnit
import TauCeti.Algebra.BigOperators.ZPow
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # Stage `X13Hyperelliptic` (parent P12): the hyperelliptic equation of `X₁(13)` on `ℍ` (partial)

The requested endpoint (an identification of the actual compact curve `X₁(13)` with the
hyperelliptic curve `y² = f₁₃(x)`) is **not** proved, so no declaration named `result` exists.

What is proved here:

* `scale`, `etaProd`: for `N > 0`, integers `aᵢ` and exponents `mᵢ`, the function
  `τ ↦ ∏ g_{(aᵢ/N, 0)}(Nτ)^{mᵢ}` on `ℍ`, with `g` TauCeti's Siegel function. Since
  `g_{(a/N,0)}(Nτ) = -E_a(τ)` for Yang's generalized Dedekind eta function
  `E_a(τ) = q^{N B₂(a/N)/2} ∏_{n ≡ ±a (N), n ≥ 1} (1 - qⁿ)`, these are the usual
  generalized-eta products, which have integral `q`-expansions at `∞`.
* `etaProd_smul_of_mem_Gamma1`: **`Γ₁(N)`-invariance** of `etaProd` on `ℍ` whenever
  `gcd(2,N)·N ∣ ∑ mᵢ aᵢ²` and `12 ∣ ∑ mᵢ`. Proof: `Nγτ = γ'(Nτ)` with
  `γ' = L^c' δ`, `L = (1 0; 1 1)`, `δ ∈ Γ(N)`; `L` fixes the row vectors `(aᵢ/N, 0)` and
  `Γ(N)` acts trivially by TauCeti's Kubert–Lang theorem.
* `U13`, `W13`, `X13`: the three generalized-eta products
  `U = E₄E₆/(E₁E₅)`, `W = E₅E₆²/(E₁²E₂)`, `X = E₄E₆/(E₂E₃)` of level 13, each
  `Γ₁(13)`-invariant (`U13_smul`, `W13_smul`, `X13_smul`).
* `xCoord`, `yCoord := 2W + 1 + U² − U³` and the algebraic bridge `yCoord_sq_sub_f13`:
  `y² − f₁₃(x) = 4 (W² + (1 + U² − U³) W + U − U²)` pointwise.

* `unit_relation` (continuation 2): the **analytic identity**
  `W² + (1 + U² − U³) W + U − U² = 0` at every `τ ∈ ℍ`, hence `yCoord_sq_eq_f13`:
  `yCoord τ ^ 2 = f₁₃ (xCoord τ)` on `ℍ`. Proof (section `Relation`): `Sf = R/V` for an auxiliary
  Siegel unit `V` is a weight-zero modular form for `Γ(13)` (`Sform`): bounded at the cusps
  `γ∞` with `γ₀₀ ≢ ±1 (13)` by a `B₂`-exponent check (`expo_nonneg`), and
  `O(exp(-10π Im w/13))` at the remaining cusps (translates of `∞`) by the product expansion of
  the Siegel functions modulo `x¹⁴` (`norm_Gf_sub_le`) and an explicit polynomial identity
  (`Pol_eq`). So it is constant (`ModularForm.eq_const_of_weight_zero`) and equal to `0`.

Not proved (see `HANDOFF.md`): descent of `x`, `y` to meromorphic functions on
`Analytic.Curve (Gamma1 13)`, their degrees, and generation of the function field, i.e. the
identification of the compact curve with the smooth projective model of `y² = f₁₃(x)`.
-/

namespace Paper60.IndependentWork.X13Hyperelliptic

open TauCeti.ModularForm UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups

noncomputable section

/-- The point `N τ` of the upper half-plane. -/
def scale (N : ℕ) [NeZero N] (τ : ℍ) : ℍ :=
  ⟨(N : ℂ) * τ, by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    simpa using mul_pos hN τ.im_pos⟩

@[simp] theorem coe_scale (N : ℕ) [NeZero N] (τ : ℍ) : (scale N τ : ℂ) = (N : ℂ) * τ := rfl

/-- The row vectors `(aᵢ, 0)`. -/
def row {ι : Type*} (a : ι → ℤ) (i : ι) : Fin 2 → ℤ := ![a i, 0]

/-- The Siegel product `∏ g_{(aᵢ/N, 0)}(w)^{mᵢ}` at a point `w` of `ℍ`. -/
def siegelProd (N : ℕ) {ι : Type*} (s : Finset ι) (a : ι → ℤ) (m : ι → ℤ) (w : ℍ) : ℂ :=
  ∏ i ∈ s, siegelFunction (fun j ↦ (row a i j : ℝ) / N) w ^ m i

/-- **Generalized-eta product** `τ ↦ ∏ g_{(aᵢ/N, 0)}(Nτ)^{mᵢ}`; up to the sign `(-1)^{∑ mᵢ}` this
is `∏ E_{aᵢ}(τ)^{mᵢ}` with Yang's generalized Dedekind eta functions of level `N`. -/
def etaProd (N : ℕ) [NeZero N] {ι : Type*} (s : Finset ι) (a : ι → ℤ) (m : ι → ℤ) (τ : ℍ) : ℂ :=
  siegelProd N s a m (scale N τ)

/-- The lower unipotent matrix `(1 0; k 1)`. -/
def lower (k : ℤ) : SL(2, ℤ) := ⟨!![1, 0; k, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The lower unipotent `(1 0; k 1)` fixes row vectors with vanishing second entry, so it
multiplies a Siegel product of such vectors by `ε^{∑ mᵢ}`; with `12 ∣ ∑ mᵢ` this is `1`. -/
theorem siegelProd_lower_smul (N : ℕ) {ι : Type*} (s : Finset ι) (a : ι → ℤ) (m : ι → ℤ)
    (h12 : (12 : ℤ) ∣ ∑ i ∈ s, m i) (k : ℤ) (w : ℍ) :
    siegelProd N s a m (lower k • w) = siegelProd N s a m w := by
  obtain ⟨ε, hε12, hε⟩ := exists_siegelFunction_smul_eq_mul (lower k)
  have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε12
  have hfix : ∀ i, (fun j ↦ (row a i j : ℝ) / N) ᵥ*
      ((lower k : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.castRingHom ℝ)) = fun j ↦ (row a i j : ℝ) / N := by
    intro i
    ext j
    fin_cases j <;> simp [row, lower, vecMul, dotProduct, Fin.sum_univ_two]
  unfold siegelProd
  simp_rw [hε, hfix, mul_zpow]
  rw [Finset.prod_mul_distrib,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit s (IsUnit.mk0 ε hε0)]
  obtain ⟨t, ht⟩ := h12
  rw [ht, _root_.zpow_mul, show ((12 : ℤ)) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast, hε12,
    _root_.one_zpow, one_mul]

/-- `Γ(N)` acts trivially on the Siegel product (Kubert–Lang, from TauCeti). -/
theorem siegelProd_smul_of_mem_Gamma (N : ℕ) {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (m : ι → ℤ) (h₀ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i ^ 2)
    (h12 : (12 : ℤ) ∣ ∑ i ∈ s, m i) {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma N) (w : ℍ) :
    siegelProd N s a m (δ • w) = siegelProd N s a m w := by
  have := prod_siegelFunction_div_zpow_smul_of_mem_Gamma (N := N) s (row a) m
    (by simpa [row] using h₀) (by simp [row]) (by simp [row])
    (dvd_mul_of_dvd_right h12 _) hδ w
  simpa [siegelProd] using this

/-- **`Γ₁(N)`-invariance of generalized-eta products.** -/
theorem etaProd_smul_of_mem_Gamma1 (N : ℕ) [NeZero N] {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (m : ι → ℤ) (h₀ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i ^ 2)
    (h12 : (12 : ℤ) ∣ ∑ i ∈ s, m i) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) (τ : ℍ) :
    etaProd N s a m (γ • τ) = etaProd N s a m τ := by
  obtain ⟨h00, h11, h10⟩ := (Gamma1_mem N γ).mp hγ
  obtain ⟨k, hk⟩ : (N : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h10
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h
  -- `δ = L⁻ᵏ γ'` with `γ' = (a, N b; k, d)`.
  let δ : SL(2, ℤ) := ⟨!![γ 0 0, N * γ 0 1; k - k * γ 0 0, γ 1 1 - k * N * γ 0 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination hdet + (γ 0 1) * hk⟩
  have hδ : δ ∈ Gamma N := by
    rw [Gamma_mem]
    refine ⟨by simpa [δ] using h00, by simp [δ], ?_, ?_⟩
    · simp only [δ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero]
      push_cast
      rw [h00]; ring
    · simp only [δ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      rw [h11, ZMod.natCast_self]; ring
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, N * γ 0 1; k, γ 1 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination hdet + (γ 0 1) * hk⟩
  have hprod : lower k * δ = γ' := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [lower, δ, γ', Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hscale : scale N (γ • τ) = lower k • (δ • scale N τ) := by
    rw [← mul_smul, hprod]
    apply UpperHalfPlane.ext
    rw [coe_scale, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
    simp [γ', hk]
    ring
  unfold etaProd
  rw [hscale, siegelProd_lower_smul N s a m h12,
    siegelProd_smul_of_mem_Gamma N s a m h₀ h12 hδ]

/-! ## The three level-13 units -/

/-- `E₁, …, E₆` indices. -/
def idx : Fin 6 → ℤ := ![1, 2, 3, 4, 5, 6]

/-- Exponents of `U = E₄ E₆ / (E₁ E₅)`. -/
def eU : Fin 6 → ℤ := ![-1, 0, 0, 1, -1, 1]
/-- Exponents of `W = E₅ E₆² / (E₁² E₂)`. -/
def eW : Fin 6 → ℤ := ![-2, -1, 0, 0, 1, 2]
/-- Exponents of `X = E₄ E₆ / (E₂ E₃)`. -/
def eX : Fin 6 → ℤ := ![0, -1, -1, 1, 0, 1]

def U13 : ℍ → ℂ := etaProd 13 Finset.univ idx eU
def W13 : ℍ → ℂ := etaProd 13 Finset.univ idx eW
def X13 : ℍ → ℂ := etaProd 13 Finset.univ idx eX

theorem U13_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 13) (τ : ℍ) : U13 (γ • τ) = U13 τ :=
  etaProd_smul_of_mem_Gamma1 13 _ _ _ (by decide) (by decide) hγ τ

theorem W13_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 13) (τ : ℍ) : W13 (γ • τ) = W13 τ :=
  etaProd_smul_of_mem_Gamma1 13 _ _ _ (by decide) (by decide) hγ τ

theorem X13_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 13) (τ : ℍ) : X13 (γ • τ) = X13 τ :=
  etaProd_smul_of_mem_Gamma1 13 _ _ _ (by decide) (by decide) hγ τ

/-! ## The proposed hyperelliptic coordinates -/

/-- Proposed `x`-coordinate: `x = U`. -/
def xCoord : ℍ → ℂ := U13
/-- Proposed `y`-coordinate: `y = 2W + 1 + U² − U³`. -/
def yCoord (τ : ℍ) : ℂ := 2 * W13 τ + 1 + U13 τ ^ 2 - U13 τ ^ 3

theorem xCoord_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 13) (τ : ℍ) :
    xCoord (γ • τ) = xCoord τ := U13_smul hγ τ

theorem yCoord_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 13) (τ : ℍ) :
    yCoord (γ • τ) = yCoord τ := by
  simp only [yCoord, U13_smul hγ, W13_smul hγ]

/-- Algebraic bridge: the hyperelliptic equation for `(xCoord, yCoord)` is equivalent to the
unit relation `W² + (1 + U² − U³) W + U − U² = 0`. -/
theorem yCoord_sq_sub_f13 (τ : ℍ) :
    yCoord τ ^ 2 - SmallX1Models.f13 (xCoord τ) =
      4 * (W13 τ ^ 2 + (1 + U13 τ ^ 2 - U13 τ ^ 3) * W13 τ + U13 τ - U13 τ ^ 2) := by
  simp only [yCoord, xCoord, SmallX1Models.f13]
  ring

theorem yCoord_sq_eq_f13_iff (τ : ℍ) :
    yCoord τ ^ 2 = SmallX1Models.f13 (xCoord τ) ↔
      W13 τ ^ 2 + (1 + U13 τ ^ 2 - U13 τ ^ 3) * W13 τ + U13 τ - U13 τ ^ 2 = 0 := by
  rw [← sub_eq_zero, yCoord_sq_sub_f13]
  simp

/-! ## The relation `W² + (1 + U² − U³) W + U − U² = 0` on the upper half-plane

We work in the variable `w = 13 τ` and write `g_a = g_{(a/13, 0)}` (`sg a`). Strategy:

1. `Sf := R / V`, with `R` the relation and `V = g₁³ g₃ / (g₂ g₅² g₆)` an auxiliary Siegel unit,
   equals `∑ⱼ ±∏ₐ g_a^{nⱼₐ}` (`Sf_eq_div`).
2. `Sf` is holomorphic and `Γ(13)`-invariant.
3. At a cusp `γ ∞` with `γ₀₀ ≢ ±1 (13)`, each monomial is `O(1)` (exponent check `expo_nonneg`
   with the second Bernoulli polynomial, from `TauCeti.ModularForm.isBigO_siegelFunction_zpow`).
4. If `γ₀₀ ≡ ±1`, `Sf (γ w) = Sf (w + b)`. At `∞`, the product expansions of the `g_a` modulo
   `x¹⁴` (`x = e^{2π i w/13}`, `norm_Gf_sub_le`) and an explicit polynomial identity
   (`Pol_eq`) give `Sf = O(exp (-10π Im w / 13))`.
5. So `Sf` is a weight-zero modular form for `Γ(13)`, hence constant (Mathlib), hence `0`. -/

section Relation

open Asymptotics Filter
open scoped Real Topology Manifold ModularForm

/-- The parameter `(a/13, 0)`. -/
def rv (a : ℤ) : Fin 2 → ℝ := ![(a : ℝ) / 13, 0]

/-- The Siegel function `g_{(a/13, 0)}` on `ℍ`. -/
def sg (a : ℤ) (w : ℍ) : ℂ := siegelFunction (rv a) w

theorem rv_ne_intCast {a : ℤ} (ha : ¬ (13 : ℤ) ∣ a) (s : Fin 2 → ℤ) :
    rv a ≠ fun i ↦ (s i : ℝ) := by
  intro h
  have h0 := congrFun h 0
  simp only [rv, Matrix.cons_val_zero] at h0
  apply ha
  refine ⟨s 0, ?_⟩
  have : (a : ℝ) = 13 * (s 0 : ℝ) := by rw [← h0]; ring
  exact_mod_cast this

theorem sg_ne_zero {a : ℤ} (ha : ¬ (13 : ℤ) ∣ a) (w : ℍ) : sg a w ≠ 0 :=
  siegelFunction_ne_zero (rv_ne_intCast ha) (by simpa using w.im_pos)

theorem siegelProd_eq {ι : Type*} (s : Finset ι) (a m : ι → ℤ) (w : ℍ) :
    siegelProd 13 s a m w = ∏ i ∈ s, sg (a i) w ^ m i := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : (fun j ↦ (row a i j : ℝ) / ((13 : ℕ) : ℝ)) = rv (a i) := by
    ext j; fin_cases j <;> simp [row, rv]
  rw [sg, ← this]

/-- Siegel products of the vectors `(aᵢ, 0)` are invariant under every `γ ≡ (1 0; * 1) mod N`. -/
theorem siegelProd_smul_of_cong (N : ℕ) {ι : Type*} (s : Finset ι) (a m : ι → ℤ)
    (h₀ : ((Nat.gcd 2 N * N : ℕ) : ℤ) ∣ ∑ i ∈ s, m i * a i ^ 2)
    (h12 : (12 : ℤ) ∣ ∑ i ∈ s, m i) {γ : SL(2, ℤ)}
    (h00 : ((γ 0 0 : ℤ) : ZMod N) = 1) (h01 : ((γ 0 1 : ℤ) : ZMod N) = 0)
    (h11 : ((γ 1 1 : ℤ) : ZMod N) = 1) (w : ℍ) :
    siegelProd N s a m (γ • w) = siegelProd N s a m w := by
  have hδ : lower (-γ 1 0) * γ ∈ Gamma N := by
    rw [Gamma_mem]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [lower, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    refine ⟨by rw [h00]; ring, by rw [h01]; ring, by rw [h00]; ring, by rw [h01, h11]; ring⟩
  have hγ : γ = lower (γ 1 0) * (lower (-γ 1 0) * γ) := by
    rw [← mul_assoc]
    have : lower (γ 1 0) * lower (-γ 1 0) = 1 := by
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, one_mul]
  conv_lhs => rw [hγ]
  rw [mul_smul, siegelProd_lower_smul N s a m h12,
    siegelProd_smul_of_mem_Gamma N s a m h₀ h12 hδ]

/-- Exponents of the auxiliary unit `V = g₁³ g₃ / (g₂ g₅² g₆)`. -/
def eV : Fin 6 → ℤ := ![3, -1, 1, 0, -2, -1]

/-- `U`, `W`, `V` in the variable `w = 13 τ`. -/
def Ut (w : ℍ) : ℂ := siegelProd 13 Finset.univ idx eU w
def Wt (w : ℍ) : ℂ := siegelProd 13 Finset.univ idx eW w
def Vt (w : ℍ) : ℂ := siegelProd 13 Finset.univ idx eV w

/-- The relation polynomial `R(u, v) = v² + (1 + u² − u³) v + u − u²`. -/
def relPoly (u v : ℂ) : ℂ := v ^ 2 + (1 + u ^ 2 - u ^ 3) * v + u - u ^ 2

def Rt (w : ℍ) : ℂ := relPoly (Ut w) (Wt w)

theorem U13_eq (τ : ℍ) : U13 τ = Ut (scale 13 τ) := rfl
theorem W13_eq (τ : ℍ) : W13 τ = Wt (scale 13 τ) := rfl

section Invariance

variable {γ : SL(2, ℤ)}

theorem Rt_smul_of_cong (h00 : ((γ 0 0 : ℤ) : ZMod 13) = 1) (h01 : ((γ 0 1 : ℤ) : ZMod 13) = 0)
    (h11 : ((γ 1 1 : ℤ) : ZMod 13) = 1) (w : ℍ) : Rt (γ • w) = Rt w := by
  simp only [Rt, Ut, Wt,
    siegelProd_smul_of_cong 13 Finset.univ idx eU (by decide) (by decide) h00 h01 h11,
    siegelProd_smul_of_cong 13 Finset.univ idx eW (by decide) (by decide) h00 h01 h11]

theorem Vt_smul_of_cong (h00 : ((γ 0 0 : ℤ) : ZMod 13) = 1) (h01 : ((γ 0 1 : ℤ) : ZMod 13) = 0)
    (h11 : ((γ 1 1 : ℤ) : ZMod 13) = 1) (w : ℍ) : Vt (γ • w) = Vt w :=
  siegelProd_smul_of_cong 13 Finset.univ idx eV (by decide) (by decide) h00 h01 h11 w

theorem Rt_smul_of_mem_Gamma (hγ : γ ∈ Gamma 13) (w : ℍ) : Rt (γ • w) = Rt w := by
  simp only [Rt, Ut, Wt,
    siegelProd_smul_of_mem_Gamma 13 Finset.univ idx eU (by decide) (by decide) hγ,
    siegelProd_smul_of_mem_Gamma 13 Finset.univ idx eW (by decide) (by decide) hγ]

theorem Vt_smul_of_mem_Gamma (hγ : γ ∈ Gamma 13) (w : ℍ) : Vt (γ • w) = Vt w :=
  siegelProd_smul_of_mem_Gamma 13 Finset.univ idx eV (by decide) (by decide) hγ w

end Invariance

/-! ### `R / V` as a sum of Siegel monomials -/

/-- `bvals a = a + 1`. -/
def bvals : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 6]

theorem idx_eq (a : Fin 6) : idx a = (bvals a : ℤ) := by fin_cases a <;> rfl

theorem idx_not_dvd (a : Fin 6) : ¬ (13 : ℤ) ∣ idx a := by
  fin_cases a <;> simp [idx] <;> norm_num

/-- The six monomials of `R · g₁⁵ g₂² g₅²`: exponents, signs and `x`-shifts at `∞`. -/
def kmat : Fin 6 → Fin 6 → ℕ :=
  ![![1, 0, 0, 0, 4, 4], ![3, 1, 0, 0, 3, 2], ![1, 1, 0, 2, 1, 4], ![0, 1, 0, 3, 0, 5],
    ![4, 2, 0, 1, 1, 1], ![3, 2, 0, 2, 0, 2]]
def sgnv : Fin 6 → ℤ := ![1, 1, 1, -1, 1, -1]
def nexp : Fin 6 → ℕ := ![0, 3, 1, 0, 5, 4]
/-- Exponents of `V · g₁⁵ g₂² g₅² = g₁⁸ g₂ g₃ / g₆`. -/
def dvec : Fin 6 → ℤ := ![8, 1, 1, 0, 0, -1]
def nmat (j a : Fin 6) : ℤ := (kmat j a : ℤ) - dvec a

/-- `R / V` as an explicit sum of Siegel monomials. -/
def Sf (w : ℍ) : ℂ := ∑ j : Fin 6, (sgnv j : ℂ) * ∏ a : Fin 6, sg (idx a) w ^ nmat j a

def Qf (w : ℍ) : ℂ := ∑ j : Fin 6, (sgnv j : ℂ) * ∏ a : Fin 6, sg (idx a) w ^ kmat j a
def Dinv (w : ℍ) : ℂ := ∏ a : Fin 6, sg (idx a) w ^ (-dvec a)

theorem Sf_eq_mul (w : ℍ) : Sf w = Qf w * Dinv w := by
  rw [Sf, Qf, Dinv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun a _ ↦ ?_)
  rw [nmat, sub_eq_add_neg, zpow_add₀ (sg_ne_zero (idx_not_dvd a) w), zpow_natCast]

theorem Sf_eq_div (w : ℍ) : Sf w = Rt w / Vt w := by
  have h1 : sg 1 w ≠ 0 := sg_ne_zero (by norm_num) w
  have h2 : sg 2 w ≠ 0 := sg_ne_zero (by norm_num) w
  have h3 : sg 3 w ≠ 0 := sg_ne_zero (by norm_num) w
  have h4 : sg 4 w ≠ 0 := sg_ne_zero (by norm_num) w
  have h5 : sg 5 w ≠ 0 := sg_ne_zero (by norm_num) w
  have h6 : sg 6 w ≠ 0 := sg_ne_zero (by norm_num) w
  simp only [Sf, Rt, relPoly, Ut, Wt, Vt, siegelProd_eq, Fin.sum_univ_six, Fin.prod_univ_six,
    nmat, kmat, sgnv, dvec, eU, eW, eV, idx, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons]
  norm_num
  field_simp
  ring

theorem Vt_ne_zero (w : ℍ) : Vt w ≠ 0 := by
  rw [Vt, siegelProd_eq]
  exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ zpow_ne_zero _ (sg_ne_zero (idx_not_dvd a) w)

theorem Sf_smul_of_mem_Gamma {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma 13) (w : ℍ) :
    Sf (γ • w) = Sf w := by
  rw [Sf_eq_div, Sf_eq_div, Rt_smul_of_mem_Gamma hγ, Vt_smul_of_mem_Gamma hγ]

theorem Sf_smul_of_cong {γ : SL(2, ℤ)} (h00 : ((γ 0 0 : ℤ) : ZMod 13) = 1)
    (h01 : ((γ 0 1 : ℤ) : ZMod 13) = 0) (h11 : ((γ 1 1 : ℤ) : ZMod 13) = 1) (w : ℍ) :
    Sf (γ • w) = Sf w := by
  rw [Sf_eq_div, Sf_eq_div, Rt_smul_of_cong h00 h01 h11, Vt_smul_of_cong h00 h01 h11]

theorem mdifferentiable_Sf : MDiff Sf := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hd : ∀ (a : Fin 6) (m : ℤ),
      DifferentiableOn ℂ (fun z : ℂ ↦ siegelFunction (rv (idx a)) z ^ m) {z | 0 < z.im} :=
    fun a m ↦ (differentiableOn_siegelFunction _).zpow
      (.inl fun z hz ↦ siegelFunction_ne_zero (rv_ne_intCast (idx_not_dvd a)) hz)
  have hj : ∀ j : Fin 6, DifferentiableOn ℂ (fun z : ℂ ↦ (sgnv j : ℂ) *
      ∏ a : Fin 6, siegelFunction (rv (idx a)) z ^ nmat j a) {z | 0 < z.im} := by
    intro j
    have hp : DifferentiableOn ℂ (fun z : ℂ ↦
        ∏ a : Fin 6, siegelFunction (rv (idx a)) z ^ nmat j a) {z | 0 < z.im} :=
      DifferentiableOn.fun_finsetProd fun a _ ↦ hd a (nmat j a)
    exact hp.const_mul _
  have hs : DifferentiableOn ℂ (fun z : ℂ ↦ ∑ j : Fin 6, (sgnv j : ℂ) *
      ∏ a : Fin 6, siegelFunction (rv (idx a)) z ^ nmat j a) {z | 0 < z.im} :=
    DifferentiableOn.fun_sum fun j _ ↦ hj j
  refine hs.congr fun z hz ↦ ?_
  simp [Sf, sg, Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-! ### Growth at the cusps `γ ∞` -/

theorem vecMul_rv_ne_intCast {b : ℤ} (hb1 : 1 ≤ b) (hb6 : b ≤ 6) (γ : SL(2, ℤ))
    (s : Fin 2 → ℤ) :
    rv b ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) ≠ fun i ↦ (s i : ℝ) := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [rv, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
  have e0 : b * γ 0 0 = 13 * s 0 := by
    have : (b : ℝ) * γ 0 0 = 13 * s 0 := by rw [← h0]; ring
    exact_mod_cast this
  have e1 : b * γ 0 1 = 13 * s 1 := by
    have : (b : ℝ) * γ 0 1 = 13 * s 1 := by rw [← h1]; ring
    exact_mod_cast this
  have hp : Prime (13 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hb : ¬ (13 : ℤ) ∣ b := by omega
  obtain ⟨u, hu⟩ := (hp.dvd_or_dvd ⟨s 0, e0⟩).resolve_left hb
  obtain ⟨v, hv⟩ := (hp.dvd_or_dvd ⟨s 1, e1⟩).resolve_left hb
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h
  have : (13 : ℤ) ∣ 1 :=
    ⟨u * γ 1 1 - v * γ 1 0, by linear_combination -hdet + (γ 1 1) * hu - (γ 1 0) * hv⟩
  norm_num at this

theorem fract_intCast_div_thirteen (n : ℤ) :
    Int.fract ((n : ℝ) / 13) = ((n % 13 : ℤ) : ℝ) / 13 := by
  rw [Int.fract_eq_iff]
  have h0 : (0 : ℤ) ≤ n % 13 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 13 < 13 := Int.emod_lt_of_pos n (by norm_num)
  refine ⟨by positivity, ?_, n / 13, ?_⟩
  · rw [div_lt_one (by norm_num)]; exact_mod_cast h1
  · have h' : (n : ℝ) = ((n % 13 : ℤ) : ℝ) + 13 * ((n / 13 : ℤ) : ℝ) := by
      rw [Int.emod_def]; push_cast; ring
    rw [h']; ring

/-- **Growth of a Siegel monomial at the cusp `γ ∞`.** -/
theorem prod_sg_smul_isBigO (γ : SL(2, ℤ)) (n : Fin 6 → ℤ) :
    (fun w : ℍ ↦ ∏ a : Fin 6, sg (idx a) (γ • w) ^ n a) =O[atImInfty]
      fun w ↦ Real.exp (-(π * ∑ a : Fin 6, (n a : ℝ) *
        bernoulliFun 2 (((idx a * γ 0 0 % 13 : ℤ) : ℝ) / 13)) * w.im) := by
  obtain ⟨ε, hε12, hε⟩ := exists_siegelFunction_smul_eq_mul γ
  set M := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε12
  have hfun : (fun w : ℍ ↦ ∏ a : Fin 6, sg (idx a) (γ • w) ^ n a) =
      fun w : ℍ ↦ ε ^ (∑ a, n a) * ∏ a : Fin 6, siegelFunction (rv (idx a) ᵥ* M) (w : ℂ) ^ n a := by
    funext w
    simp only [sg, hε, mul_zpow, Finset.prod_mul_distrib]
    rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (IsUnit.mk0 ε hε0)]
  have hidx : ∀ a : Fin 6, 1 ≤ idx a ∧ idx a ≤ 6 := by decide
  have h0 : ∀ a : Fin 6,
      Int.fract ((rv (idx a) ᵥ* M) 0) = ((idx a * γ 0 0 % 13 : ℤ) : ℝ) / 13 := by
    intro a
    rw [← fract_intCast_div_thirteen]
    congr 1
    simp [rv, M, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  have hterm : ∀ a ∈ (Finset.univ : Finset (Fin 6)),
      (fun w : ℍ ↦ siegelFunction (rv (idx a) ᵥ* M) w ^ n a) =O[atImInfty]
      fun w ↦ Real.exp (-(π * n a * bernoulliFun 2 (((idx a * γ 0 0 % 13 : ℤ) : ℝ) / 13)) *
        w.im) := by
    intro a _
    have := isBigO_siegelFunction_zpow (vecMul_rv_ne_intCast (hidx a).1 (hidx a).2 γ) (n a)
    rwa [h0] at this
  rw [hfun]
  refine ((IsBigO.finsetProd hterm).const_mul_left _).congr_right fun w ↦ ?_
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- The `B₂`-exponent check at the cusp classes `t ≢ ±1 (mod 13)`. -/
theorem expo_nonneg (j : Fin 6) (t : ℤ) (ht0 : 0 ≤ t) (ht : t < 13) (h1 : t ≠ 1)
    (h12 : t ≠ 12) :
    0 ≤ ∑ a : Fin 6, (nmat j a : ℝ) * bernoulliFun 2 (((idx a * t % 13 : ℤ) : ℝ) / 13) := by
  simp only [Fin.sum_univ_six, bernoulliFun_two]
  interval_cases t <;> (try omega) <;> fin_cases j <;> norm_num [nmat, kmat, dvec, idx]

theorem exp_neg_mul_im_le_one {E : ℝ} (hE : 0 ≤ E) (w : ℍ) : Real.exp (-(π * E) * w.im) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hE)) w.im_pos.le)

set_option maxHeartbeats 1000000 in
theorem Sf_smul_isBigO_one {γ : SL(2, ℤ)} (h1 : γ 0 0 % 13 ≠ 1) (h12 : γ 0 0 % 13 ≠ 12) :
    (fun w : ℍ ↦ Sf (γ • w)) =O[atImInfty] (fun _ ↦ (1 : ℝ)) := by
  have hmod : ∀ a : Fin 6, idx a * γ 0 0 % 13 = idx a * (γ 0 0 % 13) % 13 := fun a ↦ by
    rw [Int.mul_emod, Int.mul_emod (idx a) (γ 0 0 % 13), Int.emod_emod]
  have ht0 : 0 ≤ γ 0 0 % 13 := Int.emod_nonneg _ (by norm_num)
  have ht : γ 0 0 % 13 < 13 := Int.emod_lt_of_pos _ (by norm_num)
  have hS : (fun w : ℍ ↦ Sf (γ • w)) = fun w ↦
      ∑ j : Fin 6, (sgnv j : ℂ) * ∏ a : Fin 6, sg (idx a) (γ • w) ^ nmat j a := rfl
  rw [hS]
  refine IsBigO.fun_sum fun j _ ↦ IsBigO.const_mul_left ?_ _
  have hE : 0 ≤ ∑ a : Fin 6, (nmat j a : ℝ) *
      bernoulliFun 2 (((idx a * γ 0 0 % 13 : ℤ) : ℝ) / 13) :=
    (expo_nonneg j _ ht0 ht h1 h12).trans_eq (Finset.sum_congr rfl fun a _ ↦ by rw [hmod a])
  refine (prod_sg_smul_isBigO γ (nmat j)).trans (IsBigO.of_bound 1 (.of_forall fun w ↦ ?_))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, one_mul]
  exact exp_neg_mul_im_le_one hE w

theorem intCast_zmod_of_emod {n r : ℤ} (h : n % 13 = r) : ((n : ℤ) : ZMod 13) = (r : ZMod 13) := by
  have := ZMod.intCast_mod n 13
  push_cast at this
  rw [← this, h]

/-- At the cusps `γ ∞` with `γ₀₀ ≡ 1 (13)`, `Sf ∘ γ` is a translate of `Sf`. -/
theorem Sf_smul_eq_of_mod_one {γ : SL(2, ℤ)} (h : γ 0 0 % 13 = 1) (w : ℍ) :
    Sf (γ • w) = Sf ((ModularGroup.T ^ (γ 0 1)) • w) := by
  set b := γ 0 1 with hb
  set δ := γ * ModularGroup.T ^ (-b) with hδ
  have hγ : γ = δ * ModularGroup.T ^ b := by
    rw [hδ, mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h
  have hδc : (δ : Matrix (Fin 2) (Fin 2) ℤ) = (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, -b; 0, 1] := by
    rw [hδ, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
  have hd00 : δ 0 0 = γ 0 0 := by
    rw [hδc]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hd01 : δ 0 1 = γ 0 1 - γ 0 0 * b := by
    rw [hδc]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hd11 : δ 1 1 = γ 1 1 - γ 1 0 * b := by
    rw [hδc]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hz : ((γ 0 0 : ℤ) : ZMod 13) = 1 := by simpa using intCast_zmod_of_emod h
  have hdetz : ((γ 0 0 : ℤ) : ZMod 13) * γ 1 1 - (γ 0 1 : ZMod 13) * γ 1 0 = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 13) hdet
  have h00 : ((δ 0 0 : ℤ) : ZMod 13) = 1 := by rw [hd00, hz]
  have h01 : ((δ 0 1 : ℤ) : ZMod 13) = 0 := by rw [hd01]; push_cast; rw [hz, hb]; ring
  have h11 : ((δ 1 1 : ℤ) : ZMod 13) = 1 := by
    rw [hd11]; push_cast; rw [hz] at hdetz; rw [hb]; linear_combination hdetz
  conv_lhs => rw [hγ]
  rw [mul_smul, Sf_smul_of_cong h00 h01 h11]

/-! ### The expansion at `∞` -/

/-- `exp (-(κ Im w))` tends to `0` at `i∞` for `κ > 0`. -/
theorem tendsto_exp_neg_mul_im {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun w : ℍ ↦ Real.exp (-κ * w.im)) atImInfty (𝓝 0) := by
  have him : Tendsto (fun w : ℍ ↦ w.im) atImInfty atTop := tendsto_comap
  have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (him.const_mul_atTop hκ)
  refine this.congr fun w ↦ ?_
  simp [neg_mul]

/-- The local parameter `x = e^{2π i w / 13}`. -/
def xq (z : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * (((1 / 13 : ℝ) : ℂ) * z))

theorem xq_pow (z : ℂ) (m : ℕ) :
    xq z ^ m = Complex.exp (2 * π * Complex.I * (((m / 13 : ℝ) : ℂ) * z)) := by
  rw [xq, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

theorem norm_exp_two_pi_I_mul (c : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * π * Complex.I * ((c : ℂ) * z))‖ = Real.exp (-(2 * π * c * z.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]; ring

theorem norm_xq (w : ℍ) : ‖xq w‖ = Real.exp (-(2 * π / 13) * w.im) := by
  rw [xq, norm_exp_two_pi_I_mul, UpperHalfPlane.coe_im]; congr 1; ring

theorem tendsto_norm_xq : Tendsto (fun w : ℍ ↦ ‖xq w‖) atImInfty (𝓝 0) := by
  simp_rw [norm_xq]
  exact tendsto_exp_neg_mul_im (by positivity)

theorem eventually_norm_xq_le : ∀ᶠ w : ℍ in atImInfty, ‖xq (w : ℂ)‖ ≤ 1 / 2 :=
  tendsto_norm_xq.eventually (eventually_le_nhds (by norm_num))

/-- The finite part `(1 - x^a)(1 - x^{13-a})` of the product expansion of `g_a`. -/
def pf (a : ℕ) (x : ℂ) : ℂ := (1 - x ^ a) * (1 - x ^ (13 - a))

/-- The product part of `g_{(a/13,0)}(z)`, written in `x = xq z`. -/
def Gf (a : ℕ) (z : ℂ) : ℂ :=
  (1 - xq z ^ a) * ((∏' n : ℕ, (1 - (xq z ^ 13) ^ (n + 1) * xq z ^ a)) *
    ∏' n : ℕ, (1 - (xq z ^ 13) ^ (n + 1) * (xq z ^ a)⁻¹))

/-- The exponential prefactor `e^{π i B₂(a/13) z}` of `g_{(a/13,0)}(z)`. -/
def ea (a : ℕ) (z : ℂ) : ℂ := Complex.exp (π * Complex.I * (bernoulliFun 2 ((a : ℝ) / 13) : ℂ) * z)

theorem sg_eq (a : ℕ) (w : ℍ) : sg a w = -ea a w * Gf a w := by
  have hy : Complex.exp (2 * π * Complex.I * ((rv a 0 : ℂ) * (w : ℂ) + (rv a 1 : ℂ))) =
      xq w ^ a := by
    rw [xq_pow]; congr 1; simp [rv]
  have hq : Complex.exp (2 * π * Complex.I * (w : ℂ)) = xq w ^ 13 := by
    rw [xq_pow]; congr 1; push_cast; ring
  have hc : Complex.exp (π * Complex.I * (rv a 1 : ℂ) * ((rv a 0 : ℂ) - 1)) = 1 := by simp [rv]
  have hb : Complex.exp (π * Complex.I * (bernoulliFun 2 (rv a 0) : ℂ) * (w : ℂ)) = ea a w := by
    simp [rv, ea]
  rw [sg, siegelFunction_eq_mul_tprod_mul_tprod _ (by simpa using w.im_pos), hc, hb,
    Complex.exp_neg, hy, hq, Gf]
  ring

theorem Gf_eq (a : ℕ) (ha : a ≤ 13) (z : ℂ) :
    Gf a z = (1 - xq z ^ a) * ((∏' n : ℕ, (1 - xq z ^ (13 * n + 13 + a))) *
      ∏' n : ℕ, (1 - xq z ^ (13 * n + 13 - a))) := by
  have hx0 : xq z ≠ 0 := Complex.exp_ne_zero _
  have hP : ∏' n : ℕ, (1 - (xq z ^ 13) ^ (n + 1) * xq z ^ a) =
      ∏' n : ℕ, (1 - xq z ^ (13 * n + 13 + a)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, ← pow_add, show 13 * (n + 1) + a = 13 * n + 13 + a by ring]
  have hQ : ∏' n : ℕ, (1 - (xq z ^ 13) ^ (n + 1) * (xq z ^ a)⁻¹) =
      ∏' n : ℕ, (1 - xq z ^ (13 * n + 13 - a)) := by
    refine tprod_congr fun n ↦ ?_
    have : (xq z ^ 13) ^ (n + 1) = xq z ^ (13 * n + 13 - a) * xq z ^ a := by
      rw [← pow_mul, ← pow_add, show 13 * n + 13 - a + a = 13 * (n + 1) by omega]
    rw [this, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), mul_one]
  rw [Gf, hP, hQ]

theorem norm_tprod_one_add_sub_one_le {f : ℕ → ℂ} (hf : Summable fun n ↦ ‖f n‖) :
    ‖∏' n, (1 + f n) - 1‖ ≤ Real.exp (∑' n, ‖f n‖) - 1 := by
  have hm : Multipliable fun n ↦ 1 + f n := multipliable_one_add_of_summable hf
  refine le_of_tendsto' ((continuous_norm.tendsto _).comp
    (hm.hasProd.tendsto_prod_nat.sub_const 1)) fun n ↦ ?_
  refine ((Finset.range n).norm_prod_one_add_sub_one_le f).trans ?_
  gcongr
  exact hf.sum_le_tsum _ (fun i _ ↦ norm_nonneg _)

/-- **Tail estimate.** If `‖c n‖ ≤ ‖x‖^{14+n}` and `‖x‖ ≤ 1/2`, then
`‖∏ (1 - c n) - 1‖ ≤ 4 ‖x‖¹⁴`. -/
theorem norm_tprod_one_sub_sub_one_le {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) {c : ℕ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ ‖x‖ ^ (14 + n)) :
    ‖∏' n, (1 - c n) - 1‖ ≤ 4 * ‖x‖ ^ 14 := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hgeo : HasSum (fun n ↦ ‖x‖ ^ (14 + n)) (‖x‖ ^ 14 * (1 - ‖x‖)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (‖x‖ ^ 14)
    simpa [pow_add] using this
  have hs : Summable fun n ↦ ‖-c n‖ := by
    simp only [norm_neg]
    exact hgeo.summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hc
  have h2 : (1 - ‖x‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hpow : ‖x‖ ^ 14 ≤ (1 / 2) ^ 14 := pow_le_pow_left₀ hx0 hx 14
  have hsum : ∑' n, ‖-c n‖ ≤ 2 * ‖x‖ ^ 14 := by
    calc ∑' n, ‖-c n‖ ≤ ∑' n, ‖x‖ ^ (14 + n) := by
          simp only [norm_neg]
          exact (hs.congr fun n ↦ norm_neg _).tsum_le_tsum hc hgeo.summable
      _ = ‖x‖ ^ 14 * (1 - ‖x‖)⁻¹ := hgeo.tsum_eq
      _ ≤ ‖x‖ ^ 14 * 2 := by gcongr
      _ = 2 * ‖x‖ ^ 14 := by ring
  have hnn : 0 ≤ ∑' n, ‖-c n‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  have hle1 : |∑' n, ‖-c n‖| ≤ 1 := by
    rw [abs_of_nonneg hnn]; norm_num at hpow; linarith
  have h1 := norm_tprod_one_add_sub_one_le hs
  simp only [← sub_eq_add_neg] at h1
  calc ‖∏' n, (1 - c n) - 1‖ ≤ Real.exp (∑' n, ‖-c n‖) - 1 := h1
    _ ≤ |Real.exp (∑' n, ‖-c n‖) - 1| := le_abs_self _
    _ ≤ 2 * |∑' n, ‖-c n‖| := Real.abs_exp_sub_one_le hle1
    _ ≤ 4 * ‖x‖ ^ 14 := by rw [abs_of_nonneg hnn]; linarith

theorem norm_one_sub_pow_le {x : ℂ} (hx : ‖x‖ ≤ 1) (m : ℕ) : ‖1 - x ^ m‖ ≤ 2 := by
  calc ‖1 - x ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖x ^ m‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by
      rw [norm_one, norm_pow]; gcongr; exact pow_le_one₀ (norm_nonneg _) hx
    _ = 2 := by norm_num

theorem norm_pf_le {x : ℂ} (hx : ‖x‖ ≤ 1) (a : ℕ) : ‖pf a x‖ ≤ 4 := by
  rw [pf, norm_mul]
  calc ‖1 - x ^ a‖ * ‖1 - x ^ (13 - a)‖ ≤ 2 * 2 :=
        mul_le_mul (norm_one_sub_pow_le hx a) (norm_one_sub_pow_le hx _) (norm_nonneg _)
          (by norm_num)
    _ = 4 := by norm_num

/-- **The product expansion of `g_{(a/13,0)}` to relative order `x¹⁴`.** -/
theorem norm_Gf_sub_le {a : ℕ} (ha1 : 1 ≤ a) (ha6 : a ≤ 6) {z : ℂ} (hz : ‖xq z‖ ≤ 1 / 2) :
    ‖Gf a z - pf a (xq z)‖ ≤ 96 * ‖xq z‖ ^ 14 := by
  set x := xq z with hxdef
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hx1 : ‖x‖ ≤ 1 := by linarith
  have hge : ∀ {e : ℕ}, 14 + 0 ≤ e → True := fun _ ↦ trivial
  have hcmp : ∀ (n e : ℕ), 14 + n ≤ e → ‖x ^ e‖ ≤ ‖x‖ ^ (14 + n) := fun n e he ↦ by
    rw [norm_pow]; exact pow_le_pow_of_le_one hx0 hx1 he
  -- the two products
  set P := ∏' n : ℕ, (1 - x ^ (13 * n + 13 + a)) with hP
  set T := ∏' n : ℕ, (1 - x ^ (13 * (n + 1) + 13 - a)) with hT
  have hPb : ‖P - 1‖ ≤ 4 * ‖x‖ ^ 14 :=
    norm_tprod_one_sub_sub_one_le hz fun n ↦ hcmp n _ (by omega)
  have hTb : ‖T - 1‖ ≤ 4 * ‖x‖ ^ 14 :=
    norm_tprod_one_sub_sub_one_le hz fun n ↦ hcmp n _ (by omega)
  have hmul : Multipliable fun n : ℕ ↦ 1 - x ^ (13 * (n + 1) + 13 - a) := by
    refine multipliable_one_sub_of_summable ?_
    refine (summable_geometric_of_lt_one hx0 (by linarith)).of_nonneg_of_le
      (fun n ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_pow]; exact pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hsplit : ∏' n : ℕ, (1 - x ^ (13 * n + 13 - a)) = (1 - x ^ (13 - a)) * T := by
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - x ^ (13 * n + 13 - a)) hmul]
  rw [Gf_eq a (by omega), ← hxdef, ← hP, hsplit, pf]
  have hx14 : ‖x‖ ^ 14 ≤ 1 := pow_le_one₀ hx0 hx1
  have hkey : ‖P * T - 1‖ ≤ 24 * ‖x‖ ^ 14 := by
    have : P * T - 1 = (P - 1) * (T - 1) + (P - 1) + (T - 1) := by ring
    rw [this]
    calc ‖(P - 1) * (T - 1) + (P - 1) + (T - 1)‖
        ≤ ‖P - 1‖ * ‖T - 1‖ + ‖P - 1‖ + ‖T - 1‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ (4 * ‖x‖ ^ 14) * (4 * ‖x‖ ^ 14) + 4 * ‖x‖ ^ 14 + 4 * ‖x‖ ^ 14 := by
          gcongr
      _ ≤ 24 * ‖x‖ ^ 14 := by
          have : ‖x‖ ^ 14 * ‖x‖ ^ 14 ≤ ‖x‖ ^ 14 * 1 :=
            mul_le_mul_of_nonneg_left hx14 (by positivity)
          nlinarith
  have : (1 - x ^ a) * (P * ((1 - x ^ (13 - a)) * T)) - (1 - x ^ a) * (1 - x ^ (13 - a)) =
      ((1 - x ^ a) * (1 - x ^ (13 - a))) * (P * T - 1) := by ring
  rw [this, norm_mul]
  have hp := norm_pf_le hx1 a
  rw [pf] at hp
  calc ‖(1 - x ^ a) * (1 - x ^ (13 - a))‖ * ‖P * T - 1‖ ≤ 4 * (24 * ‖x‖ ^ 14) := by
        gcongr
    _ = 96 * ‖x‖ ^ 14 := by ring

/-! ### Products of bounded functions -/

section ProdDiff

variable {α : Type*} {l : Filter α} {φ : α → ℝ}

theorem isBigO_mul_sub_mul {A A' B B' : α → ℂ}
    (hA : A =O[l] (fun _ ↦ (1 : ℝ))) (hB' : B' =O[l] (fun _ ↦ (1 : ℝ)))
    (hAd : (fun x ↦ A x - A' x) =O[l] φ) (hBd : (fun x ↦ B x - B' x) =O[l] φ) :
    (fun x ↦ A x * B x - A' x * B' x) =O[l] φ := by
  have h1 := (hA.mul hBd).congr_right (fun x ↦ one_mul (φ x))
  have h2 := (hAd.mul hB').congr_right (fun x ↦ mul_one (φ x))
  exact ((h1.add h2).congr_left fun x ↦ by ring).congr_right fun x ↦ by ring

theorem isBigO_pow_sub_pow {A A' : α → ℂ}
    (hA : A =O[l] (fun _ ↦ (1 : ℝ))) (hA' : A' =O[l] (fun _ ↦ (1 : ℝ)))
    (hd : (fun x ↦ A x - A' x) =O[l] φ) (k : ℕ) :
    (fun x ↦ A x ^ k - A' x ^ k) =O[l] φ := by
  induction k with
  | zero => simpa using isBigO_zero φ l
  | succ k ih =>
    have hAk : (fun x ↦ A x ^ k) =O[l] (fun _ ↦ (1 : ℝ)) := by
      simpa using hA.pow k
    simpa [pow_succ] using isBigO_mul_sub_mul hAk hA' ih hd

theorem isBigO_prod_pow_sub {ι : Type*} (s : Finset ι) {F F' : ι → α → ℂ} (k : ι → ℕ)
    (hb : ∀ i, F i =O[l] (fun _ ↦ (1 : ℝ))) (hb' : ∀ i, F' i =O[l] (fun _ ↦ (1 : ℝ)))
    (hd : ∀ i, (fun x ↦ F i x - F' i x) =O[l] φ) :
    (fun x ↦ ∏ i ∈ s, F i x ^ k i - ∏ i ∈ s, F' i x ^ k i) =O[l] φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero φ l
  | insert i s hi ih =>
    have hF : (fun x ↦ F i x ^ k i) =O[l] (fun _ ↦ (1 : ℝ)) := by simpa using (hb i).pow (k i)
    have hP' : (fun x ↦ ∏ j ∈ s, F' j x ^ k j) =O[l] (fun _ ↦ (1 : ℝ)) := by
      simpa using IsBigO.finsetProd (s := s) fun j _ ↦ (hb' j).pow (k j)
    simpa [Finset.prod_insert hi] using
      isBigO_mul_sub_mul hF hP' (isBigO_pow_sub_pow (hb i) (hb' i) (hd i) (k i)) ih

end ProdDiff

/-! ### The explicit polynomial identity -/

/-- Horner evaluation of an integer coefficient list. -/
def horner : List ℤ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, x => c + x * horner cs x

theorem continuous_horner : ∀ l : List ℤ, Continuous (horner l)
  | [] => continuous_const
  | c :: cs => continuous_const.add (continuous_id.mul (continuous_horner cs))

/-- Coefficients of `Pol(x) / x¹⁴`. -/
def polCoeffs : List ℤ :=
  [1, -1, 0, -1, -5, 9, -8, 2, 17, -15, 21, 5, -40, 22, -27, -41, 33, -54, 76, 30, 20, 151, -96,
    36, 12, -258, -37, -107, -142, 155, -1, 325, 155, 133, 364, -307, -60, -202, -511, -189, -212,
    -43, 218, 196, 686, 161, 220, 383, -511, -53, -422, -469, -250, -181, 205, 60, 225, 561, 19,
    216, 219, -390, 7, -264, -62, -266, -100, 231, -159, 205, 178, -114, 134, 92, -71, -20, -121,
    141, -161, -22, 112, -187, 116, 55, -52, 18, 7, 46, -27, -41, 66, -69, 13, 47, -62, 19, 8, 4,
    -2, -11, 18, -8, -7, 15, -13, 0, 8, -5, 1]

/-- The truncated expansion `∑ⱼ ±xⁿʲ ∏ₐ pₐ(x)^{kⱼₐ}`. -/
def Pol (x : ℂ) : ℂ :=
  ∑ j : Fin 6, (sgnv j : ℂ) * x ^ nexp j * ∏ a : Fin 6, pf (bvals a) x ^ kmat j a

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem Pol_eq (x : ℂ) : Pol x = x ^ 14 * horner polCoeffs x := by
  simp only [Pol, Fin.sum_univ_six, Fin.prod_univ_six, sgnv, nexp, kmat, bvals, pf, polCoeffs,
    horner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
  push_cast
  ring

/-! ### The estimate at `∞` -/

/-- The common exponent `c* = -173/52` of the six monomials at `∞`. -/
def cst : ℝ := -173 / 52

theorem hBsum (j : Fin 6) :
    ∑ a : Fin 6, (kmat j a : ℝ) * bernoulliFun 2 ((bvals a : ℝ) / 13) =
      2 * (cst + nexp j) / 13 := by
  simp only [Fin.sum_univ_six, bernoulliFun_two]
  fin_cases j <;> norm_num [kmat, bvals, nexp, cst]

theorem ea_prod (j : Fin 6) (z : ℂ) :
    ∏ a : Fin 6, ea (bvals a) z ^ kmat j a =
      Complex.exp (2 * π * Complex.I * (((cst / 13 : ℝ) : ℂ) * z)) * xq z ^ nexp j := by
  have hB : (∑ a : Fin 6, (kmat j a : ℂ) * (bernoulliFun 2 ((bvals a : ℝ) / 13) : ℂ)) =
      2 * ((cst : ℂ) + nexp j) / 13 := by exact_mod_cast hBsum j
  simp only [ea, ← Complex.exp_natCast_mul, ← Complex.exp_sum, xq_pow, ← Complex.exp_add]
  congr 1
  calc ∑ a : Fin 6, (kmat j a : ℂ) * (π * Complex.I * (bernoulliFun 2 ((bvals a : ℝ) / 13) : ℂ) * z)
      = π * Complex.I * z * ∑ a : Fin 6, (kmat j a : ℂ) *
          (bernoulliFun 2 ((bvals a : ℝ) / 13) : ℂ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = _ := by rw [hB]; push_cast; ring

/-- `Q = R · g₁⁵ g₂² g₅²` in terms of the product parts. -/
def QfS (w : ℍ) : ℂ :=
  ∑ j : Fin 6, (sgnv j : ℂ) * xq w ^ nexp j * ∏ a : Fin 6, Gf (bvals a) w ^ kmat j a

theorem Qf_eq (w : ℍ) :
    Qf w = -Complex.exp (2 * π * Complex.I * (((cst / 13 : ℝ) : ℂ) * w)) * QfS w := by
  simp only [Qf, QfS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : ∑ a : Fin 6, kmat j a = 9 := by fin_cases j <;> rfl
  have hfac : ∏ a : Fin 6, sg (idx a) w ^ kmat j a =
      (∏ a : Fin 6, (-1 : ℂ) ^ kmat j a) * (∏ a : Fin 6, ea (bvals a) w ^ kmat j a) *
        ∏ a : Fin 6, Gf (bvals a) w ^ kmat j a := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [idx_eq, sg_eq, ← mul_pow, ← mul_pow]
    ring
  rw [hfac, Finset.prod_pow_eq_pow_sum, hsum, ea_prod]
  ring

theorem isBigO_Gf_sub (a : Fin 6) :
    (fun w : ℍ ↦ Gf (bvals a) w - pf (bvals a) (xq w)) =O[atImInfty]
      fun w ↦ ‖xq (w : ℂ)‖ ^ 14 := by
  have hb : 1 ≤ bvals a ∧ bvals a ≤ 6 := by fin_cases a <;> decide
  refine IsBigO.of_bound 96 (eventually_norm_xq_le.mono fun w hw ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_Gf_sub_le hb.1 hb.2 hw

theorem isBigO_xq_pow_one (m : ℕ) :
    (fun w : ℍ ↦ ‖xq (w : ℂ)‖ ^ m) =O[atImInfty] (fun _ ↦ (1 : ℝ)) :=
  IsBigO.of_bound 1 (eventually_norm_xq_le.mono fun w hw ↦ by
    rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (norm_nonneg _) (by linarith))

theorem isBigO_pf (a : Fin 6) :
    (fun w : ℍ ↦ pf (bvals a) (xq w)) =O[atImInfty] (fun _ ↦ (1 : ℝ)) :=
  IsBigO.of_bound 4 (eventually_norm_xq_le.mono fun w hw ↦ by
    rw [norm_one, mul_one]; exact norm_pf_le (by linarith) _)

theorem isBigO_Gf (a : Fin 6) :
    (fun w : ℍ ↦ Gf (bvals a) w) =O[atImInfty] (fun _ ↦ (1 : ℝ)) :=
  (((isBigO_Gf_sub a).trans (isBigO_xq_pow_one 14)).add (isBigO_pf a)).congr_left
    fun w ↦ by ring

theorem isBigO_QfS : QfS =O[atImInfty] fun w ↦ ‖xq (w : ℂ)‖ ^ 14 := by
  have hdiff : (fun w : ℍ ↦ QfS w - Pol (xq w)) =O[atImInfty] fun w ↦ ‖xq (w : ℂ)‖ ^ 14 := by
    have : (fun w : ℍ ↦ QfS w - Pol (xq w)) = fun w : ℍ ↦ ∑ j : Fin 6, (sgnv j : ℂ) *
        xq (w : ℂ) ^ nexp j * (∏ a : Fin 6, Gf (bvals a) (w : ℂ) ^ kmat j a -
          ∏ a : Fin 6, pf (bvals a) (xq (w : ℂ)) ^ kmat j a) := by
      funext w
      simp only [QfS, Pol, ← Finset.sum_sub_distrib, mul_sub]
    rw [this]
    refine IsBigO.fun_sum fun j _ ↦ ?_
    have hx : (fun w : ℍ ↦ (sgnv j : ℂ) * xq w ^ nexp j) =O[atImInfty] (fun _ ↦ (1 : ℝ)) :=
      (isBigO_norm_left.mp ((isBigO_xq_pow_one (nexp j)).congr_left
        fun w ↦ (norm_pow _ _).symm)).const_mul_left _
    exact ((hx.mul (isBigO_prod_pow_sub Finset.univ (kmat j) isBigO_Gf isBigO_pf
      isBigO_Gf_sub)).congr_right fun w ↦ one_mul _)
  have hpol : (fun w : ℍ ↦ Pol (xq w)) =O[atImInfty] fun w ↦ ‖xq (w : ℂ)‖ ^ 14 := by
    have hxt : Tendsto (fun w : ℍ ↦ xq (w : ℂ)) atImInfty (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr tendsto_norm_xq
    have hh : (fun w : ℍ ↦ horner polCoeffs (xq w)) =O[atImInfty] (fun _ ↦ (1 : ℝ)) :=
      ((continuous_horner polCoeffs).tendsto 0 |>.comp hxt).isBigO_one ℝ
    have h14 : (fun w : ℍ ↦ xq (w : ℂ) ^ 14) =O[atImInfty] fun w ↦ ‖xq (w : ℂ)‖ ^ 14 :=
      isBigO_of_le _ fun w ↦ by simp [norm_pow]
    exact ((h14.mul hh).congr_left fun w ↦ (Pol_eq _).symm).congr_right fun w ↦ mul_one _
  exact (hdiff.add hpol).congr_left fun w ↦ by ring

theorem isBigO_Qf :
    Qf =O[atImInfty] fun w ↦ Real.exp (-(2 * π * (cst + 14) / 13) * w.im) := by
  have hψ : (fun w : ℍ ↦ -Complex.exp (2 * π * Complex.I * (((cst / 13 : ℝ) : ℂ) * w)))
      =O[atImInfty] fun w ↦ Real.exp (-(2 * π * (cst / 13) * w.im)) :=
    isBigO_of_le _ fun w ↦ by
      rw [norm_neg, norm_exp_two_pi_I_mul, Real.norm_of_nonneg (Real.exp_pos _).le]; simp
  refine ((hψ.mul isBigO_QfS).congr_left fun w ↦ (Qf_eq w).symm).congr_right fun w ↦ ?_
  rw [norm_xq, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem isBigO_Dinv : Dinv =O[atImInfty]
    fun w ↦ Real.exp (2 * π * (cst + 9) / 13 * w.im) := by
  have h := prod_sg_smul_isBigO 1 (fun a ↦ -dvec a)
  have hs : ∑ a : Fin 6, ((-dvec a : ℤ) : ℝ) *
      bernoulliFun 2 (((idx a * (1 : SL(2, ℤ)) 0 0 % 13 : ℤ) : ℝ) / 13) =
        -(2 * (cst + 9) / 13) := by
    simp only [Fin.sum_univ_six, bernoulliFun_two]
    norm_num [dvec, idx, cst]
  simp only [one_smul] at h
  refine h.congr_right fun w ↦ ?_
  rw [hs]
  congr 1
  ring

/-- **The estimate at `∞`**: `Sf = O(exp (-10π Im w / 13))`. -/
theorem isBigO_Sf : Sf =O[atImInfty] fun w ↦ Real.exp (-(10 * π / 13) * w.im) := by
  refine ((isBigO_Qf.mul isBigO_Dinv).congr_left fun w ↦ (Sf_eq_mul w).symm).congr_right
    fun w ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem isBigO_Sf_one : Sf =O[atImInfty] (fun _ ↦ (1 : ℝ)) :=
  isBigO_Sf.trans (IsBigO.of_bound 1 (.of_forall fun w ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, one_mul]
    have : -(10 * π / 13) * w.im = -(π * (10 / 13)) * w.im := by ring
    rw [this]; exact exp_neg_mul_im_le_one (by norm_num) w))

theorem tendsto_Sf : Tendsto Sf atImInfty (𝓝 0) :=
  isBigO_Sf.trans_tendsto (tendsto_exp_neg_mul_im (by positivity))

/-- Translates of `Sf` are bounded at `i∞`. -/
theorem isBigO_Sf_T_zpow (b : ℤ) :
    (fun w : ℍ ↦ Sf ((ModularGroup.T ^ b) • w)) =O[atImInfty] (fun _ ↦ (1 : ℝ)) := by
  have ht : Tendsto (fun w : ℍ ↦ (ModularGroup.T ^ b) • w) atImInfty atImInfty := by
    refine tendsto_comap_iff.mpr ?_
    have : (UpperHalfPlane.im ∘ fun w : ℍ ↦ (ModularGroup.T ^ b) • w) = UpperHalfPlane.im := by
      funext w
      rw [Function.comp_apply, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
    rw [this]
    exact tendsto_comap
  exact isBigO_Sf_one.comp_tendsto ht

/-- **`Sf ∘ γ` is bounded at `i∞` for every `γ ∈ SL(2, ℤ)`.** -/
theorem isBigO_Sf_smul (γ : SL(2, ℤ)) :
    (fun w : ℍ ↦ Sf (γ • w)) =O[atImInfty] (fun _ ↦ (1 : ℝ)) := by
  by_cases h1 : γ 0 0 % 13 = 1
  · exact (isBigO_Sf_T_zpow (γ 0 1)).congr_left fun w ↦ (Sf_smul_eq_of_mod_one h1 w).symm
  by_cases h12 : γ 0 0 % 13 = 12
  · have hn : (-γ) 0 0 % 13 = 1 := by
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]; omega
    refine (isBigO_Sf_T_zpow ((-γ) 0 1)).congr_left fun w ↦ ?_
    rw [← Sf_smul_eq_of_mod_one hn w, ModularGroup.SL_neg_smul]
  exact Sf_smul_isBigO_one h1 h12

/-! ### `Sf` is a weight-zero modular form, hence zero -/

theorem Sf_slash (γ : SL(2, ℤ)) : Sf ∣[(0 : ℤ)] γ = fun w ↦ Sf (γ • w) := by
  funext w
  simp [ModularForm.SL_slash_apply]

/-- `Sf` as a modular form of weight `0` for `Γ(13)`. -/
def Sform : ModularForm ((Gamma 13).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 0 where
  toFun := Sf
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ((Sf_slash γ).trans (funext fun w ↦ Sf_smul_of_mem_Gamma hγ w) : _)
  holo' := mdifferentiable_Sf
  bdd_at_cusps' := fun {c} hc ↦ by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    refine (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ ?_
    rw [Sf_slash]
    exact isBigO_Sf_smul γ

theorem Sf_eq_zero (w : ℍ) : Sf w = 0 := by
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero Sform
  have hc' : Sf = Function.const ℍ c := hc
  have hlim := tendsto_Sf
  rw [hc'] at hlim ⊢
  exact tendsto_nhds_unique tendsto_const_nhds hlim

theorem Rt_eq_zero (w : ℍ) : Rt w = 0 := by
  have h := Sf_eq_div w
  rw [Sf_eq_zero] at h
  exact (div_eq_zero_iff.mp h.symm).resolve_right (Vt_ne_zero w)

end Relation

/-- **The unit relation on `ℍ`**: `W² + (1 + U² − U³) W + U − U² = 0` for the level-13
generalized-eta products `U = E₄E₆/(E₁E₅)` and `W = E₅E₆²/(E₁²E₂)`. -/
theorem unit_relation (τ : ℍ) :
    W13 τ ^ 2 + (1 + U13 τ ^ 2 - U13 τ ^ 3) * W13 τ + U13 τ - U13 τ ^ 2 = 0 :=
  Rt_eq_zero (scale 13 τ)

/-- **The hyperelliptic equation on `ℍ`**: `y² = f₁₃(x)` for the `Γ₁(13)`-invariant functions
`x = U`, `y = 2W + 1 + U² − U³`. -/
theorem yCoord_sq_eq_f13 (τ : ℍ) : yCoord τ ^ 2 = SmallX1Models.f13 (xCoord τ) :=
  (yCoord_sq_eq_f13_iff τ).mpr (unit_relation τ)

end

end Paper60.IndependentWork.X13Hyperelliptic

/-! ## Appendix: exploratory `#eval` computation (not compiled)

This is the throwaway search, kept for provenance. Orders at the six width-one cusps `a/13`
(`a = 1..6`) of `∏ E_g^{e_g}` are `∑_g e_g (13/2) B₂({g a / 13})`; at the six width-13 cusps
every `E_g` has order `1/12`. The degree-two unit `U` has divisor `−[1] − [5] + [4] + [6]` on the
cusps `a/13`, `X = U − 1` has divisor `−[1] − [5] + [2] + [3]` and `W` has divisor
`−3[1] + [2] + [4] + [5]`. The `q`-series checks below found `U − X = 1` and that `W` is the
root `(y − (1 + x² − x³))/2` of the model for `x = U` (first 20 coefficients); `Explore.lean`
rechecks both identities with integer series through `q^{53}`.

def B2 (x : ℚ) : ℚ := x*x - x + 1/6
def fr (x : ℚ) : ℚ := x - (Int.floor x : ℚ)
def ordA (e : List ℤ) (a : ℕ) : ℚ :=
  ((List.range 6).map fun i => (e.getD i 0 : ℚ) * (13/2) * B2 (fr (((i+1)*a : ℕ) / 13 : ℚ))).sum
def vecs : List (List ℤ) := Id.run do
  let r : List ℤ := [-3,-2,-1,0,1,2,3]
  let mut out := []
  for a in r do for b in r do for c in r do for d in r do for f in r do
    let g := -(a+b+c+d+f)
    if g.natAbs ≤ 3 then out := [a,b,c,d,f,g] :: out
  return out
def L : ℕ := 40
def mulS (a b : Array ℚ) : Array ℚ := Id.run do
  let mut c := Array.replicate L (0:ℚ)
  for i in [0:L] do
    for j in [0:L-i] do
      c := c.set! (i+j) (c.getD (i+j) 0 + a.getD i 0 * b.getD j 0)
  return c
def invS (a : Array ℚ) : Array ℚ := Id.run do
  -- assumes a[0] = 1
  let mut b := Array.replicate L (0:ℚ)
  b := b.set! 0 1
  for n in [1:L] do
    let mut s : ℚ := 0
    for k in [1:n+1] do s := s + a.getD k 0 * b.getD (n-k) 0
    b := b.set! n (-s)
  return b
def oneMinusQ (n : ℕ) : Array ℚ := (Array.replicate L (0:ℚ)) |>.set! 0 1 |>.set! n (-1)
def eser (g : ℕ) : Array ℚ := Id.run do
  let mut s := (Array.replicate L (0:ℚ)).set! 0 1
  for n in [1:L] do
    if n % 13 == g || n % 13 == 13 - g then s := mulS s (oneMinusQ n)
  return s
def powZ (a : Array ℚ) (k : ℤ) : Array ℚ := Id.run do
  let b := if k < 0 then invS a else a
  let mut r := (Array.replicate L (0:ℚ)).set! 0 1
  for _ in [0:k.natAbs] do r := mulS r b
  return r
def unitS (e : List ℤ) : ℚ × Array ℚ := Id.run do
  let mut r := (Array.replicate L (0:ℚ)).set! 0 1
  let mut ex : ℚ := 0
  for i in [0:6] do
    let g := i+1
    let k := e.getD i 0
    ex := ex + k * ((g*g : ℚ)/26 - (g : ℚ)/2 + 13/12)
    r := mulS r (powZ (eser g) k)
  return (ex, r)
#eval unitS [0,-1,-1,1,0,1] |>.1
#eval (unitS [0,-1,-1,1,0,1]).2.toList.take 12
#eval (unitS [-1,0,0,1,-1,1]).2.toList.take 12
def qpow (n : ℕ) : Array ℚ := (Array.replicate L (0:ℚ)).set! n 1
def addS (a b : Array ℚ) : Array ℚ := (Array.range L).map fun i => a.getD i 0 + b.getD i 0
def negS (a : Array ℚ) : Array ℚ := a.map (- ·)
#eval
  let Xs := (unitS [0,-1,-1,1,0,1]).2
  let Ws := (unitS [-2,-1,0,0,1,2]).2
  let Pq := addS (qpow 3) (addS (mulS (qpow 1) (mulS Xs Xs)) (mulS Xs (mulS Xs Xs)))
  let r := addS (mulS Ws Ws) (negS (addS (mulS Pq Ws) (addS (mulS (qpow 5) Xs) (mulS (qpow 4) (mulS Xs Xs)))))
  r.toList
def sqrtS (a : Array ℚ) : Array ℚ := Id.run do
  let mut b := (Array.replicate L (0:ℚ)).set! 0 1
  for n in [1:L] do
    let mut s : ℚ := 0
    for k in [1:n] do s := s + b.getD k 0 * b.getD (n-k) 0
    b := b.set! n ((a.getD n 0 - s) / 2)
  return b
def smulS (c : ℚ) (a : Array ℚ) : Array ℚ := a.map (c * ·)
#eval
  let Xs := (unitS [0,-1,-1,1,0,1]).2
  let p := fun n => powZ Xs n
  let F := addS (p 6) (addS (smulS 2 (mulS (qpow 1) (p 5))) (addS (mulS (qpow 2) (p 4))
    (addS (smulS 2 (mulS (qpow 3) (p 3))) (addS (smulS 6 (mulS (qpow 4) (p 2)))
    (addS (smulS 4 (mulS (qpow 5) Xs)) (qpow 6))))))
  let Ys := sqrtS F
  let Pq := addS (qpow 3) (addS (mulS (qpow 1) (mulS Xs Xs)) (mulS Xs (mulS Xs Xs)))
  (Ys.toList.take 20, (smulS (-1/2) (addS Pq Ys)).toList.take 20, (smulS (1/2) (addS Ys (negS Pq))).toList.take 20,
    (unitS [-2,-1,0,0,1,2]).2.toList.take 20)
def rootsFor (xs : Array ℚ) : Array ℚ × Array ℚ :=
  let p := fun n => powZ xs n
  let cf : List ℚ := [1, -4, 6, -2, 1, -2, 1]
  let F := (List.range 7).foldl (fun acc k => addS acc (smulS (cf.getD k 0) (mulS (qpow (6-k)) (p k)))) (Array.replicate L 0)
  let Ys := sqrtS F
  let Pq := addS (qpow 3) (addS (mulS (qpow 1) (mulS xs xs)) (negS (mulS xs (mulS xs xs))))
  (smulS (1/2) (addS Ys (negS Pq)), smulS (-1/2) (addS Ys Pq))
#eval (rootsFor (unitS [-1,0,0,1,-1,1]).2).1.toList.take 20
#eval (rootsFor (unitS [-1,0,0,1,-1,1]).2).2.toList.take 20
def vq : List ℚ := [1, 0, -1, -2, 1, 5, 5, -9, -24, -5, 59, 101, -40, -360, -393, 571]
#eval Id.run do
  let mut res := []
  for e in vecs do
    let s := ((List.range 6).map fun (i : ℕ) => (((i+1)^2 : ℕ) : ℤ) * e.getD i 0).sum
    if s % 13 == 0 then
      let u := unitS e
      if u.1 == 1 && u.2.toList.take 16 == vq then res := e :: res
  return res
#eval Id.run do
  let mut res := []
  for e in vecs do
    let s := ((List.range 6).map fun (i : ℕ) => (((i+1)^2 : ℕ) : ℤ) * e.getD i 0).sum
    if s % 13 == 0 then
      let o := (List.range 6).map fun a => ordA e (a+1)
      if o.all (fun x => x.den == 1) then
        let deg := (o.filter (· > 0)).sum
        if 0 < deg && deg ≤ 3 then res := (deg, e, o) :: res
  return res
-/
