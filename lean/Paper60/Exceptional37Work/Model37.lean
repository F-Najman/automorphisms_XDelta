import Paper60.Exceptional37Work.Relation37
import Paper60.Exceptional37Work.BaseLower
import Paper60.Level63CuspRatios
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule

/-!
# The Mazur–Swinnerton-Dyer model on the actual curve `X₀(37)`

Put `P = A⁵` (weight `10`), `Δ` the level-one discriminant (nowhere zero on `ℍ`), and on the
compact curve `X₀(37)` the meromorphic functions `a = g₁P/Δ`, `b = g₂P/Δ`, `c = AP/Δ`.  The
weight-eight relation of `Relation37.lean` gives `relPoly c a b = 0`.  With `x = a/b`, `u = c/b`
and `y = 4(x² − 1)u + 6 − 2x²` this is `y² = −x⁶ − 9x⁴ − 11x² + 37`.  `x` is not constant since
the forms `g₁P` and `g₂P` are not proportional (their `q`, `q²` coefficients are `2, 16` and
`2, 20`).  This proves `Base37.MSDModel37`.
-/

namespace Paper60.Theta37

open TauCeti TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open Matrix.SpecialLinearGroup ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

local instance : CompactSpace X37 :=
  (gammaDelta 37 ⊤).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-! ### Ratios of modular forms with a nowhere-vanishing denominator -/

private theorem weakRatioMF {k : ℤ} (f g : ModularForm G37 k) (hg : ∀ τ, g τ ≠ 0) :
    IsWeakForm (gammaDelta 37 ⊤) 0 ((f : ℍ → ℂ) / (g : ℍ → ℂ)) := by
  have hsl (s : SL(2, ℤ)) : ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] s =
      ((f : ℍ → ℂ) ∣[k] s) / ((g : ℍ → ℂ) ∣[k] s) := by
    simpa only [sub_self] using _root_.ModularForm.div_slash_SL2 k k s (f : ℍ → ℂ) (g : ℍ → ℂ)
  have hins : ∀ s ∈ gammaDelta 37 ⊤,
      ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] s = (f : ℍ → ℂ) / (g : ℍ → ℂ) := by
    intro s hs
    rw [hsl, (ModularFormClass.isWeakForm (Γ := gammaDelta 37 ⊤) f).slash_eq _ hs,
      (ModularFormClass.isWeakForm (Γ := gammaDelta 37 ⊤) g).slash_eq _ hs]
  refine TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨(ModularFormClass.holo f).div (ModularFormClass.holo g) hg, hins, ?_⟩
  intro s
  refine ⟨(gammaDelta 37 ⊤).strictLevel, (gammaDelta 37 ⊤).strictLevel_pos,
    TauCeti.periodic_slash_comp_ofComplex hins s, ?_⟩
  rw [hsl]
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := gammaDelta 37 ⊤) f s).meromorphicAt
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := gammaDelta 37 ⊤) g s).meromorphicAt

/-- The descended ratio `f / g` on `X₀(37)`. -/
def ratioMF {k : ℤ} (f g : ModularForm G37 k) (hg : ∀ τ, g τ ≠ 0) : MeromorphicFunction X37 :=
  (Analytic.exists_meromorphicFunction_of_weakForm (weakRatioMF f g hg)).choose

theorem ratioMF_apply {k : ℤ} (f g : ModularForm G37 k) (hg : ∀ τ, g τ ≠ 0) (τ : ℍ) :
    ratioMF f g hg (ofQuotient (Quotient.mk _ τ)) = ((f τ / g τ : ℂ) : OnePoint ℂ) :=
  (Analytic.exists_meromorphicFunction_of_weakForm (weakRatioMF f g hg)).choose_spec τ

theorem ext_onInterior {F G : MeromorphicFunction X37}
    (he : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

/-! ### The forms -/

/-- The discriminant, restricted to `Γ₀(37)`. -/
def Dl : ModularForm G37 12 :=
  ModularForm.restrict (Subgroup.map_le_range _ _) (CuspForm.toModularFormₗ CuspForm.discriminant)

theorem Dl_ne_zero (τ : ℍ) : Dl τ ≠ 0 := ModularForm.discriminant_ne_zero τ

def P5 : ModularForm G37 10 := thA.mul (thA.mul (thA.mul (thA.mul thA)))
def N0 : ModularForm G37 12 := thA.mul P5
def N1 : ModularForm G37 12 := g1.mul P5
def N2 : ModularForm G37 12 := g2.mul P5

def tP5 : ℕ → ℤ := conv tA (conv tA (conv tA (conv tA tA)))

theorem coeff_P5 : ∀ n < 26, PowerSeries.coeff n (Q 10 P5) = (tP5 n : ℂ) :=
  coeff_mul_of _ _ _ _ coeff_thA (coeff_mul_of _ _ _ _ coeff_thA (coeff_mul_of _ _ _ _ coeff_thA
    (coeff_mul_of _ _ _ _ coeff_thA coeff_thA)))

theorem coeff_N1 : ∀ n < 26, PowerSeries.coeff n (Q 12 N1) = (conv tg1 tP5 n : ℂ) :=
  coeff_mul_of _ _ _ _ coeff_g1 coeff_P5

theorem coeff_N2 : ∀ n < 26, PowerSeries.coeff n (Q 12 N2) = (conv tg2 tP5 n : ℂ) :=
  coeff_mul_of _ _ _ _ coeff_g2 coeff_P5

theorem jet_values : conv tg1 tP5 1 = 2 ∧ conv tg2 tP5 1 = 2 ∧ conv tg1 tP5 2 = 16 ∧
    conv tg2 tP5 2 = 20 := by
  decide +kernel

/-! ### The meromorphic functions -/

abbrev K := MeromorphicFunction X37

def fa : K := ratioMF N1 Dl Dl_ne_zero
def fb : K := ratioMF N2 Dl Dl_ne_zero
def fc : K := ratioMF N0 Dl Dl_ne_zero

/-- Degree-four forms as term lists over `(A, g₁, g₂)`. -/
def termSum4 {R : Type*} [CommRing R] (l : List (ℤ × Fin 3 × Fin 3 × Fin 3 × Fin 3))
    (x : Fin 3 → R) : R :=
  (l.map fun t ↦ (t.1 : R) * x t.2.1 * x t.2.2.1 * x t.2.2.2.1 * x t.2.2.2.2).sum

def quartTerms : List (ℤ × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [(1, 2, 2, 2, 2), (14, 1, 1, 2, 2), (1, 1, 1, 1, 1), (48, 0, 2, 2, 2), (-16, 0, 1, 1, 2),
    (-16, 0, 0, 2, 2), (16, 0, 0, 1, 1)]

theorem relPoly_eq_termSum4 {R : Type*} [CommRing R] (a x y : R) :
    relPoly a x y = termSum4 quartTerms ![a, x, y] := by
  simp [relPoly, termSum4, quartTerms]
  ring

theorem termSum4_mul {R : Type*} [CommRing R] (l : List (ℤ × Fin 3 × Fin 3 × Fin 3 × Fin 3))
    (s : R) (x : Fin 3 → R) : termSum4 l (fun i ↦ s * x i) = s ^ 4 * termSum4 l x := by
  induction l with
  | nil => simp [termSum4]
  | cons t l ih =>
    simp only [termSum4, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem termSum4_apply (l : List (ℤ × Fin 3 × Fin 3 × Fin 3 × Fin 3)) (x : Fin 3 → K)
    (v : Fin 3 → ℂ) (z : X37) (hv : ∀ i, x i z = (v i : OnePoint ℂ)) :
    termSum4 l x z = ((termSum4 l v : ℂ) : OnePoint ℂ) := by
  induction l with
  | nil =>
    simp only [termSum4, List.map_nil, List.sum_nil]
    exact congrFun MeromorphicFunction.coe_zero z
  | cons t l ih =>
    simp only [termSum4, List.map_cons, List.sum_cons] at ih ⊢
    have hc : ((t.1 : ℤ) : K) z = (((t.1 : ℤ) : ℂ) : OnePoint ℂ) := by
      rw [← map_intCast (algebraMap ℂ K)]
      exact congrFun (MeromorphicFunction.coe_algebraMap _) z
    exact MeromorphicFunction.add_apply_of_eq_coe
      (MeromorphicFunction.mul_apply_of_eq_coe (MeromorphicFunction.mul_apply_of_eq_coe
        (MeromorphicFunction.mul_apply_of_eq_coe (MeromorphicFunction.mul_apply_of_eq_coe hc
          (hv _)) (hv _)) (hv _)) (hv _)) ih

theorem N_apply {f : ModularForm G37 2} (τ : ℍ) : (f.mul P5 : ModularForm G37 12) τ = f τ * P5 τ :=
  rfl

theorem ratio_N (f : ModularForm G37 2) (τ : ℍ) :
    ratioMF (f.mul P5 : ModularForm G37 12) Dl Dl_ne_zero (ofQuotient (Quotient.mk _ τ)) =
      ((P5 τ / Dl τ * f τ : ℂ) : OnePoint ℂ) := by
  rw [ratioMF_apply, N_apply, OnePoint.coe_eq_coe]
  ring

theorem rel_field : relPoly fc fa fb = 0 := by
  rw [relPoly_eq_termSum4]
  apply ext_onInterior
  intro τ
  have hv : ∀ i, (![fc, fa, fb] : Fin 3 → K) i (ofQuotient (Quotient.mk _ τ)) =
      ((((fun j ↦ P5 τ / Dl τ * (![thA τ, g1 τ, g2 τ] : Fin 3 → ℂ) j) i : ℂ)) : OnePoint ℂ) := by
    intro i
    fin_cases i
    · exact ratio_N thA τ
    · exact ratio_N g1 τ
    · exact ratio_N g2 τ
  rw [termSum4_apply _ _ _ _ hv]
  rw [termSum4_mul, ← relPoly_eq_termSum4, relation_values, mul_zero]
  exact (congrFun MeromorphicFunction.coe_zero _).symm

/-! ### Comparing ratios -/

theorem forms_of_ratio {f g : ModularForm G37 12} (κ : ℂ)
    (h : ratioMF f Dl Dl_ne_zero = algebraMap ℂ K κ * ratioMF g Dl Dl_ne_zero) :
    f = κ • g := by
  ext τ
  have h1 := congrFun (congrArg DFunLike.coe h) (ofQuotient (Quotient.mk _ τ))
  rw [ratioMF_apply, MeromorphicFunction.mul_apply_of_eq_coe
    (congrFun (MeromorphicFunction.coe_algebraMap κ) _) (ratioMF_apply g Dl Dl_ne_zero τ),
    OnePoint.coe_eq_coe] at h1
  have hD := Dl_ne_zero τ
  rw [smul_apply, smul_eq_mul]
  field_simp at h1
  linear_combination h1

theorem coeff_of_smul {f g : ModularForm G37 12} {κ : ℂ} (h : f = κ • g) (n : ℕ) :
    PowerSeries.coeff n (Q 12 f) = κ * PowerSeries.coeff n (Q 12 g) := by
  rw [h, map_smul, PowerSeries.coeff_smul, smul_eq_mul]

theorem fb_ne_zero : fb ≠ 0 := by
  intro h
  have h' : ratioMF N2 Dl Dl_ne_zero = algebraMap ℂ K 0 * ratioMF N2 Dl Dl_ne_zero := by
    rw [map_zero, zero_mul]
    exact h
  have hc := coeff_of_smul (forms_of_ratio 0 h') 1
  rw [coeff_N2 1 (by norm_num), zero_mul] at hc
  have := jet_values.2.1
  rw [this] at hc
  norm_num at hc

theorem x_nonconst : fa / fb ∉ Set.range (algebraMap ℂ K) := by
  rintro ⟨κ, hκ⟩
  have h : ratioMF N1 Dl Dl_ne_zero = algebraMap ℂ K κ * ratioMF N2 Dl Dl_ne_zero := by
    change fa = _ * fb
    rw [hκ, div_mul_cancel₀ _ fb_ne_zero]
  have hf := forms_of_ratio κ h
  have h1 := coeff_of_smul hf 1
  have h2 := coeff_of_smul hf 2
  rw [coeff_N1 1 (by norm_num), coeff_N2 1 (by norm_num)] at h1
  rw [coeff_N1 2 (by norm_num), coeff_N2 2 (by norm_num)] at h2
  obtain ⟨e1, e2, e3, e4⟩ := jet_values
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  push_cast at h1 h2
  have hk : κ = 1 := by linear_combination -h1 / 2
  rw [hk] at h2
  norm_num at h2

end

end Paper60.Theta37

namespace Paper60.Base37

open TauCeti Paper60.Theta37

/-- The Mazur–Swinnerton-Dyer model `y² = −x⁶ − 9x⁴ − 11x² + 37` in the function field of the
actual curve `X₀(37)`, with `x` nonconstant. -/
theorem msd_exists : ∃ x y : Field37, x ∉ Set.range (algebraMap ℂ Field37) ∧
    y ^ 2 = -x ^ 6 - 9 * x ^ 4 - 11 * x ^ 2 + 37 := by
  set x : Field37 := fa / fb
  set u : Field37 := fc / fb
  have hrel : relPoly u x 1 = 0 := by
    have h4 : relPoly u x 1 * fb ^ 4 = relPoly fc fa fb := by
      simp only [relPoly, u, x]
      field_simp [fb_ne_zero]
    have := rel_field
    rw [← h4] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 4 fb_ne_zero)
  refine ⟨x, 4 * (x ^ 2 - 1) * u + 6 - 2 * x ^ 2, x_nonconst, ?_⟩
  simp only [relPoly] at hrel
  linear_combination (x ^ 2 - 1) * hrel

end Paper60.Base37

#print axioms Paper60.Theta37.rel_field
#print axioms Paper60.Theta37.x_nonconst
#print axioms Paper60.Base37.msd_exists
