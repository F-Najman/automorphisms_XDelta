import Paper60.SectionSeven.Trace222

/-! # Reduction of the level-222 trace to integral Euler coefficients -/

namespace Paper60.SectionSeven.Trace222

open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup
open TauCeti.ModularForm
open scoped MatrixGroups ModularForm
open scoped BigOperators
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin coeffLin_apply)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
  (StrictTraceDelta)

noncomputable section

private abbrev T := heckeGamma0 222 5

/-- The integral Euler coefficient of one of the source eta quotients. -/
noncomputable def etaCoeff (i : Fin 16) (n : ℕ) : ℤ :=
  (PowerSeries.coeff n) (etaEulerSeries 222 (etaExp i) (etaOrd i))

/-- The integral coefficient formula for the good-prime Hecke operator at 5. -/
def heckeCoefficient (q : ℕ → ℤ) (n : ℕ) : ℤ :=
  q (5 * n) + if 5 ∣ n then 5 * q (n / 5) else 0

/-- The integral Euler coefficient of one of the three trace witnesses. -/
def jetFormCoeff (q : Fin 16 → ℕ → ℤ) (j : Fin 3) (n : ℕ) : ℤ :=
  (∑ i : Fin 16, weights j 0 i * q i n) +
    ∑ i : Fin 16, weights j 1 i * heckeCoefficient (q i) n

noncomputable abbrev integralFormCoeff := jetFormCoeff etaCoeff

private theorem coeff_etaForm (i : Fin 16) (n : ℕ) :
    coeffLin 222 n (etaForm i) = (etaCoeff i n : ℂ) := by
  rw [coeffLin_apply, qexp_etaForm, PowerSeries.coeff_map]
  rfl

private theorem cast_heckeCoefficient (q : ℕ → ℤ) (n : ℕ) :
    (heckeCoefficient q n : ℂ) =
      (q (5 * n) : ℂ) + if 5 ∣ n then 5 * (q (n / 5) : ℂ) else 0 := by
  by_cases hn : 5 ∣ n <;> simp [heckeCoefficient, hn]

private theorem coeff_hecke_etaForm (i : Fin 16) (n : ℕ) :
    coeffLin 222 n (T (etaForm i)) = (heckeCoefficient (etaCoeff i) n : ℂ) := by
  rw [coeffLin_apply,
    Paper60.CharacterHeckeWork.Hecke510.coeff_hecke (by decide) (by decide),
    cast_heckeCoefficient]
  simp only [← coeffLin_apply, coeff_etaForm, Nat.cast_ofNat]

/-- The analytic coefficient of a trace witness is the cast of the corresponding
integral Euler coefficient. -/
theorem formCoeff_eq_integral (j : Fin 3) (n : ℕ) :
    formCoeff j n = (integralFormCoeff j n : ℂ) := by
  rw [formCoeff, ← coeffLin_apply]
  simp [certificateForm, integralFormCoeff, jetFormCoeff, map_smul, smul_eq_mul, coeff_etaForm,
    coeff_hecke_etaForm]

/-- The remaining verification consists entirely of these integral Euler
coefficient identities. -/
def JetCheck (q : Fin 16 → ℕ → ℤ) : Prop :=
  jetFormCoeff q 0 1 = 0 ∧ jetFormCoeff q 1 1 = -12 ∧ jetFormCoeff q 2 1 = 4 ∧
    ∀ n ≤ 76, heckeCoefficient (jetFormCoeff q 0) n = jetFormCoeff q 1 n ∧
      heckeCoefficient (jetFormCoeff q 1) n = jetFormCoeff q 1 n + 11 * jetFormCoeff q 0 n ∧
      heckeCoefficient (jetFormCoeff q 2) n = -4 * jetFormCoeff q 2 n

abbrev IntegralCertificate := JetCheck etaCoeff

theorem fourierCertificate_of_integral (h : IntegralCertificate) : FourierCertificate := by
  have he (j : Fin 3) (n : ℕ) :
      heckeCoeff j n = (heckeCoefficient (integralFormCoeff j) n : ℂ) := by
    simp [heckeCoeff, formCoeff_eq_integral, cast_heckeCoefficient]
  obtain ⟨h0, h1, h2, h⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [formCoeff_eq_integral]
    exact_mod_cast h0
  · rw [formCoeff_eq_integral]
    exact_mod_cast h1
  · rw [formCoeff_eq_integral]
    exact_mod_cast h2
  · intro n hn
    obtain ⟨hF, hG, hJ⟩ := h n hn
    simp only [he, formCoeff_eq_integral]
    exact ⟨by exact_mod_cast hF, by exact_mod_cast hG, by exact_mod_cast hJ⟩

theorem integral_of_jetCheck {q : Fin 16 → ℕ → ℤ} (h : JetCheck q)
    (he : ∀ i n, n ≤ 1900 → etaCoeff i n = q i n) : IntegralCertificate := by
  have hc (j : Fin 3) (n : ℕ) (hn : n ≤ 380) :
      jetFormCoeff etaCoeff j n = jetFormCoeff q j n := by
    simp only [jetFormCoeff, heckeCoefficient, he _ n (by omega), he _ (5*n) (by omega),
      he _ (n/5) (by omega)]
  obtain ⟨h0, h1, h2, h⟩ := h
  refine ⟨(hc _ _ (by decide)).trans h0, (hc _ _ (by decide)).trans h1,
    (hc _ _ (by decide)).trans h2, ?_⟩
  intro n hn
  simp only [heckeCoefficient, hc _ n (by omega), hc _ (5*n) (by omega), hc _ (n/5) (by omega)]
  exact h n hn

theorem strictTraceDelta_of_integralCertificate (h : IntegralCertificate) : StrictTraceDelta 222 5 :=
  strictTraceDelta_of_fourierCertificate (fourierCertificate_of_integral h)

end
end Paper60.SectionSeven.Trace222
