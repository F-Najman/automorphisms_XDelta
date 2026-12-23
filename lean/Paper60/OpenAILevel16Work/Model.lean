import Paper60.X13ModelWork.CuspDivisor.Result
import Paper60.IndependentWork.X16Hyperelliptic.Result
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
open CongruenceSubgroup Paper60 Paper60.Analytic TauCeti
open TauCeti.RiemannSurface Subgroup.CompactifiedQuotient UpperHalfPlane
open Paper60.IndependentWork.X13Hyperelliptic Paper60.IndependentWork.X16Hyperelliptic
open Paper60.X13ModelWork.CompactDescent
open scoped MatrixGroups Manifold IntermediateField
noncomputable section
namespace Paper60.OpenAILevel16Work.Model
def idx16 (i : Fin 8) : ℤ := i.val + 1
def mx : Fin 8 → ℤ := ![2,-1,-2,0,-2,1,2,0]
def my : Fin 8 → ℤ := ![2,-1,-4,4,-4,2,2,-1]
def x16 (τ : ℍ) : ℂ := -etaProd 16 Finset.univ idx16 mx τ
def y16 (τ : ℍ) : ℂ := 2 * etaProd 16 Finset.univ idx16 my τ
abbrev X16 := Paper60.Analytic.Curve (Gamma1 16)
abbrev F16curve := MeromorphicFunction X16
def Extends16 (f : F16curve) (g : ℍ → ℂ) : Prop :=
  ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = (g τ : OnePoint ℂ)

theorem XInvariant : ∀ γ ∈ Gamma1 16, ∀ τ : ℍ, x16 (γ • τ) = x16 τ := by
  intro γ hγ τ
  unfold x16
  rw [etaProd_smul_of_mem_Gamma1 16 Finset.univ idx16 mx (by decide) (by decide) hγ τ]

theorem YInvariant : ∀ γ ∈ Gamma1 16, ∀ τ : ℍ, y16 (γ • τ) = y16 τ := by
  intro γ hγ τ
  unfold y16
  rw [etaProd_smul_of_mem_Gamma1 16 Finset.univ idx16 my (by decide) (by decide) hγ τ]

theorem YGrowth_firstColumnBezout16 : ∀ γ : SL(2, ℤ), IsCoprime (γ 0 0) (γ 1 0) := by
  intro γ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h
  refine ⟨γ 1 1, -γ 0 1, ?_⟩
  linear_combination hdet

theorem YGrowth_YGrowth_scaledColumnBezout16 : ∀ γ : SL(2, ℤ), ∀ n c : ℤ, IsCoprime n c → (γ 1 0 = c * (γ 1 1 - γ 1 1) + c) → IsCoprime (n * γ 0 0) c := by
  intro γ n c hn hc
  have hc' : γ 1 0 = c := by simpa using hc
  exact hn.mul_left (by simpa only [hc'] using YGrowth_firstColumnBezout16 γ)

theorem YGrowth_YGrowth_vecMul_nonintegral16 : ∀ (b : ℤ), 1 ≤ b → b ≤ 8 → ∀ (γ : SL(2, ℤ)) (s : Fin 2 → ℤ), Matrix.vecMul (![ ((b : ℝ) / 16), 0 ] : Fin 2 → ℝ) ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) ≠ fun i ↦ (s i : ℝ) := by
  intro b hb hb' γ s h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
  have e0 : b * γ 0 0 = 16 * s 0 := by
    have he : (b : ℝ) * γ 0 0 = 16 * s 0 := by rw [← h0]; ring
    exact_mod_cast he
  have e1 : b * γ 0 1 = 16 * s 1 := by
    have he : (b : ℝ) * γ 0 1 = 16 * s 1 := by rw [← h1]; ring
    exact_mod_cast he
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hh := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at hh
  have hh : b = 16 * (s 0 * γ 1 1 - s 1 * γ 1 0) := by
    linear_combination (γ 1 1) * e0 - (γ 1 0) * e1 - b * hd
  omega

theorem Nonconstant_XBernoulliNumeratorAtTwo16 : (∑ i : Fin 8, mx i * (6 * (idx16 i * 2 % 16)^2 - 96 * (idx16 i * 2 % 16) + 256)) = (768 : ℤ) := by
  decide

theorem AnalyticEquation_FractDiv16 : ∀ n : ℤ, Int.fract ((n : ℝ) / 16) = ((n % 16 : ℤ) : ℝ) / 16 := by
  intro n
  rw [Int.fract_eq_iff]
  have h0 : (0 : ℤ) ≤ n % 16 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 16 < 16 := Int.emod_lt_of_pos n (by norm_num)
  refine ⟨by positivity, ?_, n / 16, ?_⟩
  · rw [div_lt_one (by norm_num)]; exact_mod_cast h1
  · have h' : (n : ℝ) = ((n % 16 : ℤ) : ℝ) + 16 * ((n / 16 : ℤ) : ℝ) := by
      rw [Int.emod_def]; push_cast; ring
    rw [h']; ring

theorem Nonconstant_Nonconstant_TwoBernoulliSum16 : (∑ i : Fin 8, (mx i : ℝ) * bernoulliFun 2 (((idx16 i * 2 % 16 : ℤ) : ℝ) / 16)) = (1 / 2 : ℝ) := by
  norm_num [Fin.sum_univ_succ, mx, idx16, bernoulliFun, Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two]

theorem AnalyticEquation_ScaledMatrixEntries16 : ∀ (a b c d n k r s u v : ℤ), a*d-b*c=1 → n*k=16 → c=k*r → u*(n*a)+v*r=1 → s=16*b*u+d*v → (n*a)*s-v*n=16*b ∧ r*s+u*n=d := by
  intro a b c d n k r s u v hdet hk hc huv hs
  have hd : a*d-b*(k*r)=1 := by simpa only [← hc] using hdet
  subst s
  constructor
  · calc
      (n*a)*(16*b*u+d*v)-v*n = 16*b*(u*(n*a)+v*r)+v*n*(a*d-b*(k*r)-1)+v*(n*k-16)*b*r := by ring
      _ = 16*b := by rw [huv, hd, hk]; ring
  · calc
      r*(16*b*u+d*v)+u*n = d*(u*(n*a)+v*r)-u*n*(a*d-b*(k*r))+u*n+u*b*r*(16-n*k) := by ring
      _ = d := by rw [huv, hd, hk]; ring

theorem AnalyticEquation_AnalyticEquation_ScaledBezout16 : ∀ (γ : SL(2, ℤ)) (n k r : ℤ), n * k = 16 → γ 1 0 = k * r → IsCoprime n r → IsCoprime (n * γ 0 0) r := by
  intro γ n k r _ hc hn
  obtain ⟨u, v, huv⟩ := YGrowth_firstColumnBezout16 γ
  have ha : IsCoprime (γ 0 0) r := by
    refine ⟨u, v * k, ?_⟩
    rw [hc] at huv
    simpa only [mul_assoc] using huv
  exact hn.mul_left ha

theorem DegreeTwo_XNegativeBernoulliResidues16 : ∀ j : Fin 16, ((∑ i : Fin 8, mx i * (6 * (idx16 i * (j.val : ℤ) % 16)^2 - 96 * (idx16 i * (j.val : ℤ) % 16) + 256)) < (0 : ℤ)) ↔ (j.val = 6 ∨ j.val = 10) := by
  intro j
  fin_cases j <;> decide

theorem PoleDivisor_XProperGcdNegativeNumerator16 : ∀ d a : ℤ, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) → ((∑ i : Fin 8, mx i * (6 * (idx16 i * (a * (16 / d)) % 16)^2 - 96 * (idx16 i * (a * (16 / d)) % 16) + 256)) < 0 ↔ d = 8 ∧ (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13)) := by
  intro d a hd
  have hper (i : Fin 8) (k : ℤ) : idx16 i * (a * k) % 16 = idx16 i * ((a % 16) * k) % 16 := by
    have ha : a = a % 16 + 16 * (a / 16) := by omega
    conv_lhs => rw [ha]
    have he : idx16 i * ((a % 16 + 16 * (a / 16)) * k) = idx16 i * ((a % 16) * k) + (idx16 i * (a / 16) * k) * 16 := by ring
    rw [he, Int.add_mul_emod_self_right]
  simp_rw [hper]
  have hlo := Int.emod_nonneg a (by norm_num : (16 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 16)
  interval_cases (a % 16) <;> rcases hd with rfl | rfl | rfl | rfl <;> norm_num [Fin.sum_univ_succ, idx16, mx]

theorem DegreeTwo_DegreeTwo_XPolarBernoulliNumerator16 : ∀ j : Fin 16, (j.val = 6 ∨ j.val = 10) → (∑ i : Fin 8, mx i * (6 * (idx16 i * (j.val : ℤ) % 16)^2 - 96 * (idx16 i * (j.val : ℤ) % 16) + 256)) = (-768 : ℤ) := by
  intro j
  fin_cases j <;> decide

theorem PoleDivisor_PoleDivisor_XGcdEightNumerator16 : ∀ a : ℤ, (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13) → (∑ i : Fin 8, mx i * (6 * (idx16 i * (a * 2) % 16)^2 - 96 * (idx16 i * (a * 2) % 16) + 256)) = (-768 : ℤ) := by
  intro a ha
  have hp (i : Fin 8) : idx16 i * (a * 2) % 16 = idx16 i * ((a % 16) * 2) % 16 := by
    have he : a = a % 16 + 16 * (a / 16) := by omega
    conv_lhs => rw [he]
    have h : idx16 i * ((a % 16 + 16 * (a / 16)) * 2) = idx16 i * ((a % 16) * 2) + (idx16 i * (a / 16) * 2) * 16 := by ring
    rw [h, Int.add_mul_emod_self_right]
  simp_rw [hp]
  rcases ha with h | h | h | h <;> rw [h] <;> norm_num [Fin.sum_univ_succ, idx16, mx]

theorem DegreeTwo_XProperGcdPolarNumerator16 : ∀ a : ℤ, (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13) → (∑ i : Fin 8, mx i * (6 * (idx16 i * (a * (16 / (8 : ℤ))) % 16)^2 - 96 * (idx16 i * (a * (16 / (8 : ℤ))) % 16) + 256)) = (-768 : ℤ) := by
  intro a ha
  have hr : (a * (16 / (8 : ℤ))) % 16 = 6 ∨ (a * (16 / (8 : ℤ))) % 16 = 10 := by
    norm_num at ⊢
    rcases ha with h | h | h | h
    · left; omega
    · right; omega
    · left; omega
    · right; omega
  have aux : ∀ b : ℤ, b % 16 = 6 ∨ b % 16 = 10 → (∑ i : Fin 8, mx i * (6 * (idx16 i * b % 16)^2 - 96 * (idx16 i * b % 16) + 256)) = (-768 : ℤ) := by
    intro b hb
    have he : ∀ i : Fin 8, idx16 i * b % 16 = idx16 i * (b % 16) % 16 := by
      intro i
      rw [Int.mul_emod (idx16 i) b, Int.mul_emod (idx16 i) (b % 16), Int.emod_emod]
    simp only [he]
    rcases hb with h | h
    · rw [h]
      exact DegreeTwo_DegreeTwo_XPolarBernoulliNumerator16 (6 : Fin 16) (Or.inl rfl)
    · rw [h]
      exact DegreeTwo_DegreeTwo_XPolarBernoulliNumerator16 (10 : Fin 16) (Or.inr rfl)
  exact aux _ hr

theorem PoleDivisor_ScaledMatrix16 : ∀ (γ : SL(2, ℤ)) (n k r : ℤ), n * k = 16 → γ 1 0 = k * r → IsCoprime n r → ∃ (δ : SL(2, ℤ)) (s : ℤ), δ 0 0 = n * γ 0 0 ∧ δ 1 0 = r ∧ δ 0 0 * s + δ 0 1 * n = 16 * γ 0 1 ∧ δ 1 0 * s + δ 1 1 * n = γ 1 1 := by
  intro γ n k r hnk hc hcop
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨u, v, huv⟩ := AnalyticEquation_AnalyticEquation_ScaledBezout16 γ n k r hnk hc hcop
  let δ : SL(2, ℤ) := ⟨!![n * γ 0 0, -v; r, u], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  let s : ℤ := 16 * γ 0 1 * u + γ 1 1 * v
  have hs := AnalyticEquation_ScaledMatrixEntries16 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) n k r s u v hdet hnk hc huv rfl
  refine ⟨δ, s, rfl, rfl, ?_, ?_⟩
  · change (n * γ 0 0) * s + (-v) * n = 16 * γ 0 1
    linear_combination hs.1
  · exact hs.2

theorem PoleDivisor_PoleDivisor_ScaleSmul16 : ∀ (γ : SL(2, ℤ)) (n k r : ℤ) (hn : 0 < (n : ℝ)) (hk : 0 < (k : ℝ)), n * k = 16 → γ 1 0 = k * r → IsCoprime n r → ∃ (δ : SL(2, ℤ)) (s : ℤ), δ 0 0 = n * γ 0 0 ∧ ∀ τ : ℍ, scale 16 (γ • τ) = δ • aff ((k : ℝ) / n) ((s : ℝ) / n) (div_pos hk hn) τ := by
  intro γ n k r hn hk hnk hc hcop
  obtain ⟨δ, s, ha, hr, hb, hd⟩ := PoleDivisor_ScaledMatrix16 γ n k r hnk hc hcop
  refine ⟨δ, s, ha, fun τ ↦ ?_⟩
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnk' : (n : ℂ) * (k : ℂ) = 16 := by exact_mod_cast hnk
  have hc' : (γ 1 0 : ℂ) = (k : ℂ) * (r : ℂ) := by exact_mod_cast hc
  have ha' : (δ 0 0 : ℂ) = (n : ℂ) * (γ 0 0 : ℂ) := by exact_mod_cast ha
  have hr' : (δ 1 0 : ℂ) = (r : ℂ) := by exact_mod_cast hr
  have hb' : (δ 0 0 : ℂ) * (s : ℂ) + (δ 0 1 : ℂ) * (n : ℂ) = 16 * (γ 0 1 : ℂ) := by exact_mod_cast hb
  have hd' : (δ 1 0 : ℂ) * (s : ℂ) + (δ 1 1 : ℂ) * (n : ℂ) = (γ 1 1 : ℂ) := by exact_mod_cast hd
  apply UpperHalfPlane.ext
  rw [coe_scale, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_aff]
  simp only [algebraMap_int_eq, eq_intCast]
  push_cast
  have hnum : (δ 0 0 : ℂ) * ((k : ℂ) / n * (τ : ℂ) + (s : ℂ) / n) + (δ 0 1 : ℂ) = 16 * ((γ 0 0 : ℂ) * τ + γ 0 1) / n := by
    field_simp [hn0]
    linear_combination ((k : ℂ) * (τ : ℂ)) * ha' + hb' + ((γ 0 0 : ℂ) * (τ : ℂ)) * hnk'
  have hden : (δ 1 0 : ℂ) * ((k : ℂ) / n * (τ : ℂ) + (s : ℂ) / n) + (δ 1 1 : ℂ) = ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) / n := by
    field_simp [hn0]
    linear_combination ((k : ℂ) * (τ : ℂ)) * hr' + hd' - (τ : ℂ) * hc'
  rw [hnum, hden, div_div_div_cancel_right₀ hn0, mul_div_assoc]

theorem Genus16_cuspGrowth_comp_scale16 : ∀ {F : ℍ → ℂ}, CuspGrowth F → (∀ γ : SL(2, ℤ), ∃ (n k r : ℤ), 0 < (n : ℝ) ∧ 0 < (k : ℝ) ∧ n * k = 16 ∧ γ 1 0 = k * r ∧ IsCoprime n r) → CuspGrowth (fun τ ↦ F (scale 16 τ)) := by
  intro F hF hs γ
  obtain ⟨n, k, r, hn, hk, hnk, hr, hc⟩ := hs γ
  obtain ⟨δ, s, _, h⟩ := PoleDivisor_PoleDivisor_ScaleSmul16 γ n k r hn hk hnk hr hc
  obtain ⟨c, hc⟩ := hF δ
  refine ⟨c * ((k : ℝ) / n), ?_⟩
  have hh := hc.comp_tendsto (tendsto_aff ((k : ℝ) / n) ((s : ℝ) / n) (div_pos hk hn))
  simp only [Function.comp_def, aff_im] at hh
  exact hh.congr (fun τ ↦ (congrArg F (h τ)).symm) (fun τ ↦ by ring_nf)

theorem Genus18_CompactCoordinates16 : ∀ (hx : MDiff x16) (hy : MDiff y16) (gx : CuspGrowth x16) (gy : CuspGrowth y16), ∃ f g : F16curve, Extends16 f x16 ∧ Extends16 g y16 := by
  intro hx hy gx gy
  refine ⟨meromorphicOfInvariant (Gamma1 16) x16 hx XInvariant gx, meromorphicOfInvariant (Gamma1 16) y16 hy YInvariant gy, ?_, ?_⟩
  · intro τ
    exact meromorphicOfInvariant_ofQuotient_mk _ _ _ _ τ
  · intro τ
    exact meromorphicOfInvariant_ofQuotient_mk _ _ _ _ τ

theorem Genus16_ScaleFactors16 : ∀ γ : SL(2, ℤ), ∃ (n k r : ℤ), 0 < (n : ℝ) ∧ 0 < (k : ℝ) ∧ n * k = 16 ∧ γ 1 0 = k * r ∧ IsCoprime n r := by
  intro γ
  let c : ℤ := γ 1 0
  change ∃ (n k r : ℤ), 0 < (n : ℝ) ∧ 0 < (k : ℝ) ∧ n * k = 16 ∧ c = k * r ∧ IsCoprime n r
  by_cases h16 : (16 : ℤ) ∣ c
  · obtain ⟨r, hr⟩ := h16
    exact ⟨1, 16, r, by norm_num, by norm_num, by norm_num, hr, ⟨1, 0, by ring⟩⟩
  have hodd : ∀ r : ℤ, ¬ (2 : ℤ) ∣ r → ∀ j : ℕ, IsCoprime ((2 : ℤ) ^ j) r := by
    intro r hr j
    have hp : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have h := (hp.irreducible.coprime_iff_not_dvd).mpr hr
    induction j with
    | zero => exact ⟨1, 0, by ring⟩
    | succ j ih => rw [pow_succ]; exact ih.mul_left h
  by_cases h8 : (8 : ℤ) ∣ c
  · obtain ⟨r, hr⟩ := h8
    have ho : ¬ (2 : ℤ) ∣ r := by
      rintro ⟨s, hs⟩
      exact h16 ⟨s, by rw [hr, hs]; ring⟩
    exact ⟨2, 8, r, by norm_num, by norm_num, by norm_num, hr, by simpa using hodd r ho 1⟩
  by_cases h4 : (4 : ℤ) ∣ c
  · obtain ⟨r, hr⟩ := h4
    have ho : ¬ (2 : ℤ) ∣ r := by
      rintro ⟨s, hs⟩
      exact h8 ⟨s, by rw [hr, hs]; ring⟩
    exact ⟨4, 4, r, by norm_num, by norm_num, by norm_num, hr, by norm_num at *; exact hodd r ho 2⟩
  by_cases h2 : (2 : ℤ) ∣ c
  · obtain ⟨r, hr⟩ := h2
    have ho : ¬ (2 : ℤ) ∣ r := by
      rintro ⟨s, hs⟩
      exact h4 ⟨s, by rw [hr, hs]; ring⟩
    exact ⟨8, 2, r, by norm_num, by norm_num, by norm_num, hr, by simpa only [show (2 : ℤ) ^ 3 = 8 by norm_num] using hodd r ho 3⟩
  exact ⟨16, 1, c, by norm_num, by norm_num, by norm_num, by ring, by simpa only [show (2 : ℤ) ^ 4 = 16 by norm_num] using hodd c h2 4⟩

theorem Genus16_CompactCoordinateUnique16 : ∀ {f g : F16curve} {h : ℍ → ℂ}, Extends16 f h → Extends16 g h → f = g := by
  intro f g h hf hg
  apply Subgroup.CompactifiedQuotient.meromorphicFunction_ext
  intro τ
  exact (hf τ).trans (hg τ).symm

theorem Genus16_Genus16_CompactPolynomialRelation16 : ∀ (P : Polynomial ℂ) (m : ℕ) {f g : F16curve}, Extends16 f x16 → Extends16 g y16 → (∀ τ : ℍ, y16 τ ^ m = P.eval (x16 τ)) → g ^ m = Polynomial.aeval f P := by
  intro P m f g hf hg h
  apply Subgroup.CompactifiedQuotient.meromorphicFunction_ext
  intro τ
  rw [MeromorphicFunction.pow_apply_of_eq_coe (hg τ), MeromorphicFunction.aeval_apply_of_eq_coe (hf τ), h τ]

theorem ModularCount18_YPoleNumerator16 : ∀ j : Fin 16, (∑ i : Fin 8, my i * (6 * (idx16 i * (j.val : ℤ) % 16)^2 - 96 * (idx16 i * (j.val : ℤ) % 16) + 256)) < (0 : ℤ) ↔ j.val = 6 ∨ j.val = 10 := by
  intro j
  fin_cases j <;> norm_num [Fin.sum_univ_succ, my, idx16]

theorem ModularCount18_YPolarBernoulliNumerator16 : ∀ j : Fin 16, (j.val = 6 ∨ j.val = 10) → (∑ i : Fin 8, my i * (6 * (idx16 i * (j.val : ℤ) % 16)^2 - 96 * (idx16 i * (j.val : ℤ) % 16) + 256)) = (-1920 : ℤ) := by
  intro j
  fin_cases j <;> norm_num [Fin.sum_univ_succ, my, idx16]

theorem ModularCount18_YProperGcdPolarNumerator16 : ∀ a : ℤ, (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13) → (∑ i : Fin 8, my i * (6 * (idx16 i * (a * (16 / (8 : ℤ))) % 16)^2 - 96 * (idx16 i * (a * (16 / (8 : ℤ))) % 16) + 256)) = (-1920 : ℤ) := by
  intro a ha
  change (∑ i : Fin 8, my i * (6 * (idx16 i * (a * 2) % 16)^2 - 96 * (idx16 i * (a * 2) % 16) + 256)) = -1920
  have h (i : Fin 8) : idx16 i * (a * 2) % 16 = idx16 i * (a % 16 * 2) % 16 := by
    rw [Int.mul_emod (idx16 i) (a * 2), Int.mul_emod (idx16 i) (a % 16 * 2), Int.mul_emod a 2, Int.mul_emod (a % 16) 2, Int.emod_emod]
  rcases ha with ha | ha | ha | ha <;> simp_rw [h, ha] <;> norm_num [Fin.sum_univ_succ, my, idx16]

theorem ModularCount18_YProperGcdNegativeNumerator16 : ∀ d a : ℤ, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) → ((∑ i : Fin 8, my i * (6 * (idx16 i * (a * (16 / d)) % 16)^2 - 96 * (idx16 i * (a * (16 / d)) % 16) + 256)) < 0 ↔ d = 8 ∧ (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13)) := by
  intro d a hd
  have h (i : Fin 8) : idx16 i * (a * (16 / d)) % 16 = idx16 i * (a % 16 * (16 / d)) % 16 := by
    rw [Int.mul_emod (idx16 i) (a * (16 / d)), Int.mul_emod (idx16 i) (a % 16 * (16 / d)), Int.mul_emod a (16 / d), Int.mul_emod (a % 16) (16 / d), Int.emod_emod]
  simp_rw [h]
  have h0 := Int.emod_nonneg a (by decide : (16 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 16)
  rcases hd with rfl | rfl | rfl | rfl <;> interval_cases (a % 16) <;> norm_num [Fin.sum_univ_succ, my, idx16]

theorem ModularCount18_CompactCoordinatesUniquePair16 : ∀ {f g f' g' : F16curve}, Extends16 f x16 → Extends16 g y16 → Extends16 f' x16 → Extends16 g' y16 → (f, g) = (f', g') := by
  intro f g f' g' hf hg hf' hg'
  have hx : f = f' := Genus16_CompactCoordinateUnique16 hf hf'
  have hy : g = g' := Genus16_CompactCoordinateUnique16 hg hg'
  rw [hx, hy]

theorem ModularCount20_MDiffEtaProd16 : ∀ e : Fin 8 → ℤ, MDiff (etaProd 16 Finset.univ idx16 e) := by
  intro e
  rw [UpperHalfPlane.mdifferentiable_iff]
  let r : Fin 8 → Fin 2 → ℝ := fun i j ↦ ((Paper60.IndependentWork.X13Hyperelliptic.row idx16 i j : ℤ) : ℝ) / 16
  have hn (i : Fin 8) (s : Fin 2 → ℤ) : r i ≠ fun j ↦ (s j : ℝ) := by
    intro h
    have h0 := congrFun h 0
    simp [r, Paper60.IndependentWork.X13Hyperelliptic.row, idx16] at h0
    have hi : (i.val : ℝ) < 8 := by exact_mod_cast i.isLt
    have hj : (0 : ℝ) ≤ i.val := by positivity
    have hs : (0 : ℝ) < (s 0 : ℝ) := by linarith
    have ht : (s 0 : ℝ) < 1 := by linarith
    have hs' : (0 : ℤ) < s 0 := by exact_mod_cast hs
    have ht' : s 0 < (1 : ℤ) := by exact_mod_cast ht
    omega
  have hm : Set.MapsTo (fun z : ℂ ↦ 16 * z) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z hz ↦ by
    change 0 < ((16 : ℂ) * z).im
    simpa using mul_pos (by norm_num : (0 : ℝ) < 16) hz
  have hd (i : Fin 8) : DifferentiableOn ℂ (fun z : ℂ ↦ TauCeti.ModularForm.siegelFunction (r i) (16 * z) ^ e i) {z : ℂ | 0 < z.im} :=
    ((TauCeti.ModularForm.differentiableOn_siegelFunction _).zpow
      (.inl fun z hz ↦ TauCeti.ModularForm.siegelFunction_ne_zero (hn i) hz)).comp
      ((differentiable_id.const_mul (16 : ℂ)).differentiableOn) hm
  refine (DifferentiableOn.fun_finsetProd fun i (_ : i ∈ (Finset.univ : Finset (Fin 8))) ↦ hd i).congr fun z hz ↦ ?_
  simp [Function.comp_apply, etaProd, siegelProd, r, coe_scale, ofComplex_apply_of_im_pos hz]

theorem YHolomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) y16 := by
  have hprod := ModularCount20_MDiffEtaProd16 my
  rw [UpperHalfPlane.mdifferentiable_iff] at hprod ⊢
  exact (hprod.const_mul (2 : ℂ)).congr fun z _ ↦ rfl

theorem AnalyticEquation_XHolomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) x16 := by
  unfold x16
  exact (ModularCount20_MDiffEtaProd16 mx).neg

theorem Nonconstant_SiegelProdTransform16 : ∀ (e : Fin 8 → ℤ) (γ : SL(2, ℤ)), ∃ ε : ℂ, ε ^ 12 = 1 ∧ ∀ w : ℍ, siegelProd 16 Finset.univ idx16 e (γ • w) = (∏ i : Fin 8, ε ^ e i) * ∏ i : Fin 8, TauCeti.ModularForm.siegelFunction (Matrix.vecMul (fun j ↦ (row idx16 i j : ℝ) / ((16 : ℕ) : ℝ)) ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))) (w : ℂ) ^ e i := by
  intro e γ
  obtain ⟨ε, hε, h⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul γ
  refine ⟨ε, hε, ?_⟩
  intro w
  unfold siegelProd
  simp only [h, mul_zpow, Finset.prod_mul_distrib]

theorem Genus18_SiegelFirstCoordinate16 : ∀ (i : Fin 8) (γ : SL(2, ℤ)), (Matrix.vecMul (fun j ↦ (row idx16 i j : ℝ) / ((16 : ℕ) : ℝ)) ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))) 0 = ((idx16 i * γ 0 0 : ℤ) : ℝ) / 16 := by
  intro i γ
  simp [row, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

theorem ModularCount18_CuspOrderNumeratorWidth16 : ∀ (n k : ℤ), 0 < n → 0 < k → n * k = 16 → (k : ℚ) / n * n * (-768 / 3072 : ℚ) = -(k : ℚ) / 4 ∧ (k : ℚ) / n * n * (-1920 / 3072 : ℚ) = -5 * (k : ℚ) / 8 := by
  intro n k hn hk hnk
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  constructor <;> field_simp <;> ring

theorem Genus20_CompactCoordinatesOfSiegelGrowth16 : CuspGrowth (siegelProd 16 Finset.univ idx16 mx) → CuspGrowth (siegelProd 16 Finset.univ idx16 my) → ∃ f g : F16curve, Extends16 f x16 ∧ Extends16 g y16 := by
  intro hx hy
  have gx := Genus16_cuspGrowth_comp_scale16 hx Genus16_ScaleFactors16
  have gy := Genus16_cuspGrowth_comp_scale16 hy Genus16_ScaleFactors16
  apply Genus18_CompactCoordinates16 AnalyticEquation_XHolomorphic YHolomorphic
  · intro γ
    obtain ⟨c, hc⟩ := gx γ
    exact ⟨c, by simpa [x16, etaProd] using hc.neg_left⟩
  · change CuspGrowth (fun τ : ℍ ↦ (2 : ℂ) * siegelProd 16 Finset.univ idx16 my (scale 16 τ))
    exact (cuspGrowth_const (2 : ℂ)).mul gy

theorem XHolomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) x16 := by
  exact AnalyticEquation_XHolomorphic

theorem AnalyticEquation_SiegelProdBigO16 : ∀ (e : Fin 8 → ℤ) (γ : SL(2, ℤ)), (fun w : ℍ ↦ siegelProd 16 Finset.univ idx16 e (γ • w)) =O[atImInfty] (fun w : ℍ ↦ Real.exp (-(Real.pi * (∑ i : Fin 8, (e i : ℝ) * bernoulliFun 2 (((idx16 i * γ 0 0 % 16 : ℤ) : ℝ) / 16))) * w.im)) := by
  intro e γ
  obtain ⟨ε, _, hε⟩ := Nonconstant_SiegelProdTransform16 e γ
  let R : Fin 8 → Fin 2 → ℝ := fun i ↦ Matrix.vecMul (fun j ↦ (row idx16 i j : ℝ) / ((16 : ℕ) : ℝ)) ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))
  have hb : ∀ i : Fin 8, 1 ≤ idx16 i ∧ idx16 i ≤ 8 := by decide
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 8)), (fun w : ℍ ↦ TauCeti.ModularForm.siegelFunction (R i) (w : ℂ) ^ e i) =O[atImInfty] (fun w : ℍ ↦ Real.exp (-(Real.pi * (e i : ℝ) * bernoulliFun 2 (((idx16 i * γ 0 0 % 16 : ℤ) : ℝ) / 16)) * w.im)) := by
    intro i _
    have hnon : ∀ s : Fin 2 → ℤ, R i ≠ fun j ↦ (s j : ℝ) := by
      intro s
      have hrow : (fun j ↦ (row idx16 i j : ℝ) / ((16 : ℕ) : ℝ)) = (![ ((idx16 i : ℝ) / 16), 0 ] : Fin 2 → ℝ) := by
        funext j
        fin_cases j <;> simp [row]
      simpa only [R, hrow] using YGrowth_YGrowth_vecMul_nonintegral16 (idx16 i) (hb i).1 (hb i).2 γ s
    have hfirst : (R i) 0 = ((idx16 i * γ 0 0 : ℤ) : ℝ) / 16 := Genus18_SiegelFirstCoordinate16 i γ
    have h := TauCeti.ModularForm.isBigO_siegelFunction_zpow hnon (e i)
    rwa [hfirst, AnalyticEquation_FractDiv16] at h
  have hf : (fun w : ℍ ↦ siegelProd 16 Finset.univ idx16 e (γ • w)) = (fun w : ℍ ↦ (∏ i : Fin 8, ε ^ e i) * ∏ i : Fin 8, TauCeti.ModularForm.siegelFunction (R i) (w : ℂ) ^ e i) := funext hε
  rw [hf]
  refine ((Asymptotics.IsBigO.finsetProd hterm).const_mul_left _).congr_right fun w ↦ ?_
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem AnalyticEquation_CompactCoordinates16 : ∃ f g : F16curve, Extends16 f x16 ∧ Extends16 g y16 := by
  exact Genus20_CompactCoordinatesOfSiegelGrowth16 (fun γ ↦ ⟨_, AnalyticEquation_SiegelProdBigO16 mx γ⟩) (fun γ ↦ ⟨_, AnalyticEquation_SiegelProdBigO16 my γ⟩)

theorem Nonconstant_X16ScaledDecayAtTwo : ∀ γ : SL(2, ℤ), γ 0 0 = 2 → Filter.Tendsto (fun w : ℍ ↦ siegelProd 16 Finset.univ idx16 mx (γ • w)) atImInfty (nhds 0) := by
  intro γ hγ
  have h := AnalyticEquation_SiegelProdBigO16 mx γ
  rw [hγ, Nonconstant_Nonconstant_TwoBernoulliSum16] at h
  apply h.trans_tendsto
  apply tendsto_exp_neg_mul_im
  positivity

theorem PoleDivisor_BernoulliNumeratorConversion16 : ∀ (e : Fin 8 → ℤ) (t : ℤ), (∑ i : Fin 8, (e i : ℝ) * bernoulliFun 2 (((idx16 i * t % 16 : ℤ) : ℝ) / 16)) = ((↑((∑ i : Fin 8, e i * (6 * (idx16 i * t % 16)^2 - 96 * (idx16 i * t % 16) + 256)) : ℤ) : ℝ) / 1536) := by
  intro e t
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [bernoulliFun_two]
  ring

theorem Nonconstant : ∃ τ σ : ℍ, x16 τ ≠ x16 σ := by
  by_contra! h
  let γ : SL(2, ℤ) := ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩
  have hγ : γ 0 0 = 2 := rfl
  let invScale (w : ℍ) : ℍ := ⟨(16 : ℂ)⁻¹ * (w : ℂ), by simpa using mul_pos (by norm_num : (0 : ℝ) < (16 : ℝ)⁻¹) w.im_pos⟩
  have hs (w : ℍ) : scale 16 (invScale w) = w := by
    apply UpperHalfPlane.ext
    change (16 : ℂ) * ((16 : ℂ)⁻¹ * (w : ℂ)) = (w : ℂ)
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (16 : ℂ) ≠ 0), one_mul]
  let w₀ : ℍ := ⟨Complex.I, by simp⟩
  have hc (w : ℍ) : siegelProd 16 Finset.univ idx16 mx w = siegelProd 16 Finset.univ idx16 mx w₀ := by
    have he := h (invScale w) (invScale w₀)
    simpa only [x16, etaProd, hs, neg_inj] using he
  have hd := Nonconstant_X16ScaledDecayAtTwo γ hγ
  have hz : siegelProd 16 Finset.univ idx16 mx w₀ = 0 :=
    tendsto_nhds_unique (show Filter.Tendsto (fun w : ℍ ↦ siegelProd 16 Finset.univ idx16 mx (γ • w)) atImInfty (nhds (siegelProd 16 Finset.univ idx16 mx w₀)) by simpa only [hc] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℍ ↦ siegelProd 16 Finset.univ idx16 mx w₀) atImInfty _)) hd
  refine (Finset.prod_ne_zero_iff.mpr ?_) hz
  intro i hi
  apply zpow_ne_zero
  apply TauCeti.ModularForm.siegelFunction_ne_zero
  all_goals try exact w₀.im_pos
  have hh : 1 ≤ idx16 i ∧ idx16 i ≤ 8 := by fin_cases i <;> decide
  intro s he
  apply YGrowth_YGrowth_vecMul_nonintegral16 (idx16 i) hh.1 hh.2 (1 : SL(2, ℤ)) s
  convert he using 1
  ext j
  fin_cases j <;> simp [row, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem PoleDivisor_PoleDivisor_SiegelProductPositiveLeadingNorm16 : ∀ (e : Fin 8 → ℤ) (γ : SL(2, ℤ)), ∃ C : ℝ, 0 < C ∧ Filter.Tendsto (fun w : ℍ ↦ ‖siegelProd 16 Finset.univ idx16 e (γ • w)‖ * Real.exp (Real.pi * (∑ i : Fin 8, (e i : ℝ) * bernoulliFun 2 (((idx16 i * γ 0 0 % 16 : ℤ) : ℝ) / 16)) * w.im)) atImInfty (nhds C) := by
  intro e γ
  let r (i : Fin 8) : Fin 2 → ℝ := Matrix.vecMul (fun j ↦ (row idx16 i j : ℝ) / 16) ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))
  open Paper60.X13ModelWork.CuspDivisor in
  have hpos (i : Fin 8) : 0 < lead (fvec (r i)) := by
    apply lead_pos
    apply fvec_not_int
    intro s
    have hi : 1 ≤ idx16 i ∧ idx16 i ≤ 8 := by fin_cases i <;> decide
    have hv : (fun j : Fin 2 ↦ (row idx16 i j : ℝ) / 16) = (![ ((idx16 i : ℝ) / 16), 0 ] : Fin 2 → ℝ) := by
      funext j
      fin_cases j <;> simp [row]
    unfold r
    rw [hv]
    exact YGrowth_YGrowth_vecMul_nonintegral16 (idx16 i) hi.1 hi.2 γ s
  have h0 (i : Fin 8) : Int.fract (r i 0) = ((idx16 i * γ 0 0 % 16 : ℤ) : ℝ) / 16 := by
    change Int.fract (Matrix.vecMul (fun j ↦ (row idx16 i j : ℝ) / ((16 : ℕ) : ℝ)) ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) = _
    rw [Genus18_SiegelFirstCoordinate16, AnalyticEquation_FractDiv16]
  obtain ⟨ε, hε12, hε⟩ := Nonconstant_SiegelProdTransform16 e γ
  have hεn : ‖ε‖ = 1 := by
    have h : ‖ε‖ ^ 12 = 1 := by rw [← norm_pow, hε12, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  open Paper60.X13ModelWork.CuspDivisor in
  refine ⟨∏ i, lead (fvec (r i)) ^ e i, Finset.prod_pos (fun i _ ↦ zpow_pos (hpos i) _), ?_⟩
  open Paper60.X13ModelWork.CuspDivisor Filter in
  refine (tendsto_finsetProd _ fun i _ ↦ (tendsto_norm_siegelFunction_mul_exp (r i)).zpow₀ (e i) (Or.inl (hpos i).ne')).congr fun w ↦ ?_
  have hw : siegelProd 16 Finset.univ idx16 e (γ • w) = (∏ i : Fin 8, ε ^ e i) * ∏ i : Fin 8, TauCeti.ModularForm.siegelFunction (r i) (w : ℂ) ^ e i := hε w
  open Paper60.X13ModelWork.CuspDivisor in
  simp only [hw, norm_prod, norm_zpow, norm_mul, hεn, one_zpow, mul_zpow, Finset.prod_mul_distrib, h0, exp_zpow, Finset.prod_const_one, one_mul]
  congr 1
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem Genus16_PolarGrowthExponents16 : ∀ a : ℤ, (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13) → (∑ i : Fin 8, (mx i : ℝ) * bernoulliFun 2 (((idx16 i * (2 * a) % 16 : ℤ) : ℝ) / 16)) = -(1 / 2 : ℝ) ∧ (∑ i : Fin 8, (my i : ℝ) * bernoulliFun 2 (((idx16 i * (2 * a) % 16 : ℤ) : ℝ) / 16)) = -(5 / 4 : ℝ) := by
  intro a ha
  constructor
  · rw [PoleDivisor_BernoulliNumeratorConversion16, mul_comm (2 : ℤ) a, PoleDivisor_PoleDivisor_XGcdEightNumerator16 a ha]
    norm_num
  · rw [PoleDivisor_BernoulliNumeratorConversion16, mul_comm (2 : ℤ) a]
    have h := ModularCount18_YProperGcdPolarNumerator16 a ha
    norm_num at h
    rw [h]
    norm_num

theorem DegreeTwo_DegreeTwo_ExtensionNonconstant16 : ∀ {f : F16curve}, Extends16 f x16 → ∃ P Q : X16, f P ≠ f Q := by
  intro f hf
  obtain ⟨τ, σ, h⟩ := Nonconstant
  refine ⟨ofQuotient (Quotient.mk _ τ), ofQuotient (Quotient.mk _ σ), ?_⟩
  rw [hf τ, hf σ]
  exact fun he ↦ h (OnePoint.coe_injective he)

theorem Genus16_X16GrowthNumeratorNonneg16 : ∀ (d a : ℤ), (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16) → IsCoprime a d → ¬ (d = 8 ∧ (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13)) → 0 ≤ ∑ i : Fin 8, mx i * (6 * (idx16 i * (a * (16 / d)) % 16)^2 - 96 * (idx16 i * (a * (16 / d)) % 16) + 256) := by
  intro d a hd hc hp
  apply le_of_not_gt
  intro hn
  rcases hd with hd | hd | hd | hd | hd
  · exact hp ((PoleDivisor_XProperGcdNegativeNumerator16 d a (Or.inl hd)).mp hn)
  · exact hp ((PoleDivisor_XProperGcdNegativeNumerator16 d a (Or.inr (Or.inl hd))).mp hn)
  · exact hp ((PoleDivisor_XProperGcdNegativeNumerator16 d a (Or.inr (Or.inr (Or.inl hd)))).mp hn)
  · exact hp ((PoleDivisor_XProperGcdNegativeNumerator16 d a (Or.inr (Or.inr (Or.inr hd)))).mp hn)
  · subst d
    let j : Fin 16 := ⟨(a % 16).toNat, by omega⟩
    have hj : (j.val : ℤ) = a % 16 := by
      dsimp [j]
      omega
    have hneg : (∑ i : Fin 8, mx i * (6 * (idx16 i * (j.val : ℤ) % 16)^2 - 96 * (idx16 i * (j.val : ℤ) % 16) + 256)) < (0 : ℤ) := by
      rw [hj]
      simpa [Int.mul_emod] using hn
    obtain ⟨u, v, huv⟩ := hc
    rcases (DegreeTwo_XNegativeBernoulliResidues16 j).mp hneg with h | h
    · have ha : a % 16 = 6 := by omega
      have he : a % 2 = 0 := by omega
      have hz : u * a % 2 = 0 := by simp [Int.mul_emod, he]
      omega
    · have ha : a % 16 = 10 := by omega
      have he : a % 2 = 0 := by omega
      have hz : u * a % 2 = 0 := by simp [Int.mul_emod, he]
      omega

theorem Genus16_Y16GrowthNumeratorNonneg : ∀ (d a : ℤ), (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16) → IsCoprime a d → ¬ (d = 8 ∧ (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13)) → 0 ≤ ∑ i : Fin 8, my i * (6 * (idx16 i * (a * (16 / d)) % 16)^2 - 96 * (idx16 i * (a * (16 / d)) % 16) + 256) := by
  intro d a hd hc hp
  apply le_of_not_gt
  intro hn
  rcases hd with hd | hd | hd | hd | hd
  · exact hp ((ModularCount18_YProperGcdNegativeNumerator16 d a (Or.inl hd)).mp hn)
  · exact hp ((ModularCount18_YProperGcdNegativeNumerator16 d a (Or.inr (Or.inl hd))).mp hn)
  · exact hp ((ModularCount18_YProperGcdNegativeNumerator16 d a (Or.inr (Or.inr (Or.inl hd)))).mp hn)
  · exact hp ((ModularCount18_YProperGcdNegativeNumerator16 d a (Or.inr (Or.inr (Or.inr hd)))).mp hn)
  · subst d
    let j : Fin 16 := ⟨(a % 16).toNat, by omega⟩
    have hj : (j.val : ℤ) = a % 16 := by
      dsimp [j]
      omega
    have hneg : (∑ i : Fin 8, my i * (6 * (idx16 i * (j.val : ℤ) % 16)^2 - 96 * (idx16 i * (j.val : ℤ) % 16) + 256)) < (0 : ℤ) := by
      rw [hj]
      simpa [Int.mul_emod] using hn
    obtain ⟨u, v, huv⟩ := hc
    have he : a % 2 = 0 := by
      rcases (ModularCount18_YPoleNumerator16 j).mp hneg with h | h <;> omega
    have hz : u * a % 2 = 0 := by simp [Int.mul_emod, he]
    omega

theorem Genus16_UniqueCompactCoordinates16 : ∃! p : F16curve × F16curve, Extends16 p.1 x16 ∧ Extends16 p.2 y16 := by
  obtain ⟨f, g, hf, hg⟩ := AnalyticEquation_CompactCoordinates16
  refine ⟨(f, g), ⟨hf, hg⟩, ?_⟩
  rintro ⟨f', g'⟩ ⟨hf', hg'⟩
  exact ModularCount18_CompactCoordinatesUniquePair16 hf' hg' hf hg

theorem ModularCount18_CuspOrderBalance16 : ∀ k : ℚ, 2 * (-5 * k / 8) = 5 * (-k / 4) := by
  intro k
  ring

theorem ModularCount18_PolarCuspWidthArithmetic16 : ∀ c m : ℤ, c % 16 = 8 → ((16 : ℤ) ∣ c * m ↔ (2 : ℤ) ∣ m) := by
  intro c m hc
  have h : c = 16 * (c / 16) + 8 := by omega
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t - (c / 16) * m, ?_⟩
    have he : 16 * ((c / 16) * m) + 8 * m = 16 * t := by
      calc
        _ = (16 * (c / 16) + 8) * m := by ring
        _ = c * m := by rw [← h]
        _ = _ := ht
    omega
  · rintro ⟨t, rfl⟩
    refine ⟨(2 * (c / 16) + 1) * t, ?_⟩
    calc
      c * (2 * t) = (16 * (c / 16) + 8) * (2 * t) := congrArg (fun z : ℤ => z * (2 * t)) h
      _ = _ := by ring

theorem ModularCount18_PolarCuspWidthTwoArithmetic16 : ∀ c m : ℤ, c % 16 = 8 → (((16 : ℤ) ∣ c * m ∧ (16 : ℤ) ∣ c ^ 2 * m) ↔ (2 : ℤ) ∣ m) := by
  intro c m hc
  constructor
  · intro h
    exact (ModularCount18_PolarCuspWidthArithmetic16 c m hc).mp h.1
  · intro hm
    have hd := (ModularCount18_PolarCuspWidthArithmetic16 c m hc).mpr hm
    refine ⟨hd, ?_⟩
    obtain ⟨t, ht⟩ := hd
    refine ⟨c * t, ?_⟩
    calc
      c ^ 2 * m = c * (c * m) := by ring
      _ = c * (16 * t) := by rw [ht]
      _ = 16 * (c * t) := by ring

theorem ModularCount20_WidthTwoLaurentOrders16 : ∀ (o : WithTop ℤ) (m : ℤ), (↑(-m) : WithTop ℤ) ≤ o → ¬ (↑(-(m - 1)) : WithTop ℤ) ≤ o → o = (↑(-m) : WithTop ℤ) := by
  intro o m hlo hhi
  induction o using WithTop.recTopCoe with
  | top => exact (hhi le_top).elim
  | coe z =>
    have hz : -m ≤ z := by exact_mod_cast hlo
    have hzn : ¬ -(m - 1) ≤ z := by
      intro h
      apply hhi
      exact_mod_cast h
    have he : z = -m := by omega
    rw [he]

theorem Genus20_CuspGrowthEtaProd16 : ∀ e : Fin 8 → ℤ, CuspGrowth (etaProd 16 Finset.univ idx16 e) := by
  intro e
  change CuspGrowth (fun τ : ℍ ↦ siegelProd 16 Finset.univ idx16 e (scale 16 τ))
  apply Genus16_cuspGrowth_comp_scale16 _ Genus16_ScaleFactors16
  intro γ
  exact ⟨_, AnalyticEquation_SiegelProdBigO16 e γ⟩

theorem ModularCount20_PolarScaledExponents16 : ∀ a : ℤ, (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13) → Real.pi * (∑ i : Fin 8, (mx i : ℝ) * bernoulliFun 2 (((idx16 i * (2 * a) % 16 : ℤ) : ℝ) / 16)) * ((8 : ℝ) / 2) = -(2 * Real.pi) ∧ Real.pi * (∑ i : Fin 8, (my i : ℝ) * bernoulliFun 2 (((idx16 i * (2 * a) % 16 : ℤ) : ℝ) / 16)) * ((8 : ℝ) / 2) = -(5 * Real.pi) := by
  intro a ha
  obtain ⟨hx, hy⟩ := Genus16_PolarGrowthExponents16 a ha
  constructor
  · rw [hx]; ring
  · rw [hy]; ring

theorem ModularCount20_ModularCount20_WidthTwoLaurentOrderOfGrowth16 : ∀ {f : ℍ → ℂ} {C : ℝ} (m : ℤ) (o : WithTop ℤ), 0 < C → Filter.Tendsto (fun τ : ℍ ↦ ‖f τ‖ * Real.exp (-((m : ℝ) * Real.pi) * τ.im)) atImInfty (nhds C) → (∀ k : ℤ, (f =O[atImInfty] (fun τ : ℍ ↦ Real.exp (((k : ℝ) * Real.pi) * τ.im))) ↔ (↑(-k) : WithTop ℤ) ≤ o) → o = (↑(-m) : WithTop ℤ) := by
  intro f C m o hC hlim hiff
  apply ModularCount20_WidthTwoLaurentOrders16 o m
  · apply (hiff m).mp
    have h := (hlim.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun τ : ℍ ↦ Real.exp (((m : ℝ) * Real.pi) * τ.im)) atImInfty)
    refine Asymptotics.isBigO_norm_left.mp (h.congr (fun τ ↦ ?_) (fun τ ↦ one_mul _))
    rw [mul_assoc, ← Real.exp_add, show -((m : ℝ) * Real.pi) * τ.im + ((m : ℝ) * Real.pi) * τ.im = 0 by ring, Real.exp_zero, mul_one]
  · intro h
    have hb := (hiff (m - 1)).mpr h
    have hO := hb.norm_left.mul (Asymptotics.isBigO_refl (fun τ : ℍ ↦ Real.exp (-((m : ℝ) * Real.pi) * τ.im)) atImInfty)
    have hO' : (fun τ : ℍ ↦ ‖f τ‖ * Real.exp (-((m : ℝ) * Real.pi) * τ.im)) =O[atImInfty] (fun τ : ℍ ↦ Real.exp (-Real.pi * τ.im)) := by
      refine hO.congr (fun _ ↦ rfl) (fun τ ↦ ?_)
      rw [← Real.exp_add, Int.cast_sub, Int.cast_one]
      congr 1
      ring
    have hz := hO'.trans_tendsto (tendsto_exp_neg_mul_im Real.pi_pos)
    exact hC.ne' (tendsto_nhds_unique hlim hz)

theorem XGrowth : CuspGrowth x16 := by
  unfold x16
  exact (Genus20_CuspGrowthEtaProd16 mx).neg

theorem YGrowth : CuspGrowth y16 := by
  change CuspGrowth (fun τ : ℍ ↦ (2 : ℂ) * etaProd 16 Finset.univ idx16 my τ)
  exact (cuspGrowth_const (2 : ℂ)).mul (Genus20_CuspGrowthEtaProd16 my)

theorem YDescent : ∃ f : F16curve, Extends16 f y16 := by
  obtain ⟨f, g, hf, hg⟩ := AnalyticEquation_CompactCoordinates16
  exact ⟨g, hg⟩

theorem XDescent : ∃ f : F16curve, Extends16 f x16 := by
  exact AnalyticEquation_CompactCoordinates16.elim (fun f ⟨_, hf, _⟩ ↦ ⟨f, hf⟩)

theorem AnalyticEquation_CompactCoordinateOrderAtCusp16 : ∀ (h : ℍ → ℂ) (hd : MDiff h) (hi : ∀ γ ∈ Gamma1 16, ∀ τ : ℍ, h (γ • τ) = h τ) (hg : CuspGrowth h) (D : ((Gamma1 16).map sl2zToPSL2R).CuspDatum) {f : F16curve}, Extends16 f h → MeromorphicFunction.order (ofCusp D.cuspOrbit) f = _root_.meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D h) 0 := by
  intro h hd hi hg D f hf
  have he : Extends16 (meromorphicOfInvariant (Gamma1 16) h hd hi hg) h := fun τ ↦ meromorphicOfInvariant_ofQuotient_mk (Gamma1 16) hd hi hg τ
  rw [Genus16_CompactCoordinateUnique16 hf he, MeromorphicFunction.order_apply]
  unfold meromorphicOfInvariant
  exact (TauCeti.RiemannSurface.meromorphicOrderAt_congr (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq _ _)).trans (meromorphicOrderAt_ofCusp D fun _ ↦ rfl)

theorem AnalyticEquation_CompactOrderNonnegOfBounded16 : ∀ (h : ℍ → ℂ) (hd : MDiff h) (hi : ∀ γ ∈ Gamma1 16, ∀ τ : ℍ, h (γ • τ) = h τ) (hg : CuspGrowth h) {f : F16curve}, Extends16 f h → ∀ γ : SL(2, ℤ), (fun τ : ℍ ↦ h (γ • τ)) =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ)) → 0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ)) f := by
  intro h hd hi hg f hf γ hb
  obtain ⟨D, hDc, hDs⟩ := ((Gamma1 16).isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul _ _)
  have he : D.cuspOrbit = (Gamma1 16).cuspOrbitOfSL2Z γ := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hDc]
  have hs : ∀ (g : MulAction.stabilizer ((Gamma1 16).map sl2zToPSL2R) D.cusp) (z : ℍ), h (g • z) = h z := by
    intro g z
    exact apply_smul_of_mem_map (Gamma1 16) hi (g : (Gamma1 16).map sl2zToPSL2R).2 z
  have hm := (meromorphicAt_ofCusp_iff D (F := compactifiedOfInvariant (Gamma1 16) h hi) fun _ ↦ rfl).mp
    (meromorphicAt_compactifiedOfInvariant (Gamma1 16) hd hi hg _)
  rw [← he, AnalyticEquation_CompactCoordinateOrderAtCusp16 h hd hi hg D hf]
  have hh := (TauCeti.Subgroup.CuspDatum.isBigO_exp_iff_neg_le_meromorphicOrderAt_cuspExtension D 0 h hs hm).mp (by
    rw [hDs, inv_inv]
    simpa [UpperHalfPlane.sl2zToPSL2R_smul] using hb)
  simpa using hh

theorem Genus18_CompactOrderWidthTwo16 : ∀ (h : ℍ → ℂ) (hd : MDiff h) (hi : ∀ γ ∈ Gamma1 16, ∀ τ : ℍ, h (γ • τ) = h τ) (hg : CuspGrowth h) (D : ((Gamma1 16).map sl2zToPSL2R).CuspDatum) {f : F16curve}, Extends16 f h → D.width = 2 → ∀ (m : ℤ) {C : ℝ}, 0 < C → Filter.Tendsto (fun τ : ℍ ↦ ‖h (D.scaling⁻¹ • τ)‖ * Real.exp (-((m : ℝ) * Real.pi) * τ.im)) atImInfty (nhds C) → MeromorphicFunction.order (ofCusp D.cuspOrbit) f = (↑(-m) : WithTop ℤ) := by
  intro h hd hi hg D f hf hw m C hC hlim
  rw [AnalyticEquation_CompactCoordinateOrderAtCusp16 h hd hi hg D hf]
  have hs : ∀ (g : MulAction.stabilizer ((Gamma1 16).map sl2zToPSL2R) D.cusp) (z : ℍ), h (g • z) = h z :=
    fun g z ↦ apply_smul_of_mem_map (Gamma1 16) hi (g : (Gamma1 16).map sl2zToPSL2R).2 z
  have hm : _root_.MeromorphicAt (TauCeti.Subgroup.CuspDatum.cuspExtension D h) 0 :=
    (meromorphicAt_ofCusp_iff D (F := compactifiedOfInvariant (Gamma1 16) h hi) fun _ ↦ rfl).mp
      (meromorphicAt_compactifiedOfInvariant (Gamma1 16) hd hi hg _)
  refine ModularCount20_ModularCount20_WidthTwoLaurentOrderOfGrowth16 m _ hC hlim ?_
  intro k
  have hk := TauCeti.Subgroup.CuspDatum.isBigO_exp_iff_neg_le_meromorphicOrderAt_cuspExtension D k h hs hm
  rw [hw] at hk
  convert hk using 4 <;> push_cast <;> ring

theorem ModularCount18_PolarBottomRowResidue16 : ∀ a b c d : ℤ, a * d - b * c = 1 → c % 16 = 8 → (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13) → (d % 8 = 3 ∨ d % 8 = 5) := by
  intro a b c d h hc ha
  have hz (x : ℤ) : ((x % 8 : ℤ) : ZMod 8) = (x : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    omega
  have hc0 : (c : ZMod 8) = 0 := by
    rw [← hz c, show c % 8 = 0 by omega]
    simp
  have had : (a : ZMod 8) * (d : ZMod 8) = 1 := by
    have H := congrArg (fun z : ℤ ↦ (z : ZMod 8)) h
    simpa [Int.cast_sub, Int.cast_mul, hc0] using H
  have ha8 : a % 8 = 3 ∨ a % 8 = 5 := by omega
  have hA : (a : ZMod 8) = 3 ∨ (a : ZMod 8) = 5 := by
    rw [← hz a]
    rcases ha8 with h3 | h5
    · left; rw [h3]; rfl
    · right; rw [h5]; rfl
  have H : ∀ A D : ZMod 8, A * D = 1 → (A = 3 ∨ A = 5) → (D = 3 ∨ D = 5) := by decide
  rcases H _ _ had hA with h3 | h5
  · left
    change (d : ZMod 8) = ((3 : ℤ) : ZMod 8) at h3
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h3
    omega
  · right
    change (d : ZMod 8) = ((5 : ℤ) : ZMod 8) at h5
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h5
    omega

theorem ModularCount18_PolarBottomRowDichotomy16 : ∀ d e : ℤ, (d % 8 = 3 ∨ d % 8 = 5) → (e % 8 = 3 ∨ e % 8 = 5) → (∃ j : ℤ, (16 : ℤ) ∣ e - (d + j * 8)) ∨ (∃ j : ℤ, (16 : ℤ) ∣ e - (-d + j * (-8))) := by
  intro d e hd he
  rcases hd with hd | hd <;> rcases he with he | he
  · left
    refine ⟨(e - d) / 8 % 2, ?_⟩
    omega
  · right
    refine ⟨-((e + d) / 8 % 2), ?_⟩
    omega
  · right
    refine ⟨-((e + d) / 8 % 2), ?_⟩
    omega
  · left
    refine ⟨(e - d) / 8 % 2, ?_⟩
    omega

theorem Genus18_CompactCoordinateOrderOnInterior16 : ∀ (h : ℍ → ℂ) (hd : MDiff h) (hi : ∀ γ ∈ Gamma1 16, ∀ τ : ℍ, h (γ • τ) = h τ) (hg : CuspGrowth h) {f : F16curve}, Extends16 f h → ∀ p : MulAction.orbitRel.Quotient ((Gamma1 16).map sl2zToPSL2R) ℍ, 0 ≤ MeromorphicFunction.order (ofQuotient p : X16) f := by
  intro h hd hi hg f hf p
  have hm := meromorphicAt_compactifiedOfInvariant (Gamma1 16) hd hi hg
  have he : Extends16 (MeromorphicFunction.ofMeromorphic hm) h := by
    intro τ
    rw [MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ (continuousAt_compactifiedOfInvariant_ofQuotient _ hd _ (Quotient.mk _ τ))]
    rfl
  rw [Genus16_CompactCoordinateUnique16 hf he, MeromorphicFunction.order_apply]
  rw [TauCeti.RiemannSurface.meromorphicOrderAt_congr (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq hm (ofQuotient p))]
  exact TauCeti.RiemannSurface.meromorphicOrderAt_nonneg_of_continuousAt (continuousAt_compactifiedOfInvariant_ofQuotient _ hd _ p)

theorem Genus18_PolarScaleFactors16 : ∀ γ : SL(2, ℤ), γ 1 0 % 16 = 8 → ∃ (δ : SL(2, ℤ)) (s : ℤ), δ 0 0 = 2 * γ 0 0 ∧ ∀ τ : ℍ, scale 16 (γ • τ) = δ • aff ((8 : ℝ) / 2) ((s : ℝ) / 2) (by norm_num) τ := by
  intro γ hc
  let r : ℤ := γ 1 0 / 8
  have hr : γ 1 0 = 8 * r := by dsimp [r]; omega
  have hodd : r % 2 = 1 := by omega
  have hcop : IsCoprime (2 : ℤ) r := by
    refine ⟨-(r / 2), 1, ?_⟩
    rw [one_mul]
    omega
  exact PoleDivisor_PoleDivisor_ScaleSmul16 γ 2 8 r (by norm_num) (by norm_num) (by norm_num) hr hcop

theorem Genus20_PolarCuspOrderArithmetic16 : ∀ (k : ℚ), k = 8 → 2 * (-(k / 4)) = -4 ∧ 2 * (-5 * k / 8) = -10 := by
  intro k hk
  subst k
  norm_num

theorem ModularCount20_PolarCuspOrderPair16 : ∀ (hx : F16curve) (hy : F16curve), Extends16 hx x16 → Extends16 hy y16 → (∀ γ ∈ Gamma1 16, ∀ τ : ℍ, x16 (γ • τ) = x16 τ) → (∀ γ ∈ Gamma1 16, ∀ τ : ℍ, y16 (γ • τ) = y16 τ) → ∀ (D : ((Gamma1 16).map sl2zToPSL2R).CuspDatum), D.width = 2 → ∀ {A B : ℝ}, 0 < A → 0 < B → Filter.Tendsto (fun τ : ℍ ↦ ‖x16 (D.scaling⁻¹ • τ)‖ * Real.exp (-(2 * Real.pi) * τ.im)) atImInfty (nhds A) → Filter.Tendsto (fun τ : ℍ ↦ ‖y16 (D.scaling⁻¹ • τ)‖ * Real.exp (-(5 * Real.pi) * τ.im)) atImInfty (nhds B) → MeromorphicFunction.order (ofCusp D.cuspOrbit) hx = (-2 : WithTop ℤ) ∧ MeromorphicFunction.order (ofCusp D.cuspOrbit) hy = (-5 : WithTop ℤ) := by
  intro f g hf hg hxi hyi D hD A B hA hB hxl hyl
  constructor
  · simpa using (Genus18_CompactOrderWidthTwo16 x16 AnalyticEquation_XHolomorphic hxi XGrowth D hf hD 2 hA (by simpa using hxl))
  · simpa using (Genus18_CompactOrderWidthTwo16 y16 YHolomorphic hyi YGrowth D hg hD 5 hB (by simpa using hyl))

theorem PoleDivisor_PoleDivisor_SumOfSingleDoublePole16 : ∀ (x : F16curve) (Q : X16), MeromorphicFunction.order Q x = (-2 : WithTop ℤ) → (∀ P : X16, P ≠ Q → 0 ≤ MeromorphicFunction.order P x) → ∑ᶠ P : X16, (-(MeromorphicFunction.order P x).untopD 0).toNat = 2 := by
  classical
  intro x Q hQ hrest
  rw [finsum_eq_single _ Q]
  · rw [hQ]
    decide
  · intro P hP
    have h := hrest P hP
    have hz : 0 ≤ (MeromorphicFunction.order P x).untopD 0 := by
      cases ho : MeromorphicFunction.order P x with
      | top => simp
      | coe n => simpa [ho] using h
    exact Int.toNat_of_nonpos (neg_nonpos.mpr hz)

theorem AnalyticEquation_AnalyticEquation_PolarCuspOrbitUnique16 : ∀ (γ δ : SL(2, ℤ)), γ 1 0 % 16 = 8 → δ 1 0 % 16 = 8 → (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13) → (δ 0 0 % 16 = 3 ∨ δ 0 0 % 16 = 5 ∨ δ 0 0 % 16 = 11 ∨ δ 0 0 % 16 = 13) → (Gamma1 16).cuspOrbitOfSL2Z γ = (Gamma1 16).cuspOrbitOfSL2Z δ := by
  intro γ δ hc he ha hb
  have detone (A : SL(2, ℤ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  have hd := ModularCount18_PolarBottomRowResidue16 _ _ _ _ (detone γ) hc ha
  have hf := ModularCount18_PolarBottomRowResidue16 _ _ _ _ (detone δ) he hb
  have castmod (a : ℤ) : ((a % 16 : ℤ) : ZMod 16) = (a : ZMod 16) := ZMod.intCast_mod a 16
  have hc' : (γ 1 0 : ZMod 16) = 8 := by rw [← castmod, hc]; norm_num
  have he' : (δ 1 0 : ZMod 16) = 8 := by rw [← castmod, he]; norm_num
  have castdvd (a : ℤ) (h : (16 : ℤ) ∣ a) : (a : ZMod 16) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a 16).mpr h
  apply (cuspOrbitOfSL2Z_Gamma1_eq_iff γ δ).mpr
  rcases ModularCount18_PolarBottomRowDichotomy16 _ _ hd hf with ⟨j, hj⟩ | ⟨j, hj⟩
  · have h := castdvd _ hj
    push_cast at h
    exact ⟨j, Or.inl (by simp [hc', he', sub_eq_zero.mp h, add_comm])⟩
  · have h := castdvd _ hj
    push_cast at h
    have h8 : (8 : ZMod 16) = -8 := by decide
    refine ⟨j, Or.inr ?_⟩
    simp only [hc', he']
    constructor <;> first | exact h8 | exact h8.symm | (have hh := sub_eq_zero.mp h; linear_combination hh) | (have hh := sub_eq_zero.mp h; linear_combination -hh)

theorem PoleDivisor_PoleDivisor_PolarCuspClass16 : ∀ γ γ' : SL(2, ℤ), γ 1 0 % 16 = 8 → γ' 1 0 % 16 = 8 → (γ 1 1 % 8 = 3 ∨ γ 1 1 % 8 = 5) → (γ' 1 1 % 8 = 3 ∨ γ' 1 1 % 8 = 5) → (Gamma1 16).cuspOrbitOfSL2Z γ = (Gamma1 16).cuspOrbitOfSL2Z γ' := by
  intro γ γ' hc hc' hd hd'
  have hcast (a b : ℤ) (h : (16 : ℤ) ∣ a - b) : (a : ZMod 16) = (b : ZMod 16) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 16).2 (by exact_mod_cast h)
    simpa only [Int.cast_sub, sub_eq_zero] using hz
  have c : (γ 1 0 : ZMod 16) = 8 := by
    simpa using hcast (γ 1 0) 8 (by omega)
  have c' : (γ' 1 0 : ZMod 16) = 8 := by
    simpa using hcast (γ' 1 0) 8 (by omega)
  rcases ModularCount18_PolarBottomRowDichotomy16 _ _ hd hd' with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine (cuspOrbitOfSL2Z_Gamma1_eq_iff γ γ').2 ⟨j, Or.inl ?_⟩
    have he := hcast _ _ hj
    push_cast at he
    simp [c, c', he, add_comm]
  · refine (cuspOrbitOfSL2Z_Gamma1_eq_iff γ γ').2 ⟨j, Or.inr ?_⟩
    have he := hcast _ _ hj
    push_cast at he
    have h8 : -(8 : ZMod 16) = 8 := by decide
    simp [c, c', he, h8, add_comm] <;>
      rw [sub_eq_add_neg, ← mul_neg, h8] <;> ac_rfl

theorem DegreeTwo_DegreeTwo_CompactXOrderNonnegOnOpen16 : ∀ {f : F16curve}, Extends16 f x16 → ∀ p : MulAction.orbitRel.Quotient ((Gamma1 16).map sl2zToPSL2R) ℍ, 0 ≤ MeromorphicFunction.order (ofQuotient p : X16) f := by
  intro f hf p
  exact Genus18_CompactCoordinateOrderOnInterior16 x16 XHolomorphic XInvariant XGrowth hf p

theorem ModularCount18_PolarRepresentativeArithmetic16 : ∀ (a c : ℤ), c % 16 = 8 → (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13) → (16 : ℤ) ∣ a * c * 2 ∧ (16 : ℤ) ∣ c ^ 2 * 2 ∧ ¬ (16 : ℤ) ∣ a * c := by
  intro a c hc ha
  have h2 : (2 : ℤ) ∣ a * 2 := ⟨a, by ring⟩
  have hc2 : (2 : ℤ) ∣ c * 2 := ⟨c, by ring⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show a * c * 2 = c * (a * 2) by ring]
    exact (ModularCount18_PolarCuspWidthArithmetic16 c (a * 2) hc).2 h2
  · rw [show c ^ 2 * 2 = c * (c * 2) by ring]
    exact (ModularCount18_PolarCuspWidthArithmetic16 c (c * 2) hc).2 hc2
  · rw [mul_comm a c, ModularCount18_PolarCuspWidthArithmetic16 c a hc]
    rcases ha with ha | ha | ha | ha <;> omega

theorem Genus18_PolarLaurentOrders16 : ∀ {f g : F16curve} (D : ((Gamma1 16).map sl2zToPSL2R).CuspDatum), Extends16 f x16 → Extends16 g y16 → (∀ γ ∈ Gamma1 16, ∀ τ : ℍ, x16 (γ • τ) = x16 τ) → (∀ γ ∈ Gamma1 16, ∀ τ : ℍ, y16 (γ • τ) = y16 τ) → D.width = 2 → ∀ {A B : ℝ}, 0 < A → 0 < B → Filter.Tendsto (fun τ : ℍ ↦ ‖x16 (D.scaling⁻¹ • τ)‖ * Real.exp (-(2 * Real.pi) * τ.im)) atImInfty (nhds A) → Filter.Tendsto (fun τ : ℍ ↦ ‖y16 (D.scaling⁻¹ • τ)‖ * Real.exp (-(5 * Real.pi) * τ.im)) atImInfty (nhds B) → MeromorphicFunction.order (ofCusp D.cuspOrbit) f = (-2 : WithTop ℤ) ∧ MeromorphicFunction.order (ofCusp D.cuspOrbit) g = (-5 : WithTop ℤ) := by
  intro f g D hf hg hxi hyi hw A B hA hB hx hy
  constructor
  · simpa using (Genus18_CompactOrderWidthTwo16 x16 XHolomorphic hxi XGrowth D hf hw 2 hA (by simpa using hx))
  · simpa using (Genus18_CompactOrderWidthTwo16 y16 YHolomorphic hyi YGrowth D hg hw 5 hB (by simpa using hy))

theorem ModularCount18_PolarCuspSignedGeneratorArithmetic16 : ∀ a c m : ℤ, c % 16 = 8 → (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13) → (((16 : ℤ) ∣ a * c * m ∧ (16 : ℤ) ∣ c ^ 2 * m) ↔ (2 : ℤ) ∣ m) ∧ ¬ ((16 : ℤ) ∣ a * c * m + 2) := by
  intro a c m hc ha
  have haodd : a % 2 = 1 := by rcases ha with h | h | h | h <;> omega
  constructor
  · constructor
    · rintro ⟨h, _⟩
      rw [show a * c * m = c * (a * m) by ring, ModularCount18_PolarCuspWidthArithmetic16 c (a * m) hc] at h
      have hm := Int.emod_eq_zero_of_dvd h
      rw [Int.mul_emod, haodd, one_mul, Int.emod_emod] at hm
      exact Int.dvd_of_emod_eq_zero hm
    · rintro ⟨j, rfl⟩
      obtain ⟨h₁, h₂, _⟩ := ModularCount18_PolarRepresentativeArithmetic16 a c hc ha
      constructor
      · rw [← mul_assoc]; exact dvd_mul_of_dvd_left h₁ j
      · rw [← mul_assoc]; exact dvd_mul_of_dvd_left h₂ j
  · intro h
    have hc8 : (8 : ℤ) ∣ c := by omega
    have hp : (8 : ℤ) ∣ a * c * m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc8 a) m
    have hs : (8 : ℤ) ∣ a * c * m + 2 := dvd_trans (by norm_num : (8 : ℤ) ∣ 16) h
    have := dvd_sub hs hp
    omega

theorem ModularCount18_QuinticPolarPowerOrders16 : ∀ (f g : F16curve) (Q : X16), MeromorphicFunction.order Q f = (-2 : WithTop ℤ) → MeromorphicFunction.order Q g = (-5 : WithTop ℤ) → MeromorphicFunction.order Q (g ^ 2) = (-10 : WithTop ℤ) ∧ MeromorphicFunction.order Q (f ^ 5) = (-10 : WithTop ℤ) := by
  intro f g Q hf hg
  constructor
  · simpa only [hf, hg] using (show MeromorphicFunction.order Q (g ^ 2) = (-10 : WithTop ℤ) by simp [hg] <;> decide)
  · simp [hf] <;> decide

theorem ModularCount20_PolarRepresentative16 : ∃ γ : SL(2, ℤ), γ 0 0 % 16 = 3 ∧ γ 1 0 % 16 = 8 := by
  refine ⟨⟨!![3, 1; 8, 3], ?_⟩, ?_, ?_⟩
  · norm_num [Matrix.det_fin_two]
  · rfl
  · rfl

theorem ModularCount20_QuinticCoordinateChange16 : ∀ u v : ℂ, v ^ 2 = 8 * (u - 1 / 2) * (u ^ 2 - u + 1 / 2) * (u ^ 2 - 1 / 2) ↔ (2 * v) ^ 2 = (2 * u - 1) * ((2 * u - 1) ^ 2 + 1) * ((2 * u - 1) ^ 2 + 2 * (2 * u - 1) - 1) := by
  intro u v
  constructor
  · intro h
    linear_combination 4 * h
  · intro h
    linear_combination (1 / 4 : ℂ) * h

theorem AnalyticEquation_SiegelProdBoundedOfNumeratorNonneg16 : ∀ (e : Fin 8 → ℤ) (γ : SL(2, ℤ)), 0 ≤ (∑ i : Fin 8, e i * (6 * (idx16 i * γ 0 0 % 16)^2 - 96 * (idx16 i * γ 0 0 % 16) + 256)) → (fun w : ℍ ↦ siegelProd 16 Finset.univ idx16 e (γ • w)) =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ)) := by
  intro e γ hn
  have hB : 0 ≤ ∑ i : Fin 8, (e i : ℝ) * bernoulliFun 2 (((idx16 i * γ 0 0 % 16 : ℤ) : ℝ) / 16) := by
    rw [PoleDivisor_BernoulliNumeratorConversion16]
    exact div_nonneg (by exact_mod_cast hn) (by norm_num)
  refine (AnalyticEquation_SiegelProdBigO16 e γ).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one, mul_one]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hB)) w.im_pos.le)

theorem Genus16_Genus16_XYPoleOrdersDistinct : ∀ (f g : F16curve) (Q : X16), MeromorphicFunction.order Q f = (-2 : WithTop ℤ) → MeromorphicFunction.order Q g = (-5 : WithTop ℤ) → g ≠ f ∧ g ≠ f ^ 5 := by
  intro f g Q hf hg
  have hp := (ModularCount18_QuinticPolarPowerOrders16 f g Q hf hg).2
  constructor
  · intro h
    rw [h, hf] at hg
    norm_num at hg
  · intro h
    rw [h, hp] at hg
    norm_num at hg

theorem Genus18_PolarQuinticTermOrders16 : ∀ (f g : F16curve) (Q : X16), MeromorphicFunction.order Q f = (-2 : WithTop ℤ) → MeromorphicFunction.order Q g = (-5 : WithTop ℤ) → MeromorphicFunction.order Q (g ^ 2) = MeromorphicFunction.order Q (f ^ 5) := by
  intro f g Q hf hg
  obtain ⟨h₂, h₅⟩ := ModularCount18_QuinticPolarPowerOrders16 f g Q hf hg
  exact h₂.trans h₅.symm

theorem ModularCount20_QuinticExpanded16 : ∀ x : ℂ, x * (x ^ 2 + 1) * (x ^ 2 + 2 * x - 1) = x ^ 5 + 2 * x ^ 4 + 2 * x ^ 2 - x := by
  intro x
  ring

theorem Genus20_ScaleBezout16 : ∀ (γ : SL(2, ℤ)) (n k c : ℤ), γ 1 0 = n * c → IsCoprime k c → IsCoprime (k * γ 0 0) c := by
  intro γ n k c hc hkc
  have hdet := γ.property
  rw [Matrix.det_fin_two] at hdet
  have ha : IsCoprime (γ 0 0) c := by
    refine ⟨γ 1 1, -(γ 0 1 * n), ?_⟩
    rw [hc] at hdet
    linear_combination hdet
  exact hkc.mul_left ha

theorem AnalyticEquation_CuspCoprimeAfterScaling16 : ∀ (γ : SL(2, ℤ)) (n k c : ℤ), n * k = 16 → γ 1 0 = n * c → IsCoprime k c → ∃ δ : SL(2, ℤ), δ 0 0 = k * γ 0 0 ∧ δ 1 0 = c := by
  intro γ n k c _ hc hkc
  obtain ⟨r, s, hrs⟩ := Genus20_ScaleBezout16 γ n k c hc hkc
  refine ⟨⟨!![k * γ 0 0, -s; c, r], ?_⟩, rfl, rfl⟩
  change (Matrix.det !![k * γ 0 0, -s; c, r]) = 1
  rw [Matrix.det_fin_two_of]
  nlinarith [hrs]

theorem PoleDivisor_PoleDivisor_ExactPolarOrbitReduction16 : ∀ (x : F16curve) (γ₀ : SL(2, ℤ)), MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ₀) : X16) x = (-2 : WithTop ℤ) → (∀ P : X16, ¬ 0 ≤ MeromorphicFunction.order P x → ∃ γ : SL(2, ℤ), P = ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ) ∧ γ 1 0 % 16 = 8 ∧ (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13)) → ∑ᶠ P : X16, (-(MeromorphicFunction.order P x).untopD 0).toNat = 2 := by
  intro x γ₀ horder hclass
  have hn : ¬ 0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ₀) : X16) x := by
    rw [horder]
    exact not_le_of_gt (show ((↑(-2 : ℤ) : WithTop ℤ)) < (↑(0 : ℤ) : WithTop ℤ) from WithTop.coe_lt_coe.mpr (by decide))
  obtain ⟨δ, hδ, hcδ, haδ⟩ := hclass _ hn
  apply PoleDivisor_PoleDivisor_SumOfSingleDoublePole16 x _ horder
  intro P hP
  by_contra hnP
  obtain ⟨γ, rfl, hcγ, haγ⟩ := hclass P hnP
  apply hP
  rw [hδ, AnalyticEquation_AnalyticEquation_PolarCuspOrbitUnique16 γ δ hcγ hcδ haγ haδ]

theorem PoleDivisor_PoleDivisor_ScaleAtCompositeCusp16 : ∀ (γ : SL(2, ℤ)) (n k c : ℤ), (hn : 0 < n) → (hk : 0 < k) → n * k = 16 → γ 1 0 = n * c → IsCoprime k c → ∃ (δ : SL(2, ℤ)) (s : ℤ), δ 0 0 = k * γ 0 0 ∧ ∀ τ : ℍ, scale 16 (γ • τ) = δ • aff ((n : ℝ) / (k : ℝ)) ((s : ℝ) / (k : ℝ)) (div_pos (by exact_mod_cast hn) (by exact_mod_cast hk)) τ := by
  intro γ n k c hn hk hnk hc hcop
  have hd := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hd
  change γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 at hd
  rw [hc] at hd
  obtain ⟨u, v, huv⟩ := Genus20_ScaleBezout16 γ n k c hc hcop
  let s : ℤ := u * 16 * γ 0 1 + v * γ 1 1
  let δ : SL(2, ℤ) := ⟨!![k * γ 0 0, -v; c, u], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  have hnum : γ 0 0 * s - v = n * γ 0 1 := by
    dsimp [s]
    linear_combination n * (γ 0 1) * huv + v * hd - u * γ 0 0 * γ 0 1 * hnk
  have hden : c * s + k * u = γ 1 1 := by
    dsimp [s]
    linear_combination (γ 1 1) * huv - k * u * hd - c * u * γ 0 1 * hnk
  have hnum' : (γ 0 0 : ℂ) * (s : ℂ) - (v : ℂ) = (n : ℂ) * (γ 0 1 : ℂ) := by exact_mod_cast hnum
  have hden' : (c : ℂ) * (s : ℂ) + (k : ℂ) * (u : ℂ) = (γ 1 1 : ℂ) := by exact_mod_cast hden
  have hnk' : (n : ℂ) * (k : ℂ) = 16 := by exact_mod_cast hnk
  have hc' : (γ 1 0 : ℂ) = (n : ℂ) * (c : ℂ) := by exact_mod_cast hc
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  refine ⟨δ, s, rfl, fun τ ↦ ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_scale, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_aff]
  simp only [δ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', algebraMap_int_eq, eq_intCast]
  push_cast
  have en : (k : ℂ) * (γ 0 0 : ℂ) * ((n : ℂ) / (k : ℂ) * τ + (s : ℂ) / (k : ℂ)) + -(v : ℂ) = (n : ℂ) * (γ 0 0 : ℂ) * τ + (n : ℂ) * (γ 0 1 : ℂ) := by
    rw [← hnum']
    field_simp [hk'] <;> ring
  have ed : (c : ℂ) * ((n : ℂ) / (k : ℂ) * τ + (s : ℂ) / (k : ℂ)) + (u : ℂ) = ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) / (k : ℂ) := by
    rw [hc', ← hden']
    field_simp [hk'] <;> ring
  rw [en, ed, div_div_eq_mul_div, ← mul_div_assoc, ← hnk']
  congr 1
  ring

theorem Genus18_Genus18_CompositeCuspFactorCases16 : ∀ (n k : ℤ), 0 < n → 0 < k → n * k = 16 → (n = 1 ∧ k = 16) ∨ (n = 2 ∧ k = 8) ∨ (n = 4 ∧ k = 4) ∨ (n = 8 ∧ k = 2) ∨ (n = 16 ∧ k = 1) := by
  intro n k hn hk h
  have hn' : n ≤ 16 := by nlinarith [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ k - 1 by omega)]
  interval_cases n <;> omega

theorem Genus18_ScaleCuspComplementCoprime16 : ∀ (n k c : ℤ), (∀ d : ℤ, d ∣ n * c → d ∣ n * k → d ∣ n) → n ≠ 0 → IsCoprime k c := by
  intro n k c h hn
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hc := Int.gcd_dvd_right k c
  have hk := Int.gcd_dvd_left k c
  obtain ⟨z, hz⟩ := h (n * (Int.gcd k c : ℤ)) (mul_dvd_mul_left n hc) (mul_dvd_mul_left n hk)
  have he : n * (1 - (Int.gcd k c : ℤ) * z) = 0 := by linear_combination hz
  have hf := (mul_eq_zero.mp he).resolve_left hn
  have hg : (Int.gcd k c : ℤ) * z = 1 := by omega
  have hp : 0 < (Int.gcd k c : ℤ) := by
    have hn' : (Int.gcd k c : ℤ) ≠ 0 := by intro H; simp [H] at hg
    omega
  have hz' : 0 < z := by
    by_contra H
    have := mul_nonpos_of_nonneg_of_nonpos hp.le (show z ≤ 0 by omega)
    omega
  have hb := mul_nonneg hp.le (show 0 ≤ z - 1 by omega)
  have hh : (Int.gcd k c : ℤ) = 1 := by nlinarith
  exact_mod_cast hh

theorem ModularCount18_ModularCount18_CompositeCuspFactors16 : ∀ b : ℤ, ∃ n k c : ℤ, 0 < n ∧ 0 < k ∧ n * k = 16 ∧ b = n * c ∧ IsCoprime k c := by
  intro b
  have aux (n k c : ℤ) (hn : 0 < n) (hk : 0 < k) (h : n * k = 16) (hc : b = n * c) (ho : ¬ (2 : ℤ) ∣ c) (hs : k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) : ∃ n k c : ℤ, 0 < n ∧ 0 < k ∧ n * k = 16 ∧ b = n * c ∧ IsCoprime k c := by
    refine ⟨n, k, c, hn, hk, h, hc, ?_⟩
    have hm : c % 2 = 1 := by omega
    have hp : IsCoprime (2 : ℤ) c := ⟨-(c / 2), 1, by omega⟩
    rcases hs with rfl | rfl | rfl | rfl
    · exact hp
    · convert hp.pow_left (m := 2) using 1 <;> norm_num
    · convert hp.pow_left (m := 3) using 1 <;> norm_num
    · convert hp.pow_left (m := 4) using 1 <;> norm_num
  by_cases h16 : (16 : ℤ) ∣ b
  · obtain ⟨c, hc⟩ := h16
    exact ⟨16, 1, c, by norm_num, by norm_num, by norm_num, hc, ⟨1, 0, by ring⟩⟩
  by_cases h8 : (8 : ℤ) ∣ b
  · obtain ⟨c, hc⟩ := h8
    exact aux 8 2 c (by norm_num) (by norm_num) (by norm_num) hc (by omega) (by simp)
  by_cases h4 : (4 : ℤ) ∣ b
  · obtain ⟨c, hc⟩ := h4
    exact aux 4 4 c (by norm_num) (by norm_num) (by norm_num) hc (by omega) (by simp)
  by_cases h2 : (2 : ℤ) ∣ b
  · obtain ⟨c, hc⟩ := h2
    exact aux 2 8 c (by norm_num) (by norm_num) (by norm_num) hc (by omega) (by simp)
  exact aux 1 16 b (by norm_num) (by norm_num) (by norm_num) (by simp) h2 (by simp)

theorem ModularCount18_CompositeCuspScale16 : ∀ γ : SL(2, ℤ), ∃ (n k c : ℤ) (hn : 0 < n) (hk : 0 < k), n * k = 16 ∧ γ 1 0 = n * c ∧ IsCoprime k c ∧ ∃ (δ : SL(2, ℤ)) (s : ℤ), δ 0 0 = k * γ 0 0 ∧ ∀ τ : ℍ, scale 16 (γ • τ) = δ • aff ((n : ℝ) / (k : ℝ)) ((s : ℝ) / (k : ℝ)) (div_pos (by exact_mod_cast hn) (by exact_mod_cast hk)) τ := by
  intro γ
  obtain ⟨n, k, c, hn, hk, hnk, hc, hcop⟩ := ModularCount18_ModularCount18_CompositeCuspFactors16 (γ 1 0)
  exact ⟨n, k, c, hn, hk, hnk, hc, hcop, PoleDivisor_PoleDivisor_ScaleAtCompositeCusp16 γ n k c hn hk hnk hc hcop⟩

theorem Genus18_CompositeCuspFiniteCases16 : ∀ b : ℤ, ∃ n k c : ℤ, b = n * c ∧ IsCoprime k c ∧ ((n = 1 ∧ k = 16) ∨ (n = 2 ∧ k = 8) ∨ (n = 4 ∧ k = 4) ∨ (n = 8 ∧ k = 2) ∨ (n = 16 ∧ k = 1)) := by
  intro b
  obtain ⟨n, k, c, hn, hk, hnk, hb, hc⟩ := ModularCount18_ModularCount18_CompositeCuspFactors16 b
  exact ⟨n, k, c, hb, hc, Genus18_Genus18_CompositeCuspFactorCases16 n k hn hk hnk⟩

theorem ModularCount18_CompositeCuspNonpolarNumerators16 : ∀ (a b n k c : ℤ), 0 < n → 0 < k → n * k = 16 → b = n * c → IsCoprime a b → IsCoprime k c → ¬ (b % 16 = 8 ∧ (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13)) → ∀ e : Fin 8 → ℤ, (e = mx ∨ e = my) → 0 ≤ ∑ i : Fin 8, e i * (6 * (idx16 i * (a * k) % 16)^2 - 96 * (idx16 i * (a * k) % 16) + 256) := by
  intro a b n k c hn hk hnk hb hab hkc hnp e he
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    rcases Genus18_Genus18_CompositeCuspFactorCases16 n k hn hk hnk with h | h | h | h | h <;> simp [h.1]
  have hdiv : 16 / n = k := by
    rcases Genus18_Genus18_CompositeCuspFactorCases16 n k hn hk hnk with h | h | h | h | h <;> norm_num [h.1, h.2]
  have han : IsCoprime a n := by
    obtain ⟨r, s, hrs⟩ := hab
    refine ⟨r, s * c, ?_⟩
    rw [hb] at hrs
    linear_combination hrs
  have hnpolar : ¬ (n = 8 ∧ (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13)) := by
    rintro ⟨rfl, ha⟩
    have hk2 : k = 2 := by omega
    subst k
    obtain ⟨r, s, hrs⟩ := hkc
    have hc : c % 2 = 1 := by
      by_contra h
      have hz : c = 2 * (c / 2) := by omega
      have hh : 2 * (r + s * (c / 2)) = 1 := by
        calc
          2 * (r + s * (c / 2)) = r * 2 + s * (2 * (c / 2)) := by ring
          _ = 1 := by rw [← hz]; exact hrs
      omega
    exact hnp ⟨by omega, ha⟩
  rcases he with rfl | rfl
  · simpa only [hdiv] using Genus16_X16GrowthNumeratorNonneg16 n a hn_cases han hnpolar
  · simpa only [hdiv] using Genus16_Y16GrowthNumeratorNonneg n a hn_cases han hnpolar

theorem Genus18_CompositeCuspPolarResidue16 : ∀ (n k c : ℤ), ((n = 1 ∧ k = 16) ∨ (n = 2 ∧ k = 8) ∨ (n = 4 ∧ k = 4) ∨ (n = 8 ∧ k = 2) ∨ (n = 16 ∧ k = 1)) → IsCoprime k c → (n * c % 16 = 8 ↔ n = 8) := by
  intro n k c h hc
  have odd_of_even : ∀ (j : ℤ), k = 2 * j → c % 2 = 1 := by
    intro j hj
    obtain ⟨u, v, huv⟩ := hc
    have hv : 2 * (u * j) + v * c = 1 := by rw [hj] at huv; linear_combination huv
    by_contra hn
    have hz : c = 2 * (c / 2) := by omega
    have he : 2 * (u * j + v * (c / 2)) = 1 := by
      calc
        _ = 2 * (u * j) + v * (2 * (c / 2)) := by ring
        _ = 1 := by rw [← hz]; exact hv
    omega
  rcases h with h | h | h | h | h
  · rcases h with ⟨rfl, hk⟩
    have ho := odd_of_even 8 (by rw [hk]; norm_num)
    omega
  · rcases h with ⟨rfl, hk⟩
    have ho := odd_of_even 4 (by rw [hk]; norm_num)
    omega
  · rcases h with ⟨rfl, hk⟩
    have ho := odd_of_even 2 (by rw [hk]; norm_num)
    omega
  · rcases h with ⟨rfl, hk⟩
    have ho := odd_of_even 1 (by rw [hk]; norm_num)
    omega
  · rcases h with ⟨rfl, hk⟩
    omega

theorem ModularCount18_ModularCount18_CompositeCuspDeterminantCoprime16 : ∀ γ : SL(2, ℤ), IsCoprime (γ 0 0) (γ 1 0) := by
  intro γ
  have h := γ.property
  rw [Matrix.det_fin_two] at h
  refine ⟨γ 1 1, -γ 0 1, ?_⟩
  linear_combination h

theorem Genus18_CompositePolarFactors16 : ∀ (b n k c : ℤ), 0 < n → 0 < k → n * k = 16 → b = n * c → IsCoprime k c → b % 16 = 8 → n = 8 ∧ k = 2 := by
  intro b n k c hn hk hnk hb hc hp
  have hcases := Genus18_Genus18_CompositeCuspFactorCases16 n k hn hk hnk
  have hn8 := (Genus18_CompositeCuspPolarResidue16 n k c hcases hc).mp (hb ▸ hp)
  subst n
  exact ⟨rfl, by omega⟩

theorem Genus20_Genus16_CompositeScaleTranslationArithmetic : ∀ (γ : SL(2, ℤ)) (n k c : ℤ), γ 1 0 = n * c → IsCoprime k c → ∃ u v s : ℤ, u * (k * γ 0 0) + v * c = 1 ∧ γ 0 0 * s - v = n * γ 0 1 ∧ c * s + k * u = γ 1 1 := by
  intro γ n k c hc hkc
  obtain ⟨u, v, huv⟩ := Genus20_ScaleBezout16 γ n k c hc hkc
  have hdet := γ.property
  rw [Matrix.det_fin_two, hc] at hdet
  refine ⟨u, v, n * k * γ 0 1 * u + γ 1 1 * v, huv, ?_, ?_⟩
  · linear_combination (n * γ 0 1) * huv + v * hdet
  · linear_combination (γ 1 1) * huv - (k * u) * hdet

theorem Genus20_EtaProd16BoundedAtNonpolarCusps : ∀ (γ : SL(2, ℤ)), ¬ (γ 1 0 % 16 = 8 ∧ (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13)) → ∀ e : Fin 8 → ℤ, (e = mx ∨ e = my) → (fun τ : ℍ ↦ etaProd 16 Finset.univ idx16 e (γ • τ)) =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ)) := by
  intro γ hnp e he
  obtain ⟨n, k, c, hn, hk, hnk, hc, hkc, δ, s, hδ, hs⟩ := ModularCount18_CompositeCuspScale16 γ
  have hnum := ModularCount18_CompositeCuspNonpolarNumerators16 (γ 0 0) (γ 1 0) n k c hn hk hnk hc (ModularCount18_ModularCount18_CompositeCuspDeterminantCoprime16 γ) hkc hnp e he
  have hb := AnalyticEquation_SiegelProdBoundedOfNumeratorNonneg16 e δ (by simpa [hδ, mul_comm k (γ 0 0)] using hnum)
  refine (hb.comp_tendsto (tendsto_aff ((n : ℝ) / (k : ℝ)) ((s : ℝ) / (k : ℝ)) (div_pos (by exact_mod_cast hn) (by exact_mod_cast hk)))).congr_left (fun τ ↦ ?_)
  change siegelProd 16 Finset.univ idx16 e (δ • aff ((n : ℝ) / (k : ℝ)) ((s : ℝ) / (k : ℝ)) _ τ) = siegelProd 16 Finset.univ idx16 e (scale 16 (γ • τ))
  rw [hs]

theorem ModularCount20_ModularCount20_CompositeNonpolarScaledSiegelBound16 : ∀ (γ : SL(2, ℤ)), ¬ (γ 1 0 % 16 = 8 ∧ (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13)) → ∀ e : Fin 8 → ℤ, (e = mx ∨ e = my) → Asymptotics.IsBigO atImInfty (fun τ : ℍ ↦ siegelProd 16 Finset.univ idx16 e (scale 16 (γ • τ))) (fun _ : ℍ ↦ (1 : ℝ)) := by
  intro γ hnp e he
  obtain ⟨n, k, c, hn, hk, hnk, hc, hcop, δ, s, hδ, hscale⟩ := ModularCount18_CompositeCuspScale16 γ
  have hnum := ModularCount18_CompositeCuspNonpolarNumerators16 (γ 0 0) (γ 1 0) n k c hn hk hnk hc (ModularCount18_ModularCount18_CompositeCuspDeterminantCoprime16 γ) hcop hnp e he
  have hb := AnalyticEquation_SiegelProdBoundedOfNumeratorNonneg16 e δ (by simpa only [hδ, mul_comm k (γ 0 0)] using hnum)
  have hp : 0 < (n : ℝ) / (k : ℝ) := div_pos (by exact_mod_cast hn) (by exact_mod_cast hk)
  have hb' : Asymptotics.IsBigO atImInfty (fun τ : ℍ ↦ siegelProd 16 Finset.univ idx16 e (δ • aff ((n : ℝ) / (k : ℝ)) ((s : ℝ) / (k : ℝ)) hp τ)) (fun _ : ℍ ↦ (1 : ℝ)) :=
    hb.comp_tendsto (Paper60.X13ModelWork.CompactDescent.tendsto_aff ((n : ℝ) / (k : ℝ)) ((s : ℝ) / (k : ℝ)) hp)
  refine hb'.congr_left ?_
  intro τ
  rw [hscale τ]

theorem Genus20_Genus20_CompactOrdersAwayFromPolarRepresentative16 : ∀ (h : ℍ → ℂ) (hd : MDiff h) (hi : ∀ γ ∈ Gamma1 16, ∀ τ : ℍ, h (γ • τ) = h τ) (hg : CuspGrowth h) {f : F16curve}, Extends16 f h → (∀ γ : SL(2, ℤ), ¬ (γ 1 0 % 16 = 8 ∧ (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13)) → (fun τ : ℍ ↦ h (γ • τ)) =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ))) → ∀ γ₀ : SL(2, ℤ), γ₀ 1 0 % 16 = 8 → (γ₀ 0 0 % 16 = 3 ∨ γ₀ 0 0 % 16 = 5 ∨ γ₀ 0 0 % 16 = 11 ∨ γ₀ 0 0 % 16 = 13) → ∀ γ : SL(2, ℤ), (Gamma1 16).cuspOrbitOfSL2Z γ ≠ (Gamma1 16).cuspOrbitOfSL2Z γ₀ → 0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ)) f := by
  intro h hd hi hg f hf hb γ₀ hc₀ ha₀ γ hne
  apply AnalyticEquation_CompactOrderNonnegOfBounded16 h hd hi hg hf γ
  apply hb γ
  rintro ⟨hc, ha⟩
  exact hne (AnalyticEquation_AnalyticEquation_PolarCuspOrbitUnique16 γ γ₀ hc hc₀ ha ha₀)

theorem ModularCount20_NonpolarXBound16 : ∀ (γ : SL(2, ℤ)), ¬ (γ 1 0 % 16 = 8 ∧ (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13)) → Asymptotics.IsBigO atImInfty (fun τ : ℍ ↦ x16 (γ • τ)) (fun _ : ℍ ↦ (1 : ℝ)) := by
  intro γ hγ
  simpa only [x16, Asymptotics.isBigO_neg_left] using Genus20_EtaProd16BoundedAtNonpolarCusps γ hγ mx (Or.inl rfl)

theorem AnalyticEquation_ScaleTriangularFactorCorrected16 : ∀ (γ δ : SL(2, ℤ)) (n k c : ℤ), n * k = 16 → γ 1 0 = n * c → δ 0 0 = k * γ 0 0 → δ 1 0 = c → ∃ s : ℤ, 16 * γ 0 1 = δ 0 0 * s + k * δ 0 1 ∧ γ 1 1 = δ 1 0 * s + k * δ 1 1 := by
  intro γ δ n k c hnk hc ha hd
  have hg := Matrix.SpecialLinearGroup.det_coe γ
  have hj := Matrix.SpecialLinearGroup.det_coe δ
  rw [Matrix.det_fin_two] at hg hj
  change γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 at hg
  change δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 at hj
  have hk : δ 0 0 * γ 1 1 - δ 1 0 * (16 * γ 0 1) = k := by
    rw [hc] at hg
    rw [ha, hd]
    linear_combination k * hg + (c * γ 0 1) * hnk
  refine ⟨δ 1 1 * (16 * γ 0 1) - δ 0 1 * γ 1 1, ?_, ?_⟩
  · linear_combination -(16 * γ 0 1) * hj + δ 0 1 * hk
  · linear_combination -(γ 1 1) * hj + δ 1 1 * hk

theorem AnalyticEquation_NonpolarYBound16 : ∀ (γ : SL(2, ℤ)), ¬ (γ 1 0 % 16 = 8 ∧ (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13)) → Asymptotics.IsBigO atImInfty (fun τ : ℍ ↦ y16 (γ • τ)) (fun _ : ℍ ↦ (1 : ℝ)) := by
  intro γ hγ
  rcases (Genus20_EtaProd16BoundedAtNonpolarCusps γ hγ my (Or.inr rfl)).exists_pos with ⟨C, hC, h⟩
  refine Asymptotics.IsBigO.of_bound (‖(2 : ℂ)‖ * C) ?_
  filter_upwards [h] with τ hτ
  change ‖(2 : ℂ) * etaProd 16 Finset.univ idx16 my (γ • τ)‖ ≤ (‖(2 : ℂ)‖ * C) * ‖(1 : ℝ)‖
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hτ (norm_nonneg _)

theorem DegreeTwo_NonconstantOfExtendsAtPole16 : ∀ {f : F16curve} {h : ℍ → ℂ} {Q : X16}, Extends16 f h → f Q = OnePoint.infty → ∃ P R : X16, f P ≠ f R := by
  intro f h Q hf hQ
  refine ⟨Q, ofQuotient (Quotient.mk _ UpperHalfPlane.I), ?_⟩
  rw [hQ, hf UpperHalfPlane.I]
  exact (OnePoint.coe_ne_infty _).symm

theorem Genus16_CompactXNonnegAtNonpolarCusp16 : ∀ {f : F16curve}, Extends16 f x16 → MDiff x16 → (∀ γ ∈ Gamma1 16, ∀ τ : ℍ, x16 (γ • τ) = x16 τ) → ∀ γ : SL(2, ℤ), ¬ (γ 1 0 % 16 = 8 ∧ (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13)) → 0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ) : X16) f := by
  intro f hf hd hi γ hγ
  exact AnalyticEquation_CompactOrderNonnegOfBounded16 x16 hd hi XGrowth hf γ (ModularCount20_NonpolarXBound16 γ hγ)

theorem Genus16_Genus16_CompactYNonnegAtNonpolarCusp16 : ∀ {f : F16curve}, Extends16 f y16 → MDiff y16 → (∀ γ ∈ Gamma1 16, ∀ τ : ℍ, y16 (γ • τ) = y16 τ) → ∀ γ : SL(2, ℤ), ¬ (γ 1 0 % 16 = 8 ∧ (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13)) → 0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ) : X16) f := by
  intro f hf hd hi γ hγ
  exact AnalyticEquation_CompactOrderNonnegOfBounded16 y16 hd hi YGrowth hf γ (AnalyticEquation_NonpolarYBound16 γ hγ)

theorem Genus16_Genus16_PolarXTotalPoleOrder : ∀ {f : F16curve} (γ₀ : SL(2, ℤ)), γ₀ 1 0 % 16 = 8 → (γ₀ 0 0 % 16 = 3 ∨ γ₀ 0 0 % 16 = 5 ∨ γ₀ 0 0 % 16 = 11 ∨ γ₀ 0 0 % 16 = 13) → MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ₀) : X16) f = (-2 : WithTop ℤ) → (∀ P : X16, ¬ 0 ≤ MeromorphicFunction.order P f → ∃ γ : SL(2, ℤ), P = ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ) ∧ γ 1 0 % 16 = 8 ∧ (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13)) → ∑ᶠ P : X16, (-(MeromorphicFunction.order P f).untopD 0).toNat = 2 := by
  intro f γ₀ hc₀ ha₀ ho hp
  apply PoleDivisor_PoleDivisor_SumOfSingleDoublePole16 f _ ho
  intro P hP
  by_contra hn
  obtain ⟨γ, hγ, hc, ha⟩ := hp P hn
  apply hP
  rw [hγ, AnalyticEquation_AnalyticEquation_PolarCuspOrbitUnique16 γ γ₀ hc hc₀ ha ha₀]

theorem Genus16_CompactXOrdersAtRepresentedCusps16 : ∀ {f : F16curve} (γ₀ : SL(2, ℤ)), Extends16 f x16 → MDiff x16 → (∀ γ ∈ Gamma1 16, ∀ τ : ℍ, x16 (γ • τ) = x16 τ) → γ₀ 1 0 % 16 = 8 → (γ₀ 0 0 % 16 = 3 ∨ γ₀ 0 0 % 16 = 5 ∨ γ₀ 0 0 % 16 = 11 ∨ γ₀ 0 0 % 16 = 13) → ∀ γ : SL(2, ℤ), (Gamma1 16).cuspOrbitOfSL2Z γ ≠ (Gamma1 16).cuspOrbitOfSL2Z γ₀ → 0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ) : X16) f := by
  intro f γ₀ hf hd hi hc₀ ha₀ γ hne
  apply Genus16_CompactXNonnegAtNonpolarCusp16 hf hd hi γ
  rintro ⟨hc, ha⟩
  exact hne (AnalyticEquation_AnalyticEquation_PolarCuspOrbitUnique16 γ γ₀ hc hc₀ ha ha₀)

theorem AnalyticEquation_CoordinateInvariance16 : ∀ (γ : SL(2, ℤ)), γ ∈ Gamma1 16 → ∀ τ : ℍ, x16 (γ • τ) = x16 τ ∧ y16 (γ • τ) = y16 τ := by
  intro γ hγ τ
  constructor
  · unfold x16
    rw [etaProd_smul_of_mem_Gamma1 16 Finset.univ idx16 mx (by decide) (by decide) hγ τ]
  · unfold y16
    rw [etaProd_smul_of_mem_Gamma1 16 Finset.univ idx16 my (by decide) (by decide) hγ τ]

theorem PoleDivisor_PoleDivisor_XOfPolarRepresentativeOrder16 : ∀ {f : F16curve}, Extends16 f x16 → MDiff x16 → (∀ γ ∈ Gamma1 16, ∀ τ : ℍ, x16 (γ • τ) = x16 τ) → ∀ γ₀ : SL(2, ℤ), γ₀ 1 0 % 16 = 8 → (γ₀ 0 0 % 16 = 3 ∨ γ₀ 0 0 % 16 = 5 ∨ γ₀ 0 0 % 16 = 11 ∨ γ₀ 0 0 % 16 = 13) → MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ₀) : X16) f = (-2 : WithTop ℤ) → ∑ᶠ P : X16, (-(MeromorphicFunction.order P f).untopD 0).toNat = 2 := by
  intro f hf hd hi γ₀ hc ha ho
  refine PoleDivisor_PoleDivisor_SumOfSingleDoublePole16 f _ ho ?_
  intro P hP
  cases P with
  | ofQuotient p => exact DegreeTwo_DegreeTwo_CompactXOrderNonnegOnOpen16 hf p
  | ofCusp C =>
    obtain ⟨γ, rfl⟩ := (Gamma1 16).cuspOrbitOfSL2Z_surjective C
    apply Genus16_CompactXOrdersAtRepresentedCusps16 γ₀ hf hd hi hc ha γ
    intro he
    exact hP (congrArg ofCusp he)

theorem AnalyticEquation_AnalyticEquation_CoordinateEtaHolomorphic16 : ∀ e : Fin 8 → ℤ, MDiff (etaProd 16 Finset.univ idx16 e) := by
  open TauCeti.ModularForm in
    intro e
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hm : Set.MapsTo (fun z : ℂ ↦ 16 * z) {z : ℂ | 0 < z.im} {z | 0 < z.im} := by
      intro z hz
      simpa using mul_pos (by norm_num : (0 : ℝ) < 16) hz
    have hn (i : Fin 8) (s : Fin 2 → ℤ) : (fun j : Fin 2 ↦ ((row idx16 i j : ℤ) : ℝ) / 16) ≠ fun j ↦ (s j : ℝ) := by
      intro h
      have h0 := congrFun h 0
      have hi := i.isLt
      have hcast : ((i.val : ℝ) + 1) / 16 = (s 0 : ℝ) := by simpa [row, idx16] using h0
      have he : (i.val : ℤ) + 1 = 16 * s 0 := by
        exact_mod_cast (show (i.val : ℝ) + 1 = 16 * (s 0 : ℝ) by linarith)
      omega
    have hp : DifferentiableOn ℂ (fun z : ℂ ↦ ∏ i : Fin 8, siegelFunction (fun j ↦ ((row idx16 i j : ℤ) : ℝ) / 16) (16 * z) ^ e i) {z | 0 < z.im} := by
      apply DifferentiableOn.fun_finsetProd
      intro i _
      exact ((differentiableOn_siegelFunction _).zpow (.inl fun z hz ↦ siegelFunction_ne_zero (hn i) hz)).comp ((differentiable_id.const_mul (16 : ℂ)).differentiableOn) hm
    refine hp.congr fun z hz ↦ ?_
    simp [Function.comp_apply, etaProd, siegelProd, coe_scale, ofComplex_apply_of_im_pos hz]

theorem AnalyticEquation_CoordinateMDiff16 : MDiff x16 ∧ MDiff y16 := by
  constructor
  · have h := AnalyticEquation_AnalyticEquation_CoordinateEtaHolomorphic16 mx
    rw [UpperHalfPlane.mdifferentiable_iff] at h ⊢
    exact h.neg.congr (fun z _ ↦ rfl)
  · have h := AnalyticEquation_AnalyticEquation_CoordinateEtaHolomorphic16 my
    rw [UpperHalfPlane.mdifferentiable_iff] at h ⊢
    exact (h.const_mul 2).congr (fun z _ ↦ rfl)

theorem DegreeTwo_LocalMultiplicityOfDoublePole16 : ∀ {f : F16curve} {Q : X16}, Extends16 f x16 → f Q = OnePoint.infty → MeromorphicFunction.order Q f = ((-2 : ℤ) : WithTop ℤ) → localMultiplicity (⇑f) Q = 2 := by
  intro f Q hf hQ ho
  have h := MeromorphicFunction.order_eq_neg_localMultiplicity (DegreeTwo_NonconstantOfExtendsAtPole16 hf hQ) hQ
  rw [ho] at h
  have hz : (-2 : ℤ) = -(localMultiplicity (⇑f) Q : ℤ) := by exact_mod_cast h
  omega

theorem Genus16_CompactCoordinatesExist16 : ∃ f g : F16curve, Extends16 f x16 ∧ Extends16 g y16 := by
  have hx : ∀ γ ∈ Gamma1 16, ∀ τ : ℍ, x16 (γ • τ) = x16 τ := fun γ hγ τ ↦ (AnalyticEquation_CoordinateInvariance16 γ hγ τ).1
  have hy : ∀ γ ∈ Gamma1 16, ∀ τ : ℍ, y16 (γ • τ) = y16 τ := fun γ hγ τ ↦ (AnalyticEquation_CoordinateInvariance16 γ hγ τ).2
  obtain ⟨hdx, hdy⟩ := AnalyticEquation_CoordinateMDiff16
  refine ⟨meromorphicOfInvariant (Gamma1 16) x16 hdx hx XGrowth, meromorphicOfInvariant (Gamma1 16) y16 hdy hy YGrowth, ?_, ?_⟩
  · exact meromorphicOfInvariant_ofQuotient_mk (Gamma1 16) hdx hx XGrowth
  · exact meromorphicOfInvariant_ofQuotient_mk (Gamma1 16) hdy hy YGrowth

theorem Genus16_CompactCoordinatesOrdersAwayFromPolarCusp16 : ∀ {f g : F16curve}, Extends16 f x16 → Extends16 g y16 → ∀ (γ₀ : SL(2, ℤ)), γ₀ 1 0 % 16 = 8 → (γ₀ 0 0 % 16 = 3 ∨ γ₀ 0 0 % 16 = 5 ∨ γ₀ 0 0 % 16 = 11 ∨ γ₀ 0 0 % 16 = 13) → ∀ (γ : SL(2, ℤ)), (Gamma1 16).cuspOrbitOfSL2Z γ ≠ (Gamma1 16).cuspOrbitOfSL2Z γ₀ → 0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ) : X16) f ∧ 0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ) : X16) g := by
  intro f g hf hg γ₀ hc₀ ha₀ γ hne
  have hnp : ¬ (γ 1 0 % 16 = 8 ∧ (γ 0 0 % 16 = 3 ∨ γ 0 0 % 16 = 5 ∨ γ 0 0 % 16 = 11 ∨ γ 0 0 % 16 = 13)) := by
    rintro ⟨hc, ha⟩
    exact hne (AnalyticEquation_AnalyticEquation_PolarCuspOrbitUnique16 γ γ₀ hc hc₀ ha ha₀)
  exact ⟨Genus16_CompactXNonnegAtNonpolarCusp16 hf AnalyticEquation_CoordinateMDiff16.1 (fun δ hδ τ => (AnalyticEquation_CoordinateInvariance16 δ hδ τ).1) γ hnp, Genus16_Genus16_CompactYNonnegAtNonpolarCusp16 hg AnalyticEquation_CoordinateMDiff16.2 (fun δ hδ τ => (AnalyticEquation_CoordinateInvariance16 δ hδ τ).2) γ hnp⟩

theorem DegreeTwo_DegreeTwo_MapDegreeOfSingleDoublePole16 : ∀ [CompactSpace X16], ∀ {f : F16curve} {Q : X16} (hf : Extends16 f x16) (hQ : f Q = OnePoint.infty), MeromorphicFunction.order Q f = ((-2 : ℤ) : WithTop ℤ) → (∀ P : X16, P ≠ Q → f P ≠ OnePoint.infty) → degree (FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable (DegreeTwo_NonconstantOfExtendsAtPole16 hf hQ)) = 2 := by
  intro inst f Q hf hQ ho haway
  classical
  let m : FiniteHolomorphicMap X16 (OnePoint ℂ) := FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable (DegreeTwo_NonconstantOfExtendsAtPole16 hf hQ)
  change degree m = 2
  rw [degree_eq_fiber_sum m OnePoint.infty]
  have hs : (m.finite_fiber OnePoint.infty).toFinset = {Q} := by
    ext P
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_singleton]
    change f P = OnePoint.infty ↔ P = Q
    constructor
    · intro hp
      by_contra hn
      exact haway P hn hp
    · rintro rfl
      exact hQ
  rw [hs, Finset.sum_singleton]
  exact DegreeTwo_LocalMultiplicityOfDoublePole16 hf hQ ho

theorem AnalyticEquation_AnalyticEquation_CompositePolarNumerators16 : ∀ a : ℤ, (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13) → (∑ i : Fin 8, mx i * (6 * (idx16 i * (a * 2) % 16)^2 - 96 * (idx16 i * (a * 2) % 16) + 256)) = -768 ∧ (∑ i : Fin 8, my i * (6 * (idx16 i * (a * 2) % 16)^2 - 96 * (idx16 i * (a * 2) % 16) + 256)) = -1920 := by
  intro a ha
  have hr : (a * 2) % 16 = 6 ∨ (a * 2) % 16 = 10 := by
    rcases ha with h | h | h | h
    · left; omega
    · right; omega
    · left; omega
    · right; omega
  have hm (i : Fin 8) : idx16 i * (a * 2) % 16 = idx16 i * ((a * 2) % 16) % 16 := by
    rw [Int.mul_emod (idx16 i) (a * 2), Int.mul_emod (idx16 i) ((a * 2) % 16), Int.emod_emod]
  simp only [hm]
  rcases hr with h | h <;> rw [h] <;> decide

theorem PoleDivisor_PolarXTotalOfRepresentativeOrder16 : ∀ {f : F16curve}, Extends16 f x16 → (∀ γ : SL(2, ℤ), γ 1 0 % 16 = 8 → γ 0 0 % 16 = 3 → MeromorphicFunction.order (ofCusp ((Gamma1 16).cuspOrbitOfSL2Z γ) : X16) f = (-2 : WithTop ℤ)) → ∑ᶠ P : X16, (-(MeromorphicFunction.order P f).untopD 0).toNat = 2 := by
  intro f hf horder
  obtain ⟨γ, ha, hc⟩ := ModularCount20_PolarRepresentative16
  exact PoleDivisor_PoleDivisor_XOfPolarRepresentativeOrder16 hf AnalyticEquation_CoordinateMDiff16.1 (fun δ hδ τ => (AnalyticEquation_CoordinateInvariance16 δ hδ τ).1) γ hc (Or.inl ha) (horder γ hc ha)

theorem AnalyticEquation_PolarBernoulliSums16 : ∀ a : ℤ, (a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13) → (∑ i : Fin 8, (mx i : ℝ) * bernoulliFun 2 (((idx16 i * (a * 2) % 16 : ℤ) : ℝ) / 16)) = -1 / 2 ∧ (∑ i : Fin 8, (my i : ℝ) * bernoulliFun 2 (((idx16 i * (a * 2) % 16 : ℤ) : ℝ) / 16)) = -5 / 4 := by
  intro a ha
  obtain ⟨hx, hy⟩ := AnalyticEquation_AnalyticEquation_CompositePolarNumerators16 a ha
  have H (e : Fin 8 → ℤ) : (∑ i : Fin 8, (e i : ℝ) * bernoulliFun 2 (((idx16 i * (a * 2) % 16 : ℤ) : ℝ) / 16)) = ((∑ i : Fin 8, e i * (6 * (idx16 i * (a * 2) % 16)^2 - 96 * (idx16 i * (a * 2) % 16) + 256) : ℤ) : ℝ) / 1536 := by
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [bernoulliFun_two]
    ring
  constructor
  · rw [H, hx]
    norm_num
  · rw [H, hy]
    norm_num

theorem Genus16_CompactCoordinatesUnique16 : ∀ {f g : F16curve} {h : ℍ → ℂ}, Extends16 f h → Extends16 g h → ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = g (ofQuotient (Quotient.mk _ τ)) := by
  intro f g h hf hg τ
  exact (hf τ).trans (hg τ).symm

theorem AnalyticEquation_AnalyticEquation_SiegelRowNonintegral16 : ∀ (i : Fin 8) (γ : SL(2, ℤ)) (s : Fin 2 → ℤ), Matrix.vecMul (![ ((idx16 i : ℤ) : ℝ) / 16, 0 ] : Fin 2 → ℝ) ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) ≠ fun j ↦ (s j : ℝ) := by
  intro i γ s h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
  have e0 : idx16 i * γ 0 0 = 16 * s 0 := by
    have H : (idx16 i : ℝ) * (γ 0 0 : ℝ) = 16 * (s 0 : ℝ) := by
      rw [← h0]
      ring
    exact_mod_cast H
  have e1 : idx16 i * γ 0 1 = 16 * s 1 := by
    have H : (idx16 i : ℝ) * (γ 0 1 : ℝ) = 16 * (s 1 : ℝ) := by
      rw [← h1]
      ring
    exact_mod_cast H
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have H := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at H
  have he : idx16 i = 16 * (s 0 * γ 1 1 - s 1 * γ 1 0) := by
    linear_combination γ 1 1 * e0 - γ 1 0 * e1 - idx16 i * hd
  have hi := i.isLt
  unfold idx16 at he
  omega

theorem Genus16_CompactCoordinateInteriorOrders16 : ∀ {f : F16curve} {h : ℍ → ℂ}, Extends16 f h → ∀ τ : ℍ, 0 ≤ MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ) : X16) f := by
  intro f h hf τ
  apply le_of_not_gt
  intro hp
  have he := MeromorphicFunction.order_neg_iff.mp hp
  rw [hf τ] at he
  simp at he

theorem PoleDivisor_OrderFromAdjacentGrowthBounds16 : ∀ (o : WithTop ℤ), ((-2 : ℤ) : WithTop ℤ) ≤ o → ¬ (((-1 : ℤ) : WithTop ℤ) ≤ o) → o = ((-2 : ℤ) : WithTop ℤ) := by
  intro o h₂ h₁
  induction o using WithTop.recTopCoe with
  | top => exact (h₁ le_top).elim
  | coe m =>
    have hm₂ : (-2 : ℤ) ≤ m := WithTop.coe_le_coe.mp h₂
    have hm₁ : ¬ (-1 : ℤ) ≤ m := fun h => h₁ (WithTop.coe_le_coe.mpr h)
    have hm : m = -2 := by omega
    exact congrArg (fun z : ℤ => (z : WithTop ℤ)) hm

theorem AnalyticEquation_PoleDivisor_OrderFromAdjacentGrowthBoundsY16 : ∀ (o : WithTop ℤ), ((-5 : ℤ) : WithTop ℤ) ≤ o → ¬ (((-4 : ℤ) : WithTop ℤ) ≤ o) → o = ((-5 : ℤ) : WithTop ℤ) := by
  intro o hlo hhi
  cases o with
  | top => exact False.elim (hhi le_top)
  | coe z =>
    have hzlo : (-5 : ℤ) ≤ z := WithTop.coe_le_coe.mp hlo
    have hzhi : ¬ (-4 : ℤ) ≤ z := fun h => hhi (WithTop.coe_le_coe.mpr h)
    have hz : z = -5 := by omega
    rw [hz]

theorem AnalyticEquation_AnalyticEquation_FractIntCastDivSixteen : ∀ n : ℤ, Int.fract ((n : ℝ) / 16) = ((n % 16 : ℤ) : ℝ) / 16 := by
  intro n
  rw [Int.fract_eq_iff]
  have h0 : (0 : ℤ) ≤ n % 16 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 16 < 16 := Int.emod_lt_of_pos n (by norm_num)
  refine ⟨by positivity, ?_, n / 16, ?_⟩
  · rw [div_lt_one (by norm_num)]
    exact_mod_cast h1
  · have h' : (n : ℝ) = ((n % 16 : ℤ) : ℝ) + 16 * ((n / 16 : ℤ) : ℝ) := by
      rw [Int.emod_def]
      push_cast
      ring
    rw [h']
    ring

theorem PoleDivisor_PoleDivisor_FractIntCastDiv16 : ∀ a : ℤ, Int.fract ((a : ℝ) / 16) = ((a % 16 : ℤ) : ℝ) / 16 := by
  intro a
  have h : a = a % 16 + 16 * (a / 16) := by omega
  have hr : (a : ℝ) = ((a % 16 : ℤ) : ℝ) + 16 * ((a / 16 : ℤ) : ℝ) := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((a % 16 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ a % 16 by omega)
  have h1 : (((a % 16 : ℤ) : ℝ)) < 16 := by exact_mod_cast (show a % 16 < 16 by omega)
  have hf : ⌊(a : ℝ) / 16⌋ = a / 16 := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  rw [Int.fract, hf, hr]
  ring

theorem PoleDivisor_PolarCuspThreeWidthTwoTranslation16 : ∃ γ : SL(2, ℤ), γ 0 0 = 3 ∧ γ 1 0 = 8 ∧ γ * ModularGroup.T ^ (2 : ℕ) * γ⁻¹ ∈ Gamma1 16 := by
  let γ : SL(2, ℤ) := ⟨!![3, 1; 8, 3], by norm_num [Matrix.det_fin_two_of]⟩
  refine ⟨γ, rfl, rfl, ?_⟩
  have h00 : (γ * ModularGroup.T ^ (2 : ℕ) * γ⁻¹) 0 0 = (-47 : ℤ) := by decide
  have h11 : (γ * ModularGroup.T ^ (2 : ℕ) * γ⁻¹) 1 1 = (49 : ℤ) := by decide
  have h10 : (γ * ModularGroup.T ^ (2 : ℕ) * γ⁻¹) 1 0 = (-128 : ℤ) := by decide
  rw [Gamma1_mem, h00, h11, h10]
  decide

theorem DegreeTwo_DegreeTwo_CompactSpace16 : CompactSpace X16 := by
  exact (Gamma1 16).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

theorem PoleDivisor_PoleDivisor_PolarDiagonalResidueEven16 : ∀ (γ : SL(2, ℤ)) (j : ℤ), γ 0 0 = 3 → γ 1 0 = 8 → ((γ * ModularGroup.T ^ j * γ⁻¹) 0 0 % 16 = 1 ↔ 2 ∣ j) := by
  intro γ j ha hc
  have h : (γ * ModularGroup.T ^ j * γ⁻¹) 0 0 = 1 - 24 * j := by
    rw [γ.coe_conj_T_zpow]
    simp [ha, hc] <;> ring
  rw [h]
  omega

end Paper60.OpenAILevel16Work.Model
