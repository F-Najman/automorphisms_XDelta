import Paper60.X13ModelWork.CuspDivisor.Result

/-! Holomorphy and cusp growth bounds for generalized eta quotients. -/

namespace Paper60.IndependentWork.GeneralizedEta

open Asymptotics Matrix UpperHalfPlane
open TauCeti TauCeti.ModularForm
open X13Hyperelliptic
open X13ModelWork.CompactDescent
open scoped Manifold MatrixGroups Real

noncomputable section

/-- The nonzero Siegel indices `1, …, ⌊N/2⌋`. -/
def etaIndex {M : ℕ} (i : Fin M) : ℤ := i.val + 1

private def parameter {N : ℕ} (i : Fin (N / 2)) (j : Fin 2) : ℝ := (row etaIndex i j : ℝ) / N

private theorem parameter_smul_not_integral (N : ℕ) [NeZero N] (i : Fin (N / 2)) (γ : SL(2, ℤ)) (s : Fin 2 → ℤ) :
    parameter i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) ≠
      fun j ↦ (s j : ℝ) := by
  intro h
  have he (j : Fin 2) : etaIndex i * γ 0 j = N * s j := by
    have hj := congrFun h j
    simp only [parameter, IndependentWork.X13Hyperelliptic.row, vecMul, dotProduct,
      Fin.sum_univ_two, cons_val_zero, cons_val_one,
      map_apply, eq_intCast, Int.cast_zero, zero_div, zero_mul, add_zero] at hj
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    rw [div_mul_eq_mul_div] at hj
    exact_mod_cast (show (etaIndex i : ℝ) * (γ 0 j : ℝ) = N * (s j : ℝ) by
      linear_combination (div_eq_iff hN).mp hj)
  have hdet := Paper60.X13ModelWork.CuspDivisor.det_eq_one γ
  have hi : etaIndex i = N * (s 0 * γ 1 1 - s 1 * γ 1 0) := by
    linear_combination γ 1 1 * he 0 - γ 1 0 * he 1 - etaIndex i * hdet
  have hN := NeZero.pos N
  have hb := i.isLt
  have hi₀ : (0 : ℤ) ≤ etaIndex i := by unfold etaIndex; omega
  have hi₁ : etaIndex i < N := by unfold etaIndex; omega
  have hz : (N : ℤ) ∣ etaIndex i := ⟨_, hi⟩
  have hm := Int.dvd_iff_emod_eq_zero.mp hz
  rw [Int.emod_eq_of_lt hi₀ hi₁] at hm
  unfold etaIndex at hm
  omega

private theorem parameter_not_integral (N : ℕ) [NeZero N] (i : Fin (N / 2)) (s : Fin 2 → ℤ) :
    parameter i ≠ fun j ↦ (s j : ℝ) := by
  simpa using parameter_smul_not_integral N i (1 : SL(2, ℤ)) s

theorem mdiff_etaProd (N : ℕ) [NeZero N] (m : Fin (N / 2) → ℤ) : MDiff (etaProd N Finset.univ etaIndex m) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hm : Set.MapsTo (fun z : ℂ ↦ N * z) {z : ℂ | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    simpa using mul_pos hN hz
  have hp : DifferentiableOn ℂ (fun z : ℂ ↦
      ∏ i : Fin (N / 2), siegelFunction (parameter i) (N * z) ^ m i) {z | 0 < z.im} := by
    apply DifferentiableOn.fun_finsetProd
    intro i _
    exact ((differentiableOn_siegelFunction _).zpow
      (.inl fun z hz ↦ siegelFunction_ne_zero (parameter_not_integral N i) hz)).comp
      ((differentiable_id.const_mul (N : ℂ)).differentiableOn) hm
  refine hp.congr fun z hz ↦ ?_
  simp only [Function.comp_apply, etaProd, siegelProd, coe_scale,
    ofComplex_apply_of_im_pos hz]
  rfl

/-- The scale by N at a cusp is an integral modular transformation followed by an affine map. -/
private theorem scale_cusp (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    ∃ (n k : ℤ) (δ : SL(2, ℤ)) (b : ℝ) (ha : 0 < (k : ℝ) / n),
      0 < n ∧ 0 < k ∧ n * k = N ∧ k ∣ γ 1 0 ∧ IsCoprime (γ 0 0) k ∧
      k = Int.gcd (N : ℤ) (γ 1 0) ∧ δ 0 0 = n * γ 0 0 ∧ ∀ τ : ℍ,
        scale N (γ • τ) = δ • aff ((k : ℝ) / n) b ha τ := by
  have hN₀ : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hk := Int.gcd_pos_of_ne_zero_left (γ 1 0) hN₀
  obtain ⟨n, r, hnr, hN, hc⟩ := Int.exists_gcd_one hk
  generalize he : Int.gcd (N : ℤ) (γ 1 0) = k at hk hN hc
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have hnz : 0 < n := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hkz.le
    have hpos : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
    omega
  have ha : 0 < (k : ℝ) / n := div_pos (by exact_mod_cast hk) (by exact_mod_cast hnz)
  have hdet := Paper60.X13ModelWork.CuspDivisor.det_eq_one γ
  have hc' : IsCoprime (γ 0 0) r := by
    refine ⟨γ 1 1, -γ 0 1 * k, ?_⟩
    rw [hc] at hdet
    linear_combination hdet
  obtain ⟨u, v, huv⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hnr).mul_left hc'
  let δ : SL(2, ℤ) := ⟨!![n * γ 0 0, -v; r, u], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  let t : ℤ := N * γ 0 1 * u + γ 1 1 * v
  have hb : δ 0 0 * t + δ 0 1 * n = N * γ 0 1 := by
    have h1 : u * (n * γ 0 0) = 1 - v * r := by linear_combination huv
    have h2 : γ 0 0 * γ 1 1 - 1 = γ 0 1 * (r * k) := by rw [hc] at hdet; linear_combination hdet
    change (n * γ 0 0) * t + (-v) * n = _
    calc
      _ = N * γ 0 1 * (u * (n * γ 0 0)) + v * n * (γ 0 0 * γ 1 1 - 1) := by
        unfold t
        ring
      _ = _ := by rw [h1, h2, hN]; ring
  have hd : δ 1 0 * t + δ 1 1 * n = γ 1 1 := by
    have h2 : γ 0 0 * γ 1 1 = γ 0 1 * (r * k) + 1 := by rw [hc] at hdet; linear_combination hdet
    change r * t + u * n = _
    calc
      _ = γ 1 1 * (v * r) + u * (n * (γ 0 1 * (r * k) + 1)) := by unfold t; rw [hN]; ring
      _ = _ := by rw [← h2]; linear_combination γ 1 1 * huv
  have hdiv : (k : ℤ) ∣ γ 1 0 := ⟨r, by simpa only [mul_comm] using hc⟩
  have hcop : IsCoprime (γ 0 0) (k : ℤ) := by
    refine ⟨γ 1 1, -γ 0 1 * r, ?_⟩
    rw [hc] at hdet
    linear_combination hdet
  refine ⟨n, k, δ, (t : ℝ) / n, ha, hnz, hkz, hN.symm, hdiv, hcop, rfl, rfl, fun τ ↦ ?_⟩
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnz.ne'
  have hnC : (N : ℂ) = (n : ℂ) * (k : ℂ) := by exact_mod_cast hN
  have hcC : (γ 1 0 : ℂ) = (r : ℂ) * (k : ℂ) := by exact_mod_cast hc
  have hbC : (δ 0 0 : ℂ) * (t : ℂ) + (δ 0 1 : ℂ) * (n : ℂ) = N * (γ 0 1 : ℂ) := by
    exact_mod_cast hb
  have hdC : (δ 1 0 : ℂ) * (t : ℂ) + (δ 1 1 : ℂ) * (n : ℂ) = (γ 1 1 : ℂ) := by
    exact_mod_cast hd
  have haC : (δ 0 0 : ℂ) = (n : ℂ) * (γ 0 0 : ℂ) := by exact_mod_cast (rfl : δ 0 0 = n * γ 0 0)
  have hrC : (δ 1 0 : ℂ) = (r : ℂ) := rfl
  apply UpperHalfPlane.ext
  rw [coe_scale, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_aff]
  simp only [algebraMap_int_eq, eq_intCast]
  push_cast
  have hnum : (δ 0 0 : ℂ) * ((k : ℂ) / n * (τ : ℂ) + (t : ℂ) / n) + (δ 0 1 : ℂ) =
      N * ((γ 0 0 : ℂ) * τ + γ 0 1) / n := by
    field_simp [hn0]
    linear_combination ((k : ℂ) * (τ : ℂ)) * haC + hbC - ((γ 0 0 : ℂ) * (τ : ℂ)) * hnC
  have hden : (δ 1 0 : ℂ) * ((k : ℂ) / n * (τ : ℂ) + (t : ℂ) / n) + (δ 1 1 : ℂ) =
      ((γ 1 0 : ℂ) * τ + γ 1 1) / n := by
    field_simp [hn0]
    linear_combination ((k : ℂ) * (τ : ℂ)) * hrC + hdC - (τ : ℂ) * hcC
  rw [hnum, hden, div_div_div_cancel_right₀ hn0, mul_div_assoc]

/-- The sum determining the exponential rate of the Siegel product after a cusp scaling. -/
def cuspBernoulliSum (N : ℕ) (m : Fin (N / 2) → ℤ) (a : ℤ) : ℝ :=
  ∑ i : Fin (N / 2), (m i : ℝ) * bernoulliFun 2 (Int.fract ((etaIndex i * a : ℤ) / (N : ℝ)))

private theorem siegelProd_growth (N : ℕ) [NeZero N] (m : Fin (N / 2) → ℤ) (γ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ siegelProd N Finset.univ etaIndex m (γ • τ)) =O[atImInfty]
      fun τ ↦ Real.exp (-(π * cuspBernoulliSum N m (γ 0 0)) * τ.im) := by
  obtain ⟨ε, hε12, hε⟩ := exists_siegelFunction_smul_eq_mul γ
  have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε12
  let r (i : Fin (N / 2)) := parameter i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let e (i : Fin (N / 2)) := -(π * m i * bernoulliFun 2 (Int.fract (r i 0)))
  have hi (i : Fin (N / 2)) : (fun τ : ℍ ↦ siegelFunction (r i) τ ^ m i) =O[atImInfty]
      fun τ ↦ Real.exp (e i * τ.im) :=
    isBigO_siegelFunction_zpow (parameter_smul_not_integral N i γ) (m i)
  refine ((IsBigO.finsetProd (s := Finset.univ) fun i _ ↦ hi i).const_mul_left
    (ε ^ (∑ i, m i))).congr ?_ ?_
  · intro τ
    change (ε ^ ∑ i, m i) * (∏ i, siegelFunction (r i) (τ : ℂ) ^ m i) =
      ∏ i, siegelFunction (parameter i) (γ • τ : ℍ) ^ m i
    simp_rw [hε, mul_zpow, Finset.prod_mul_distrib]
    rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (IsUnit.mk0 ε hε0)]
  · intro τ
    rw [← Real.exp_sum, ← Finset.sum_mul]
    congr 2
    unfold cuspBernoulliSum
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr : r i 0 = (etaIndex i * γ 0 0 : ℤ) / (N : ℝ) := by
      simp only [r, parameter, vecMul, dotProduct, Fin.sum_univ_two,
        IndependentWork.X13Hyperelliptic.row, cons_val_zero, cons_val_one, map_apply, eq_intCast,
        Int.cast_zero, Int.cast_mul, zero_div, zero_mul, add_zero]
      ring
    rw [show e i = -(π * m i * bernoulliFun 2 (Int.fract (r i 0))) from rfl, hr]
    ring

/-- The scaling factor at a cusp keeps track of the exact common divisor of the level
and the lower-left entry. -/
theorem etaProd_growth_at_cusp_gcd (N : ℕ) [NeZero N] (m : Fin (N / 2) → ℤ) (γ : SL(2, ℤ)) :
    ∃ (n k : ℤ), 0 < n ∧ 0 < k ∧ n * k = N ∧ k ∣ γ 1 0 ∧ IsCoprime (γ 0 0) k ∧
      k = Int.gcd (N : ℤ) (γ 1 0) ∧
      (fun τ : ℍ ↦ etaProd N Finset.univ etaIndex m (γ • τ)) =O[atImInfty]
        fun τ ↦ Real.exp (-(π * cuspBernoulliSum N m (n * γ 0 0)) * ((k : ℝ) / n) * τ.im) := by
  obtain ⟨n, k, δ, b, ha, hn, hk, hnk, hdiv, hcop, he, hδ, h⟩ := scale_cusp N γ
  refine ⟨n, k, hn, hk, hnk, hdiv, hcop, he, ?_⟩
  have hh := (siegelProd_growth N m δ).comp_tendsto (tendsto_aff _ b ha)
  simp only [Function.comp_def, aff_im, hδ] at hh
  exact hh.congr (fun τ ↦ (congrArg (siegelProd N Finset.univ etaIndex m) (h τ)).symm)
    (fun τ ↦ by ring_nf)

/-- The exponential rate bound in the original coordinates at an arbitrary cusp. -/
theorem etaProd_growth_at_cusp (N : ℕ) [NeZero N] (m : Fin (N / 2) → ℤ) (γ : SL(2, ℤ)) :
    ∃ (n k : ℤ), 0 < n ∧ 0 < k ∧ n * k = N ∧ k ∣ γ 1 0 ∧ IsCoprime (γ 0 0) k ∧
      (fun τ : ℍ ↦ etaProd N Finset.univ etaIndex m (γ • τ)) =O[atImInfty]
        fun τ ↦ Real.exp (-(π * cuspBernoulliSum N m (n * γ 0 0)) * ((k : ℝ) / n) * τ.im) := by
  obtain ⟨n, k, hn, hk, hnk, hdiv, hcop, _, h⟩ := etaProd_growth_at_cusp_gcd N m γ
  exact ⟨n, k, hn, hk, hnk, hdiv, hcop, h⟩

theorem cuspGrowth_etaProd (N : ℕ) [NeZero N] (m : Fin (N / 2) → ℤ) : CuspGrowth (etaProd N Finset.univ etaIndex m) := by
  intro γ
  obtain ⟨_, _, _, _, _, _, _, h⟩ := etaProd_growth_at_cusp N m γ
  exact ⟨_, h⟩

/-- Bernoulli sums at the cusp are integral after multiplying by `6N²`. -/
def bernoulliNumerator (N : ℕ) (e : Fin (N / 2) → ℤ) (a : ℤ) : ℤ :=
  ∑ i : Fin (N / 2), e i *
    (6 * (etaIndex i * a % N) ^ 2 - 6 * (N : ℤ) * (etaIndex i * a % N) + (N : ℤ) ^ 2)

theorem bernoulliNumerator_mul_mod (N : ℕ) (e : Fin (N / 2) → ℤ) (n a : ℤ) :
    bernoulliNumerator N e (n * (a % N)) = bernoulliNumerator N e (n * a) := by
  unfold bernoulliNumerator
  apply Finset.sum_congr rfl
  intro i _
  have h : etaIndex i * (n * (a % N)) % N = etaIndex i * (n * a) % N := by
    simp only [← mul_assoc]
    exact (Int.ModEq.refl (etaIndex i * n)).mul (Int.mod_modEq a N)
  rw [h]

theorem bernoulli_sum (N : ℕ) [NeZero N] (e : Fin (N / 2) → ℤ) (a : ℤ) :
    cuspBernoulliSum N e a = (bernoulliNumerator N e a : ℝ) / (6 * (N : ℝ) ^ 2) := by
  have hn : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hn' : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hf (z : ℤ) : Int.fract ((z : ℝ) / N) = ((z % (N : ℤ) : ℤ) : ℝ) / N := by
    rw [Int.fract_eq_iff]
    have h₀ : 0 ≤ z % (N : ℤ) := Int.emod_nonneg _ (by omega)
    have h₁ : z % (N : ℤ) < N := Int.emod_lt_of_pos _ hn
    refine ⟨by positivity, ?_, z / N, ?_⟩
    · rw [div_lt_one hn']
      exact_mod_cast h₁
    · have h' : (z : ℝ) = ((z % (N : ℤ) : ℤ) : ℝ) + N * ((z / (N : ℤ) : ℤ) : ℝ) := by
        rw [Int.emod_def]
        push_cast
        ring
      rw [h']
      field_simp
      ring
  unfold bernoulliNumerator cuspBernoulliSum
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_mul, hf, bernoulliFun_two]
  field_simp

open CongruenceSubgroup Subgroup.CompactifiedQuotient TauCeti.RiemannSurface in
/-- A bounded invariant coordinate has nonnegative order on the compact curve at that cusp. -/
theorem order_nonnegative_at_bounded_cusp (N : ℕ) [NeZero N]
    {f : MeromorphicFunction (Paper60.Analytic.Curve (Gamma1 N))} {u : ℍ → ℂ}
    (hf : ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) = (u τ : OnePoint ℂ))
    (hi : ∀ γ ∈ Gamma1 N, ∀ τ : ℍ, u (γ • τ) = u τ)
    (γ : SL(2, ℤ)) (hb : (fun τ : ℍ ↦ u (γ • τ)) =O[atImInfty] fun _ ↦ (1 : ℝ)) :
    0 ≤ MeromorphicFunction.order (ofCusp ((Gamma1 N).cuspOrbitOfSL2Z γ)) f := by
  obtain ⟨D, hDc, hDs⟩ := ((Gamma1 N).isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
    (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul _ _)
  have he : D.cuspOrbit = (Gamma1 N).cuspOrbitOfSL2Z γ := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hDc]
  have hF (τ : ℍ) : f.finitePart (ofQuotient (Quotient.mk _ τ)) = u τ :=
    MeromorphicFunction.finitePart_of_eq_coe (hf τ)
  have hm := (meromorphicAt_ofCusp_iff D hF).mp (f.meromorphicAt_finitePart (ofCusp D.cuspOrbit))
  have hs (g : MulAction.stabilizer ((Gamma1 N).map sl2zToPSL2R) D.cusp) (τ : ℍ) :
      u (g • τ) = u τ := apply_smul_of_mem_map _ hi (g : (Gamma1 N).map sl2zToPSL2R).2 τ
  rw [← he, MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D hF]
  have h := (TauCeti.Subgroup.CuspDatum.isBigO_exp_iff_neg_le_meromorphicOrderAt_cuspExtension
    D 0 u hs hm).mp (by
      rw [hDs, inv_inv]
      simpa [UpperHalfPlane.sl2zToPSL2R_smul] using hb)
  simpa using h

end

end Paper60.IndependentWork.GeneralizedEta
