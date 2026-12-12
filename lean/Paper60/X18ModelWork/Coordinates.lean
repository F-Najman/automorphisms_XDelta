import Paper60.X13ModelWork.CuspDivisor.Result

/-! Yang's two level-18 eta coordinates descend to the actual compact analytic modular curve. -/

namespace Paper60.X18ModelWork.Coordinates

open Asymptotics CongruenceSubgroup Matrix UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti TauCeti.ModularForm TauCeti.RiemannSurface
open Paper60.IndependentWork.X13Hyperelliptic
open Paper60.X13ModelWork.CompactDescent
open scoped Manifold MatrixGroups Real

noncomputable section

def etaIndex (i : Fin 9) : ℤ := i.val + 1
def xExponents : Fin 9 → ℤ := ![-1, -1, -1, 1, 1, 0, 0, 0, 1]
def wExponents : Fin 9 → ℤ := ![-1, -1, -1, -1, 1, 1, 1, 1, 0]

/-- Yang's (X) in the level-18 row of §4.2 (doi:10.1016/j.aim.2005.05.019). -/
def xCoord : ℍ → ℂ := etaProd 18 Finset.univ etaIndex xExponents

/-- Yang's (Y) in the same normalization. -/
def yCoord (τ : ℍ) : ℂ := etaProd 18 Finset.univ etaIndex wExponents τ - 1

theorem x_invariant (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 18) (τ : ℍ) :
    xCoord (γ • τ) = xCoord τ :=
  etaProd_smul_of_mem_Gamma1 18 Finset.univ etaIndex xExponents (by decide) (by decide) hγ τ

theorem y_invariant (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 18) (τ : ℍ) :
    yCoord (γ • τ) = yCoord τ := by
  unfold yCoord
  rw [etaProd_smul_of_mem_Gamma1 18 Finset.univ etaIndex wExponents (by decide) (by decide) hγ τ]

private def parameter (i : Fin 9) (j : Fin 2) : ℝ := (row etaIndex i j : ℝ) / 18

private theorem parameter_smul_not_integral (i : Fin 9) (γ : SL(2, ℤ)) (s : Fin 2 → ℤ) :
    parameter i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) ≠
      fun j ↦ (s j : ℝ) := by
  intro h
  have he (j : Fin 2) : etaIndex i * γ 0 j = 18 * s j := by
    have hj := congrFun h j
    simp only [parameter, IndependentWork.X13Hyperelliptic.row, vecMul, dotProduct,
      Fin.sum_univ_two, cons_val_zero, cons_val_one,
      map_apply, eq_intCast, Int.cast_zero, zero_div, zero_mul, add_zero] at hj
    exact_mod_cast (show (etaIndex i : ℝ) * (γ 0 j : ℝ) = 18 * (s j : ℝ) by linarith)
  have hdet := Paper60.X13ModelWork.CuspDivisor.det_eq_one γ
  have hi : etaIndex i = 18 * (s 0 * γ 1 1 - s 1 * γ 1 0) := by
    linear_combination γ 1 1 * he 0 - γ 1 0 * he 1 - etaIndex i * hdet
  unfold etaIndex at hi
  have hb := i.isLt
  omega

private theorem parameter_not_integral (i : Fin 9) (s : Fin 2 → ℤ) :
    parameter i ≠ fun j ↦ (s j : ℝ) := by
  simpa using parameter_smul_not_integral i (1 : SL(2, ℤ)) s

theorem mdiff_etaProd (m : Fin 9 → ℤ) : MDiff (etaProd 18 Finset.univ etaIndex m) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hm : Set.MapsTo (fun z : ℂ ↦ 18 * z) {z : ℂ | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    simpa using mul_pos (by norm_num : (0 : ℝ) < 18) hz
  have hp : DifferentiableOn ℂ (fun z : ℂ ↦
      ∏ i : Fin 9, siegelFunction (parameter i) (18 * z) ^ m i) {z | 0 < z.im} := by
    apply DifferentiableOn.fun_finsetProd
    intro i _
    exact ((differentiableOn_siegelFunction _).zpow
      (.inl fun z hz ↦ siegelFunction_ne_zero (parameter_not_integral i) hz)).comp
      ((differentiable_id.const_mul (18 : ℂ)).differentiableOn) hm
  refine hp.congr fun z hz ↦ ?_
  simp only [Function.comp_apply, etaProd, siegelProd, coe_scale, Nat.cast_ofNat,
    ofComplex_apply_of_im_pos hz]
  rfl

/-- The scale by 18 at a cusp is an integral modular transformation followed by an affine map. -/
private theorem scale_cusp (γ : SL(2, ℤ)) :
    ∃ (n k : ℤ) (δ : SL(2, ℤ)) (b : ℝ) (ha : 0 < (k : ℝ) / n),
      0 < n ∧ 0 < k ∧ n * k = 18 ∧ k ∣ γ 1 0 ∧ IsCoprime (γ 0 0) k ∧
      δ 0 0 = n * γ 0 0 ∧ ∀ τ : ℍ,
        scale 18 (γ • τ) = δ • aff ((k : ℝ) / n) b ha τ := by
  obtain ⟨k, n, r, hk, hnr, hN, hc⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left (γ 1 0) (by decide : (18 : ℤ) ≠ 0))
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have hnz : 0 < n := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hkz.le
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
  let t : ℤ := 18 * γ 0 1 * u + γ 1 1 * v
  have hb : δ 0 0 * t + δ 0 1 * n = 18 * γ 0 1 := by
    have h1 : u * (n * γ 0 0) = 1 - v * r := by linear_combination huv
    have h2 : γ 0 0 * γ 1 1 - 1 = γ 0 1 * (r * k) := by rw [hc] at hdet; linear_combination hdet
    change (n * γ 0 0) * t + (-v) * n = _
    calc
      _ = 18 * γ 0 1 * (u * (n * γ 0 0)) + v * n * (γ 0 0 * γ 1 1 - 1) := by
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
  refine ⟨n, k, δ, (t : ℝ) / n, ha, hnz, hkz, hN.symm, hdiv, hcop, rfl, fun τ ↦ ?_⟩
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnz.ne'
  have hnC : (18 : ℂ) = (n : ℂ) * (k : ℂ) := by exact_mod_cast hN
  have hcC : (γ 1 0 : ℂ) = (r : ℂ) * (k : ℂ) := by exact_mod_cast hc
  have hbC : (δ 0 0 : ℂ) * (t : ℂ) + (δ 0 1 : ℂ) * (n : ℂ) = 18 * (γ 0 1 : ℂ) := by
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
      18 * ((γ 0 0 : ℂ) * τ + γ 0 1) / n := by
    field_simp [hn0]
    linear_combination ((k : ℂ) * (τ : ℂ)) * haC + hbC - ((γ 0 0 : ℂ) * (τ : ℂ)) * hnC
  have hden : (δ 1 0 : ℂ) * ((k : ℂ) / n * (τ : ℂ) + (t : ℂ) / n) + (δ 1 1 : ℂ) =
      ((γ 1 0 : ℂ) * τ + γ 1 1) / n := by
    field_simp [hn0]
    linear_combination ((k : ℂ) * (τ : ℂ)) * hrC + hdC - (τ : ℂ) * hcC
  rw [hnum, hden, div_div_div_cancel_right₀ hn0, mul_div_assoc]

/-- The sum determining the exponential rate of the Siegel product after a cusp scaling. -/
def cuspBernoulliSum (m : Fin 9 → ℤ) (a : ℤ) : ℝ :=
  ∑ i : Fin 9, (m i : ℝ) * bernoulliFun 2 (Int.fract ((etaIndex i * a : ℤ) / (18 : ℝ)))

private theorem siegelProd_growth (m : Fin 9 → ℤ) (γ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ siegelProd 18 Finset.univ etaIndex m (γ • τ)) =O[atImInfty]
      fun τ ↦ Real.exp (-(π * cuspBernoulliSum m (γ 0 0)) * τ.im) := by
  obtain ⟨ε, hε12, hε⟩ := exists_siegelFunction_smul_eq_mul γ
  have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε12
  let r (i : Fin 9) := parameter i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let e (i : Fin 9) := -(π * m i * bernoulliFun 2 (Int.fract (r i 0)))
  have hi (i : Fin 9) : (fun τ : ℍ ↦ siegelFunction (r i) τ ^ m i) =O[atImInfty]
      fun τ ↦ Real.exp (e i * τ.im) :=
    isBigO_siegelFunction_zpow (parameter_smul_not_integral i γ) (m i)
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
    have hr : r i 0 = (etaIndex i * γ 0 0 : ℤ) / (18 : ℝ) := by
      simp only [r, parameter, vecMul, dotProduct, Fin.sum_univ_two,
        IndependentWork.X13Hyperelliptic.row, cons_val_zero, cons_val_one, map_apply, eq_intCast,
        Int.cast_zero, Int.cast_mul, zero_div, zero_mul, add_zero]
      ring
    rw [show e i = -(π * m i * bernoulliFun 2 (Int.fract (r i 0))) from rfl, hr]
    ring

/-- The exponential rate bound in the original coordinates at an arbitrary cusp. -/
theorem etaProd_growth_at_cusp (m : Fin 9 → ℤ) (γ : SL(2, ℤ)) :
    ∃ (n k : ℤ), 0 < n ∧ 0 < k ∧ n * k = 18 ∧ k ∣ γ 1 0 ∧ IsCoprime (γ 0 0) k ∧
      (fun τ : ℍ ↦ etaProd 18 Finset.univ etaIndex m (γ • τ)) =O[atImInfty]
        fun τ ↦ Real.exp (-(π * cuspBernoulliSum m (n * γ 0 0)) * ((k : ℝ) / n) * τ.im) := by
  obtain ⟨n, k, δ, b, ha, hn, hk, hnk, hdiv, hcop, hδ, h⟩ := scale_cusp γ
  refine ⟨n, k, hn, hk, hnk, hdiv, hcop, ?_⟩
  have hh := (siegelProd_growth m δ).comp_tendsto (tendsto_aff _ b ha)
  simp only [Function.comp_def, aff_im, hδ] at hh
  exact hh.congr (fun τ ↦ (congrArg (siegelProd 18 Finset.univ etaIndex m) (h τ)).symm)
    (fun τ ↦ by ring_nf)

theorem cuspGrowth_etaProd (m : Fin 9 → ℤ) : CuspGrowth (etaProd 18 Finset.univ etaIndex m) := by
  intro γ
  obtain ⟨_, _, _, _, _, _, _, h⟩ := etaProd_growth_at_cusp m γ
  exact ⟨_, h⟩

abbrev X18 := Paper60.Analytic.Curve (Gamma1 18)

/-- The two analytic eta coordinates extend meromorphically to the compact curve. -/
theorem exists_coordinates :
    ∃ x y : MeromorphicFunction X18, ∀ τ : ℍ,
      x (ofQuotient (Quotient.mk _ τ)) = (xCoord τ : OnePoint ℂ) ∧
      y (ofQuotient (Quotient.mk _ τ)) = (yCoord τ : OnePoint ℂ) := by
  have hx : MDiff xCoord := mdiff_etaProd xExponents
  have hy : MDiff yCoord := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h := mdiff_etaProd wExponents
    rw [UpperHalfPlane.mdifferentiable_iff] at h
    exact h.sub (differentiableOn_const 1)
  have gx : CuspGrowth xCoord := cuspGrowth_etaProd xExponents
  have gy : CuspGrowth yCoord :=
    (cuspGrowth_etaProd wExponents).sub (cuspGrowth_const 1)
  refine ⟨meromorphicOfInvariant (Gamma1 18) xCoord hx x_invariant gx,
    meromorphicOfInvariant (Gamma1 18) yCoord hy y_invariant gy, fun τ ↦ ?_⟩
  exact ⟨meromorphicOfInvariant_ofQuotient_mk _ _ _ _ τ,
    meromorphicOfInvariant_ofQuotient_mk _ _ _ _ τ⟩

end

end Paper60.X18ModelWork.Coordinates
