import Paper60.SectionSeven.Brandt.ThetaCusp
import TauCeti.NumberTheory.ModularForms.ThetaSeries.CosetSplitting

/-! # Differences of rank-four theta series at composite level

Let `L₁`, `L₂` be even lattices of rank four with the same covolume whose theta series are
weight-two modular forms on `Γ₀(N)`. If their Gauss sums `G_L(a, c)` agree for every divisor
`c` of `N`, then `Θ_{L₁} - Θ_{L₂}` is a cusp form.

* Every `A ∈ SL₂(ℤ)` is `γ⁻¹ B` with `γ ∈ Γ₀(N)` and lower left entry of `B` equal to
  `gcd(A₁₀, N)` (`exists_Gamma0_mul_eq_gcd`).
* By Tau Ceti's coset splitting, `Θ_L ∣[k] B` tends at `i∞` to
  `(covol L)⁻¹ (-i/c)^k G_L(B₀₀, c)` when `B₁₀ = c > 0`
  (`tendsto_thetaSeries_slash_gaussSum`).
-/

namespace Paper60.SectionSeven.Brandt

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane ModularGroup Filter Topology
  Complex
open scoped MatrixGroups ModularForm UpperHalfPlane Real RealInnerProductSpace Pointwise

/-- If `y` and `s` are coprime, some `y + k s` is coprime to a given nonzero `M`: take for `k`
the product of the primes of `M` that do not divide `y`. -/
theorem exists_isCoprime_add_mul {y s : ℤ} (h : IsCoprime y s) {M : ℕ} (hM : M ≠ 0) :
    ∃ k : ℤ, IsCoprime (y + k * s) (M : ℤ) := by
  classical
  set P : Finset ℕ := M.primeFactors.filter fun r => ¬ (r : ℤ) ∣ y
  refine ⟨∏ r ∈ P, (r : ℤ), ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro r hr hrx hrM
  have hrx' : (r : ℤ) ∣ y + (∏ r ∈ P, (r : ℤ)) * s := Int.natCast_dvd.mpr hrx
  have hr' : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  by_cases hy : (r : ℤ) ∣ y
  · have hk : ¬ (r : ℤ) ∣ ∏ r ∈ P, (r : ℤ) := by
      intro hd
      obtain ⟨r', hr'm, hdr⟩ := (Prime.dvd_finsetProd_iff hr' _).mp hd
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hr'm
      have e : r = r' :=
        (Nat.prime_dvd_prime_iff_eq hr hr'm.1.1).mp (Int.natCast_dvd_natCast.mp hdr)
      exact hr'm.2 (e ▸ hy)
    have hks : (r : ℤ) ∣ (∏ r ∈ P, (r : ℤ)) * s := by
      have := dvd_sub hrx' hy
      simpa using this
    rcases hr'.dvd_or_dvd hks with hd | hd
    · exact hk hd
    · exact hr'.not_isUnit (h.isUnit_of_dvd' hy hd)
  · have hmem : r ∈ P := by
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hr, hrM, hM⟩, hy⟩
    have hk : (r : ℤ) ∣ ∏ r ∈ P, (r : ℤ) := Finset.dvd_prod_of_mem _ hmem
    apply hy
    have := dvd_sub hrx' (dvd_mul_of_dvd_left hk s)
    simpa using this

/-- Every `A ∈ SL₂(ℤ)` can be moved by `Γ₀(N)` on the left to a matrix whose lower left entry is
`gcd(A₁₀, N)`. -/
theorem exists_Gamma0_mul_eq_gcd {N : ℕ} (hN : N ≠ 0) (A : SL(2, ℤ)) :
    ∃ γ ∈ Gamma0 N, (γ * A : SL(2, ℤ)) 1 0 = (Int.gcd (A 1 0) N : ℤ) := by
  set a := A 0 0
  set c := A 1 0
  have hdet : a * A 1 1 - A 0 1 * c = 1 := by
    have := A.det_coe
    rwa [Matrix.det_fin_two] at this
  set g : ℕ := Int.gcd c N
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hN)
  obtain ⟨c', hc'⟩ : (g : ℤ) ∣ c := Int.gcd_dvd_left _ _
  obtain ⟨N', hN'⟩ : (g : ℤ) ∣ (N : ℤ) := Int.gcd_dvd_right _ _
  have hcop1 : IsCoprime N' c' := by
    have e : g = g * Int.gcd c' N' := by
      conv_lhs => rw [show g = Int.gcd c N from rfl, hc', hN', Int.gcd_mul_left]
      simp
    have h1 : Int.gcd c' N' = 1 := by
      have := e
      nth_rewrite 1 [← mul_one g] at this
      exact (Nat.eq_of_mul_eq_mul_left hg this).symm
    exact (Int.isCoprime_iff_gcd_eq_one.mpr h1).symm
  have hac : IsCoprime a c := ⟨A 1 1, -A 0 1, by linear_combination hdet⟩
  have hcop2 : IsCoprime a c' := by
    rw [hc'] at hac
    exact hac.of_mul_right_right
  obtain ⟨t₀, y₀, h₀⟩ := hcop1.mul_left hcop2
  have hy₀ : IsCoprime y₀ (N' * a) := ⟨c', t₀, by linear_combination h₀⟩
  obtain ⟨k, hk⟩ := exists_isCoprime_add_mul hy₀ hN
  set y := y₀ + k * (N' * a)
  set t := t₀ - k * c'
  have ht : t * (N' * a) + y * c' = 1 := by
    simp only [t, y]
    linear_combination h₀
  have hty : IsCoprime t y := ⟨N' * a, c', by linear_combination ht⟩
  obtain ⟨u, v, huv⟩ := hk.symm.mul_left hty
  let γ : SL(2, ℤ) := ⟨!![v, -u; (N : ℤ) * t, y], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  refine ⟨γ, ?_, ?_⟩
  · rw [Gamma0_mem]
    simp [γ]
  · show ((γ : Matrix (Fin 2) (Fin 2) ℤ) * A) 1 0 = _
    simp only [γ, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    linear_combination t * a * hN' + y * hc' + (g : ℤ) * ht

section Limit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {k : ℕ}

/-- **The value of `Θ_L ∣[k] A` at `i∞`**, for an even full lattice of rank `2k` and lower left
entry `c > 0`: `(covol L)⁻¹ (-i/c)^k G_L(A₀₀, c)`. -/
theorem tendsto_thetaSeries_slash_gaussSum (hL : ZLattice.IsEven L)
    (hk : Module.finrank ℝ E = 2 * k) (A : SL(2, ℤ)) {c : ℕ} [NeZero c]
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (hc : A 1 0 = c) :
    Tendsto (ZLattice.thetaSeries L ∣[(k : ℤ)] A) atImInfty
      (𝓝 ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I / c) ^ k * ZLattice.gaussSum L hL (A 0 0) c)) := by
  classical
  set n : ℕ := Fintype.card (L ⧸ ((c : ℝ) • L).submoduleOf L)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let w : ZLattice.dual L → ℂ := fun m => (n : ℂ)⁻¹ *
    (ZLattice.gaussSumTwisted L hL (A 0 0) c m *
      cexp (2 * π * Complex.I * ((A 1 1 * ‖(m : E)‖ ^ 2 / (2 * c) : ℝ) : ℂ)))
  have hw : ∀ m, ‖w m‖ ≤ 1 := by
    intro m
    simp only [w, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_exp_two_pi_mul_I_mul_ofReal, mul_one]
    rw [inv_mul_le_one₀ (by exact_mod_cast Fintype.card_pos)]
    exact ZLattice.norm_gaussSumTwisted_le hL _ _ m
  have hs := ZLattice.summable_exp_neg_mul_norm_add_sq (ZLattice.dual L) (c := π * 1)
    (by positivity) (0 : E)
  have h := ZLattice.tendsto_tsum_mul_thetaTerm_atImInfty (ZLattice.dual L) 0 w hw hs
  have hlim : (∑' v : ZLattice.dual L, if (0 : E) + (v : E) = 0 then w v else 0) = w 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro v hv
      rw [ite_eq_right_iff]
      intro h0
      exact absurd (by simpa using h0) hv
  rw [hlim] at h
  have heq : (ZLattice.thetaSeries L ∣[(k : ℤ)] A) = fun τ : ℍ =>
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I / c) ^ k * ((n : ℂ) *
        ∑' v : ZLattice.dual L, w v * cexp (π * Complex.I * (‖(0 : E) + (v : E)‖ ^ 2 : ℝ) * τ)) := by
    funext τ
    rw [hL.thetaSeries_slash_apply_eq_tsum_gaussSumTwisted hk A hc τ]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [w, zero_add]
    field_simp
  rw [heq]
  convert (h.const_mul (n : ℂ)).const_mul
    ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I / c) ^ k) using 2
  simp only [w, ZLattice.gaussSumTwisted_zero, Submodule.coe_zero, norm_zero]
  field_simp
  simp

end Limit

/-- The Gauss sum of `L` at `c`, with the finite quotient `L / cL` made a `Fintype`. -/
noncomputable def gaussSumC {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.IsEven L) (a : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  @ZLattice.gaussSum E _ _ L hL a c (Fintype.ofFinite _)

theorem gaussSum_eq_gaussSumC {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.IsEven L) (a : ℤ) (c : ℕ) [NeZero c]
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] :
    ZLattice.gaussSum L hL a c = gaussSumC L hL a c := by
  unfold gaussSumC
  congr 1
  exact Subsingleton.elim _ _

/-- **Cusp criterion.** The difference of the theta series of two even rank-four lattices of
equal covolume, both modular on `Γ₀(N)`, vanishes at every cusp if their Gauss sums agree at
every divisor of `N`. -/
theorem isCusp_sub_of_gaussSum {N : ℕ} [NeZero N]
    (f₁ f₂ : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hL₁ : ZLattice.IsEven L₁) (hL₂ : ZLattice.IsEven L₂)
    (h₁ : Module.finrank ℝ E₁ = 2 * 2) (h₂ : Module.finrank ℝ E₂ = 2 * 2)
    (hc : ZLattice.covolume L₁ = ZLattice.covolume L₂)
    (hf₁ : ⇑f₁ = ZLattice.thetaSeries L₁) (hf₂ : ⇑f₂ = ZLattice.thetaSeries L₂)
    (hg : ∀ (c : ℕ) [NeZero c], c ∣ N → ∀ a : ℤ, gaussSumC L₁ hL₁ a c = gaussSumC L₂ hL₂ a c) :
    ∀ γ : SL(2, ℤ), IsZeroAtImInfty (⇑(f₁ - f₂) ∣[(2 : ℤ)] γ) := by
  have hF : ⇑(f₁ - f₂) = ZLattice.thetaSeries L₁ - ZLattice.thetaSeries L₂ := by
    rw [FunLike.coe_sub, hf₁, hf₂]
  have hinv : ∀ g ∈ Gamma0 N, ⇑(f₁ - f₂) ∣[(2 : ℤ)] g = ⇑(f₁ - f₂) := fun g hg => by
    rw [ModularForm.SL_slash]
    exact (f₁ - f₂).slash_action_eq' _ (Subgroup.mem_map_of_mem _ hg)
  intro A
  obtain ⟨γ, hγ, he⟩ := exists_Gamma0_mul_eq_gcd (NeZero.ne N) A
  set e : ℕ := Int.gcd (A 1 0) N
  have he0 : NeZero e := ⟨(Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast NeZero.ne N)).ne'⟩
  have heN : e ∣ N := by
    have := Int.gcd_dvd_right (A 1 0) (N : ℤ)
    exact Int.natCast_dvd_natCast.mp this
  have hA : A = γ⁻¹ * (γ * A) := by group
  rw [hA, SlashAction.slash_mul, hinv _ (inv_mem hγ), hF, SlashAction.sub_slash]
  let _ := Fintype.ofFinite (L₁ ⧸ ((e : ℝ) • L₁).submoduleOf L₁)
  let _ := Fintype.ofFinite (L₂ ⧸ ((e : ℝ) • L₂).submoduleOf L₂)
  have t₁ := tendsto_thetaSeries_slash_gaussSum hL₁ h₁ (γ * A) he
  have t₂ := tendsto_thetaSeries_slash_gaussSum hL₂ h₂ (γ * A) he
  have ht := t₁.sub t₂
  rw [gaussSum_eq_gaussSumC, gaussSum_eq_gaussSumC, hg e heN, hc, sub_self] at ht
  exact ht

/-- `f₁ - f₂ = Θ_{L₁} - Θ_{L₂}` as an element of `S₂(Γ₀(N))`, from equal Gauss sums. -/
noncomputable def thetaCuspDiffGauss {N : ℕ} [NeZero N]
    (f₁ f₂ : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hL₁ : ZLattice.IsEven L₁) (hL₂ : ZLattice.IsEven L₂)
    (h₁ : Module.finrank ℝ E₁ = 2 * 2) (h₂ : Module.finrank ℝ E₂ = 2 * 2)
    (hc : ZLattice.covolume L₁ = ZLattice.covolume L₂)
    (hf₁ : ⇑f₁ = ZLattice.thetaSeries L₁) (hf₂ : ⇑f₂ = ZLattice.thetaSeries L₂)
    (hg : ∀ (c : ℕ) [NeZero c], c ∣ N → ∀ a : ℤ, gaussSumC L₁ hL₁ a c = gaussSumC L₂ hL₂ a c) :
    Paper60.IndependentWork.HeckeInclusion.SH (Gamma0 N) where
  toSlashInvariantForm := (f₁ - f₂).toSlashInvariantForm
  holo' := (f₁ - f₂).holo'
  zero_at_cusps' {c} hc' := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc'
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro γ _
    exact isCusp_sub_of_gaussSum f₁ f₂ L₁ L₂ hL₁ hL₂ h₁ h₂ hc hf₁ hf₂ hg γ

/-- The `q`-coefficients of `thetaCuspDiffGauss`. -/
theorem coeffLin_thetaCuspDiffGauss {N : ℕ} [NeZero N]
    (f₁ f₂ : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hL₁ : ZLattice.IsEven L₁) (hL₂ : ZLattice.IsEven L₂)
    (h₁ : Module.finrank ℝ E₁ = 2 * 2) (h₂ : Module.finrank ℝ E₂ = 2 * 2)
    (hc : ZLattice.covolume L₁ = ZLattice.covolume L₂)
    (hf₁ : ⇑f₁ = ZLattice.thetaSeries L₁) (hf₂ : ⇑f₂ = ZLattice.thetaSeries L₂)
    (hg : ∀ (c : ℕ) [NeZero c], c ∣ N → ∀ a : ℤ, gaussSumC L₁ hL₁ a c = gaussSumC L₂ hL₂ a c)
    (n : ℕ) :
    Paper60.CharacterHeckeWork.Hecke510.coeffLin N n
        (thetaCuspDiffGauss f₁ f₂ L₁ L₂ hL₁ hL₂ h₁ h₂ hc hf₁ hf₂ hg) =
      (qExpansion 1 f₁).coeff n - (qExpansion 1 f₂).coeff n := by
  have e : CuspForm.toModularFormₗ (thetaCuspDiffGauss f₁ f₂ L₁ L₂ hL₁ hL₂ h₁ h₂ hc hf₁ hf₂ hg) =
      f₁ - f₂ := by
    ext τ
    rfl
  simp only [Paper60.CharacterHeckeWork.Hecke510.coeffLin, LinearMap.comp_apply, e, map_sub,
    TauCeti.ModularForm.qExpansionLinearMap_apply]

end Paper60.SectionSeven.Brandt
