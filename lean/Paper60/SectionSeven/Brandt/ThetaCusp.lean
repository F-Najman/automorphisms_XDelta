import Paper60.CharacterHeckeWork.Hecke510.Result
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp

/-! # Differences of rank-four theta series are cusp forms on `Γ₀(p)`

Let `L₁`, `L₂` be full lattices in four-dimensional real inner product spaces with the same
covolume, whose theta series are weight-two modular forms `f₁`, `f₂` on `Γ₀(p)`, `p` prime.
Then `f₁ - f₂` vanishes at every cusp: on `Γ₀(p)` both theta series tend to `1` at `i∞`, and
every other `γ ∈ SL₂(ℤ)` is `g S Tʲ` with `g ∈ Γ₀(p)` (`exists_Gamma0_mul_S_mul_T_zpow`), where
Tau Ceti's inversion law `Θ_L ∣[2] S = (-i)² (covol L)⁻¹ Θ_{L^∨}` and equality of covolumes give
a difference of dual theta series, again tending to `0`. `thetaCuspDiff` is the resulting element
of `S₂(Γ₀(p))`; `coeffLin_thetaCuspDiff` gives its `q`-coefficients. Evenness of the lattices is
not needed here (it is implicit in the hypothesis that `f₁`, `f₂` are modular forms). -/

namespace Paper60.SectionSeven.Brandt

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane ModularGroup Filter Topology
open scoped MatrixGroups ModularForm UpperHalfPlane


/-- Every `γ ∈ SL₂(ℤ) \ Γ₀(p)` is `g S Tʲ` with `g ∈ Γ₀(p)`: take `j ≡ d c⁻¹ (mod p)` for
`γ = [[a, b], [c, d]]`. -/
theorem exists_Gamma0_mul_S_mul_T_zpow {p : ℕ} (hp : p.Prime) (γ : SL(2, ℤ))
    (hγ : γ ∉ Gamma0 p) : ∃ g ∈ Gamma0 p, ∃ j : ℤ, γ = g * S * T ^ j := by
  have := Fact.mk hp
  rw [Gamma0_mem] at hγ
  set c : ZMod p := ((γ 1 0 : ℤ) : ZMod p)
  set d : ZMod p := ((γ 1 1 : ℤ) : ZMod p)
  refine ⟨γ * T ^ (-((d / c).val : ℤ)) * S⁻¹, ?_, ((d / c).val : ℤ), by group⟩
  rw [Gamma0_mem]
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mk]
  simp
  change -d + c * (d / c) = 0
  rw [mul_div_cancel₀ _ hγ]
  ring


section Theta

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) [DiscreteTopology L₁] [DiscreteTopology L₂]

/-- `Θ_{L₁} - Θ_{L₂}` tends to `1 - 1 = 0` at `i∞`. -/
theorem isZeroAtImInfty_thetaSeries_sub :
    IsZeroAtImInfty (ZLattice.thetaSeries L₁ - ZLattice.thetaSeries L₂) := by
  have h := (ZLattice.tendsto_thetaSeries_atImInfty L₁).sub
    (ZLattice.tendsto_thetaSeries_atImInfty L₂)
  rw [sub_self] at h
  exact h

variable [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]

/-- For rank-four lattices of equal covolume, `(Θ_{L₁} - Θ_{L₂}) ∣[2] S` is a multiple of
`Θ_{L₁^∨} - Θ_{L₂^∨}`, hence zero at `i∞`. -/
theorem isZeroAtImInfty_thetaSeries_sub_slash_S
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (h₁ : Module.finrank ℝ E₁ = 4) (h₂ : Module.finrank ℝ E₂ = 4)
    (hc : ZLattice.covolume L₁ = ZLattice.covolume L₂) :
    IsZeroAtImInfty ((ZLattice.thetaSeries L₁ - ZLattice.thetaSeries L₂) ∣[(2 : ℤ)] S) := by
  have e₁ := ZLattice.thetaSeries_slash_S L₁ (k := 2) (by rw [h₁])
  have e₂ := ZLattice.thetaSeries_slash_S L₂ (k := 2) (by rw [h₂])
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at e₁ e₂
  rw [SlashAction.sub_slash, e₁, e₂, hc, ← smul_sub]
  have h := (isZeroAtImInfty_thetaSeries_sub (ZLattice.dual L₁) (ZLattice.dual L₂)).const_smul
    ((-Complex.I) ^ 2 * (ZLattice.covolume L₂ : ℂ)⁻¹)
  rw [smul_zero] at h
  exact h

end Theta

/-- **The difference of two rank-four theta series of equal covolume on `Γ₀(p)` vanishes at every
cusp**: all its `SL₂(ℤ)`-slashes are zero at `i∞`. -/
theorem isCusp_sub_of_theta {p : ℕ} (hp : p.Prime)
    (f₁ f₂ : ModularForm ((Gamma0 p).map (mapGL ℝ)) 2)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (h₁ : Module.finrank ℝ E₁ = 4) (h₂ : Module.finrank ℝ E₂ = 4)
    (hc : ZLattice.covolume L₁ = ZLattice.covolume L₂)
    (hf₁ : ⇑f₁ = ZLattice.thetaSeries L₁) (hf₂ : ⇑f₂ = ZLattice.thetaSeries L₂) :
    ∀ γ : SL(2, ℤ), IsZeroAtImInfty (⇑(f₁ - f₂) ∣[(2 : ℤ)] γ) := by
  have hF : ⇑(f₁ - f₂) = ZLattice.thetaSeries L₁ - ZLattice.thetaSeries L₂ := by
    rw [FunLike.coe_sub, hf₁, hf₂]
  have hinv : ∀ g ∈ Gamma0 p, ⇑(f₁ - f₂) ∣[(2 : ℤ)] g = ⇑(f₁ - f₂) := fun g hg => by
    rw [ModularForm.SL_slash]
    exact (f₁ - f₂).slash_action_eq' _ (Subgroup.mem_map_of_mem _ hg)
  intro γ
  by_cases hγ : γ ∈ Gamma0 p
  · rw [hinv γ hγ, hF]
    exact isZeroAtImInfty_thetaSeries_sub L₁ L₂
  · obtain ⟨g, hg, j, rfl⟩ := exists_Gamma0_mul_S_mul_T_zpow hp γ hγ
    rw [SlashAction.slash_mul, SlashAction.slash_mul, hinv g hg, hF, ModularForm.SL_slash]
    apply IsZeroAtImInfty.slash
    · change ((((T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) = 0
      rw [ModularGroup.coe_T_zpow]
      simp
    · exact isZeroAtImInfty_thetaSeries_sub_slash_S L₁ L₂ h₁ h₂ hc


/-- `f₁ - f₂ = Θ_{L₁} - Θ_{L₂}` as an element of `S₂(Γ₀(p))`. -/
noncomputable def thetaCuspDiff {p : ℕ} (hp : p.Prime)
    (f₁ f₂ : ModularForm ((Gamma0 p).map (mapGL ℝ)) 2)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (h₁ : Module.finrank ℝ E₁ = 4) (h₂ : Module.finrank ℝ E₂ = 4)
    (hc : ZLattice.covolume L₁ = ZLattice.covolume L₂)
    (hf₁ : ⇑f₁ = ZLattice.thetaSeries L₁) (hf₂ : ⇑f₂ = ZLattice.thetaSeries L₂) :
    Paper60.IndependentWork.HeckeInclusion.SH (Gamma0 p) where
  toSlashInvariantForm := (f₁ - f₂).toSlashInvariantForm
  holo' := (f₁ - f₂).holo'
  zero_at_cusps' {c} hc' := by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc'
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro γ _
    exact isCusp_sub_of_theta hp f₁ f₂ L₁ L₂ h₁ h₂ hc hf₁ hf₂ γ

theorem coe_thetaCuspDiff {p : ℕ} (hp : p.Prime)
    (f₁ f₂ : ModularForm ((Gamma0 p).map (mapGL ℝ)) 2)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (h₁ : Module.finrank ℝ E₁ = 4) (h₂ : Module.finrank ℝ E₂ = 4)
    (hc : ZLattice.covolume L₁ = ZLattice.covolume L₂)
    (hf₁ : ⇑f₁ = ZLattice.thetaSeries L₁) (hf₂ : ⇑f₂ = ZLattice.thetaSeries L₂) :
    ⇑(thetaCuspDiff hp f₁ f₂ L₁ L₂ h₁ h₂ hc hf₁ hf₂) = ⇑f₁ - ⇑f₂ := rfl

theorem toModularFormₗ_thetaCuspDiff {p : ℕ} (hp : p.Prime)
    (f₁ f₂ : ModularForm ((Gamma0 p).map (mapGL ℝ)) 2)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (h₁ : Module.finrank ℝ E₁ = 4) (h₂ : Module.finrank ℝ E₂ = 4)
    (hc : ZLattice.covolume L₁ = ZLattice.covolume L₂)
    (hf₁ : ⇑f₁ = ZLattice.thetaSeries L₁) (hf₂ : ⇑f₂ = ZLattice.thetaSeries L₂) :
    CuspForm.toModularFormₗ (thetaCuspDiff hp f₁ f₂ L₁ L₂ h₁ h₂ hc hf₁ hf₂) = f₁ - f₂ := by
  ext τ
  rfl

/-- The `q`-coefficients of `thetaCuspDiff`. -/
theorem coeffLin_thetaCuspDiff {p : ℕ} (hp : p.Prime)
    (f₁ f₂ : ModularForm ((Gamma0 p).map (mapGL ℝ)) 2)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (h₁ : Module.finrank ℝ E₁ = 4) (h₂ : Module.finrank ℝ E₂ = 4)
    (hc : ZLattice.covolume L₁ = ZLattice.covolume L₂)
    (hf₁ : ⇑f₁ = ZLattice.thetaSeries L₁) (hf₂ : ⇑f₂ = ZLattice.thetaSeries L₂) (n : ℕ) :
    Paper60.CharacterHeckeWork.Hecke510.coeffLin p n
        (thetaCuspDiff hp f₁ f₂ L₁ L₂ h₁ h₂ hc hf₁ hf₂) =
      (qExpansion 1 f₁).coeff n - (qExpansion 1 f₂).coeff n := by
  simp only [Paper60.CharacterHeckeWork.Hecke510.coeffLin, LinearMap.comp_apply,
    toModularFormₗ_thetaCuspDiff, map_sub, TauCeti.ModularForm.qExpansionLinearMap_apply]

end Paper60.SectionSeven.Brandt
