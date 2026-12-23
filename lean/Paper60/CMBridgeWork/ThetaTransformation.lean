import Paper60.CMBridgeWork.ThetaIdealLattice
import Paper60.CMBridgeWork.ThetaLinearSlash
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-! # The CM theta transformation law

The lattice `√(2 / N J) σ(J f)` has level dividing `D N f`. The chosen
representatives of residues in `J` give dual translates of even squared
norm, so their linear theta series are also invariant under translation
by one. This enlarges the principal congruence group to `Γ₁(D N f)`.

The ideal sum therefore transforms at the predicted level, including
for imprimitive characters. The separate converse modulus bound remains
the input for exact newness and the global correspondence.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms ZLattice TauCeti HeckeRing.GL2
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped NumberField MatrixGroups ModularForm Real

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {D : ℕ}

namespace ThetaClasses

/-- A dual translate of even squared norm has integral exponents. -/
theorem linearTheta_slash_of_mem_Gamma1 {L : Submodule ℤ ℂ}
    [DiscreteTopology L] [IsZLattice ℝ L] (hL : ZLattice.IsEven L)
    {γ : ℂ} (hγ : γ ∈ dual L) (he : ∃ n : ℤ, ‖γ‖ ^ 2 = 2 * n)
    {N : ℕ} (hN : level L ∣ N) {A : SL(2, ℤ)} (hA : A ∈ Gamma1 N) :
    linearTheta L γ ∣[(2 : ℤ)] A = linearTheta L γ := by
  obtain ⟨n,hn⟩ := he
  have ht (j : ℤ) : linearTheta L γ ∣[(2 : ℤ)] (ModularGroup.T ^ j) = linearTheta L γ := by
    funext τ
    rw [TauCeti.ModularForm.slash_T_zpow_apply]
    apply linearTheta_vadd_eq_self
    intro v hv
    obtain ⟨m,hm⟩ := hL.exists_norm_add_sq_sub_norm_sq_eq hγ hv
    refine ⟨j * (m + n), ?_⟩
    push_cast
    linear_combination (j : ℝ) * (hm + hn)
  have hg : A * ModularGroup.T ^ (-(A 0 1)) ∈ Gamma (level L) := by
    obtain ⟨ha,hd,hc⟩ := (Gamma1_mem N A).mp hA
    apply Gamma_le_Gamma_of_dvd hN
    rw [Gamma_mem, coe_mul, ModularGroup.coe_T_zpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha,hd,hc]
  have e := linearTheta_slash_of_mem_Gamma hL hγ hg
  rw [show A = A * ModularGroup.T ^ (-(A 0 1)) * ModularGroup.T ^ (A 0 1) by group,
    SlashAction.slash_mul, e, ht]

/-- Comparison of the two analytic normalizations. In particular the linear
polynomial is evaluated on the translated point, including its scale factor. -/
theorem linearTheta_cmLattice (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (J : good f) (u : (𝓞 K ⧸ f)ˣ) (τ : ℍ) :
    linearTheta (cmLattice σ J) (point σ J (lift J u).val) τ =
      (scale J : ℂ) * latticeSum σ J u (Function.Periodic.qParam 1 τ) := by
  let e : ↥(J.val * f) ≃ₗ[ℤ] cmLattice σ J :=
    Submodule.equivMapOfInjective (point σ J) (point_injective σ J) ((J.val * f).restrictScalars ℤ)
  rw [linearTheta, ← e.toEquiv.tsum_eq, latticeSum, ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  have het : (e.toEquiv t : ℂ) = point σ J t.val := rfl
  have ht : (lift J u).val + t.val ∈ J.val :=
    J.val.add_mem (lift J u).property (Ideal.mul_le_left t.property)
  dsimp only
  rw [het, ← map_add, point_norm_sq_of_mem σ hK hd J ht, point_apply,
    Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

theorem latticeSum_slash (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) (J : good f) (u : (𝓞 K ⧸ f)ˣ)
    {A : SL(2, ℤ)} (hA : A ∈ Gamma1 (D * absNorm f)) (τ : ℍ) :
    latticeSum σ J u (Function.Periodic.qParam 1 (A • τ : ℍ)) *
      denom (mapGL ℝ A) τ ^ (-(2 : ℤ)) = latticeSum σ J u (Function.Periodic.qParam 1 τ) := by
  have hL := even_cmLattice σ hK hd J
  let := hL.discreteTopology
  let := isZLattice_cmLattice σ hK hd hf J
  have h := linearTheta_slash_of_mem_Gamma1 hL
    (point_mem_dual σ hK hd J (lift J u).property)
    (even_image σ hK hd J _ ⟨_,(lift J u).property,rfl⟩)
    (level_cmLattice_dvd σ hK hd hf J) hA
  have he := congrFun h τ
  rw [ModularForm.SL_slash_apply, linearTheta_cmLattice σ hK hd,
    linearTheta_cmLattice σ hK hd, mul_assoc] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos J).ne') he

end ThetaClasses

open ThetaClasses

/-- Weight-two transformation of the actual ideal series on `Γ₁(D N f)`,
for any Hecke character of infinity type `σ` with nonzero modulus. -/
theorem thetaTransforms (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) : ThetaTransforms ξ (D * absNorm f) := by
  let := Ring.HasFiniteQuotients.finiteQuotient hf
  let := Fintype.ofFinite (𝓞 K ⧸ f)ˣ
  intro A hA
  funext τ
  have hq (z : ℍ) : ‖Function.Periodic.qParam 1 z‖ < 1 := by
    simpa using norm_qParam_lt_one 1 z
  rw [ModularForm.SL_slash_apply, thetaFunction, thetaFunction,
    thetaIdealSum_eq_latticeSums hK hd ξ hf (hq (A • τ)),
    thetaIdealSum_eq_latticeSums hK hd ξ hf (hq τ), mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [mul_assoc]
    exact congrArg (_ * ·) (latticeSum_slash σ hK hd hf (representative hf c) u hA τ)

/-- The transformation law for every primitive character in Proposition 6.1. -/
theorem thetaTransformationLaw : ThetaTransformationLaw :=
  fun _ _ _ _ _ hK hd x hx ↦ thetaTransforms hK hd x.2.val hx

/-- Every primitive character gives a weight-two cusp form at the predicted level. -/
theorem thetaCuspForms : ThetaCuspForms :=
  thetaTransformationLaw_iff_cuspForms.mp thetaTransformationLaw

/-- The normalized simultaneous eigenform exists at the predicted level for
every character. Its eigenvalues come from the full theta expansion. -/
theorem exists_theta_eigenform {M : ℕ} [NeZero M] (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hM : M = D * absNorm f) :
    ∃ G : Eigenform M 2, ThetaInduces ξ D M G.χ ∧
      (qExpansion 1 G.toCuspForm).coeff 1 = 1 ∧
      ∀ n : ℕ+, (qExpansion 1 G.toCuspForm).coeff n = thetaCoeff ξ n := by
  have hf : f ≠ ⊥ := fun h ↦ NeZero.ne M (by rw [hM,h,absNorm_bot,mul_zero])
  have ht : ThetaTransforms ξ M := hM.symm ▸ thetaTransforms hK hd ξ hf
  obtain ⟨F,hF⟩ := (thetaTransforms_iff_cuspForm hK hd ξ hf).mp ht
  obtain ⟨G,he,hχ,h₁⟩ := theta_eigenform hK hd hM hF
  exact ⟨G,hχ,h₁,he.symm ▸ hF⟩

/-- A CM newform matching the theta series at all indices coprime to the
predicted level exists unconditionally at a divisor of that level. -/
theorem exists_theta_newform_at_divisor {M : ℕ} [NeZero M] (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hM : M = D * absNorm f) :
    ∃ (L : ℕ) (_ : NeZero L) (g : Newform L 2), L ∣ M ∧ HasCMBy g D ∧ MatchesAway g ξ ∧
      (∀ n : ℕ+, (n : ℕ).Coprime M → (qExpansion 1 g.toCuspForm).coeff n = thetaCoeff ξ n) ∧
      (L = M → IsThetaOf g ξ) := by
  obtain ⟨G,-,-,hG⟩ := exists_theta_eigenform hK hd ξ hM
  exact theta_newform_at_divisor hK hd hM hG

/-- The global correspondence of Proposition 6.1 is equivalent to the converse
modulus bound alone. -/
theorem heckeRibet_iff_ribetModulus :
    (∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
      Module.finrank ℚ K = 2 → discr K = -(D : ℤ) → HeckeRibet K σ D) ↔ RibetModulus :=
  heckeRibet_iff_transformation_and_modulus.trans (and_iff_right thetaTransformationLaw)

theorem ribetHeckeCount_of_modulus (hr : RibetModulus) : DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount_of_transformation thetaTransformationLaw hr

end
end Paper60.CMBridgeWork.IdealCharacters
