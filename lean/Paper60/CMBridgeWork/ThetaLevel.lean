import Paper60.CMBridgeWork.ThetaLevelFourier

/-! # Vanishing of the two sums of translates at a possible level drop

Poisson inversion expresses the Fricke transform of the actual theta
series as a sum over the ideal classes. The dual frequencies divisible
by p give zero for each class separately by primitivity. Together with
the ideal sum at infinity, this supplies the two orthogonality tests.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal ZLattice CMThetaForms TauCeti HeckeRing.GL2
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped NumberField MatrixGroups ModularForm Real

noncomputable section

variable {N D M p : ℕ} [NeZero N] [NeZero M] {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {g : Newform N 2} {ξ : HeckeChar K σ f}

namespace ThetaClasses

def dualClassFactor (σ : K →+* ℂ) (J : good f) (M : ℕ) : ℂ :=
  (scale J : ℂ)⁻¹ * (covolume (cmLattice σ J) : ℂ)⁻¹ * Complex.I * M

private theorem latticeSum_fricke (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hf : f ≠ ⊥) (J : good f) (u : (𝓞 K ⧸ f)ˣ) (τ : ℍ) :
    latticeSum σ J u (Function.Periodic.qParam 1 (frickeGL ℝ M • τ : ℍ)) *
      M * ((M : ℂ) * (τ : ℂ)) ^ (-(2 : ℤ)) = dualClassFactor σ J M *
        ∑' x : dual (cmLattice σ J), additivePhase σ J u x * dualMonomial M x τ := by
  let := (even_cmLattice σ hK hd J).discreteTopology
  let := isZLattice_cmLattice σ hK hd hf J
  have hτ : (M : ℂ) * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M)) τ.ne_zero
  have hJ : (scale J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos J).ne'
  apply mul_left_cancel₀ hJ
  rw [← mul_assoc, ← mul_assoc, ← linearTheta_cmLattice σ hK hd, frickeGL_smul_eq_S_smul,
    linearTheta_S_smul]
  simp only [coe_pos_real_smul,Complex.real_smul,Complex.ofReal_natCast,dualClassFactor,
    additivePhase,dualMonomial,zpow_neg,zpow_ofNat]
  have ht := τ.ne_zero
  field_simp

theorem thetaFunction_fricke [Fintype (𝓞 K ⧸ f)ˣ]
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) (τ : ℍ) :
    (thetaFunction ξ ∣[(2 : ℤ)] frickeGL ℝ M) τ =
      (Nat.card (𝓞 K)ˣ : ℂ)⁻¹ * ∑ c : ClassGroup (𝓞 K),
        dualClassFactor σ (representative hf c) M * dualClassSum ξ (representative hf c) M τ := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hdet : 0 < (frickeGL ℝ M : Matrix (Fin 2) (Fin 2) ℝ).det := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using val_det_frickeGL_pos (K := ℝ) (N := M)
  have hden : denom (frickeGL ℝ M) τ = M * τ := by simp [denom]
  have hq : ‖Function.Periodic.qParam 1 (frickeGL ℝ M • τ : ℍ)‖ < 1 := by
    simpa using norm_qParam_lt_one 1 (frickeGL ℝ M • τ)
  rw [ModularForm.slash_apply_of_det_pos _ hdet,thetaFunction,
    thetaIdealSum_eq_latticeSums hK hd ξ hf hq,hden,val_det_frickeGL,abs_of_pos hM,
    Complex.ofReal_natCast,show (2 : ℤ) - 1 = 1 by decide,zpow_one,
    mul_assoc,mul_assoc,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  let J := representative hf c
  let := (even_cmLattice σ hK hd J).discreteTopology
  let := isZLattice_cmLattice σ hK hd hf J
  rw [dualClassSum_expand,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_assoc, ← mul_assoc (latticeSum _ _ _ _), latticeSum_fricke σ hK hd hf, mul_left_comm]

theorem thetaFunction_fricke_sum_zero
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hξ : ξ.IsPrimitive) (hf : f ≠ ⊥)
    (hM : M = D * absNorm f) (hp : p.Prime)
    (hs : p ∣ absNorm f ∧ (DimensionBridge.splitType D p = .split → f ≤ span {(p : 𝓞 K)}))
    (τ : ℍ) : ∑ j ∈ Finset.range p,
      (thetaFunction ξ ∣[(2 : ℤ)] frickeGL ℝ M) (((j : ℝ) / p) +ᵥ τ) = 0 := by
  let := Ring.HasFiniteQuotients.finiteQuotient hf
  let := Fintype.ofFinite (𝓞 K ⧸ f)ˣ
  simp_rw [thetaFunction_fricke hK hd ξ hf]
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← Finset.mul_sum,dualClassSum_sum_zero hK hd ξ ((primitive_iff hf ξ).mp hξ) hf _ hM hp hs,
    mul_zero]

end ThetaClasses

private theorem coe_thetaForm (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (hf : f ≠ ⊥) {F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2}
    (hF : ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff ξ n) :
    ⇑F = thetaFunction ξ := by
  have hΓ := one_mem_strictPeriods_Gamma1_map M
  have hc (n : ℕ) : (qExpansion 1 F).coeff n = thetaCoeff ξ n := by
    by_cases hn : n = 0
    · subst n
      rw [CuspFormClass.qExpansion_coeff_zero F one_pos hΓ]
      unfold thetaCoeff
      simp_rw [Ideal.absNorm_eq_zero_iff]
      rw [finsum_cond_eq_left, ξ.map_bot]
    · exact hF ⟨n,Nat.pos_of_ne_zero hn⟩
  funext τ
  have hh := ModularForm.hasSum_qExpansion F one_pos hΓ τ
  simp only [hc] at hh
  exact hh.unique (hasSum_thetaCoeff hK hd ξ hf (by simpa using norm_qParam_lt_one 1 τ))

/-- If the associated newform loses any level exponent, the original
theta form and its Fricke transform both have zero sums of p translates. -/
theorem MatchesAway.vanishing_of_exponent_lt (hg : MatchesAway g ξ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (hξ : ξ.IsPrimitive) (hM : M = D * absNorm f)
    (hp : p.Prime) (hlt : N.factorization p < M.factorization p)
    {F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2}
    (hF : ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff ξ n) :
    (∀ τ : ℍ, ∑ j ∈ Finset.range p, F (((j : ℝ) / p) +ᵥ τ) = 0) ∧
    (∀ τ : ℍ, ∑ j ∈ Finset.range p, (frickeOperatorCusp 2 F) (((j : ℝ) / p) +ᵥ τ) = 0) := by
  have hf : f ≠ ⊥ := fun h => NeZero.ne M (by rw [hM,h,absNorm_bot,mul_zero])
  have hs := hg.support_of_exponent_lt hK hd hf hξ hp (by rwa [← hM])
  rw [coe_frickeOperatorCusp,coe_thetaForm hK hd hf hF]
  exact ⟨thetaFunction_sum_zero hK hd ξ hf hp hs,
    ThetaClasses.thetaFunction_fricke_sum_zero hK hd ξ hξ hf hM hp hs⟩

end
end Paper60.CMBridgeWork.IdealCharacters
