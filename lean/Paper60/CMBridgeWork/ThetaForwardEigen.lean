import Paper60.CMBridgeWork.ThetaForward
import Paper60.CMBridgeWork.FiniteNebentypus
import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # From the theta expansion of a cusp form to a full Hecke eigenform

The Sturm bound turns the recurrence into Hecke eigen-equations for all
sufficiently large primes without assuming a diamond character. At multiples
of those primes the same equations give the diamond action. Dirichlet's
theorem then covers every unit class and the recurrence gives the full
eigenform, including primes dividing the level.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped NumberField MatrixGroups ModularForm

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {σ : K →+* ℂ} {f : Ideal (𝓞 K)}
variable {D M : ℕ} [NeZero M]

omit [NeZero M] in
/-- The good-prime nebentypus prescription extends to the level by zero.
If a prime divides the norm of the modulus, `ξ((p)) = 0`. -/
theorem thetaInduces_all_primes (ξ : HeckeChar K σ f) {χ : (ZMod M)ˣ →* ℂˣ}
    (hM : M = D * absNorm f) (hχ : ThetaInduces ξ D M χ) {p : ℕ} (hp : p.Prime) :
    (MulChar.ofUnitHom χ : DirichletCharacter ℂ M) p * (p : ℂ) =
      (kroneckerSym (-(D : ℤ)) p : ℂ) * ξ.toFun (span {(p : 𝓞 K)}) := by
  by_cases hc : p.Coprime M
  · have h := hχ (ZMod.unitOfCoprime p hc) (p : ℤ) (by simp)
    rw [Int.cast_natCast, Int.cast_natCast] at h
    rw [← h, ← MulChar.ofUnitHom_coe, ZMod.coe_unitOfCoprime]
  rw [MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime p M).not.mpr hc), zero_mul]
  have hdvd := hp.coprime_iff_not_dvd.not.mp hc
  rw [not_not, hM] at hdvd
  rcases hp.dvd_mul.mp hdvd with hd | hf
  · have hz : kroneckerSym (-(D : ℤ)) p = 0 := by
      rw [kroneckerSym_eq_zero_iff, Int.gcd, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_comm]
      exact fun he ↦ hp.coprime_iff_not_dvd.mp (Nat.coprime_iff_gcd_eq_one.mpr he) hd
    rw [hz, Int.cast_zero, zero_mul]
  · have hz : ξ.toFun (span {(p : 𝓞 K)}) = 0 := by
      by_contra hn
      have h0 : span {(p : 𝓞 K)} ≠ ⊥ := by
        intro h
        rw [h, ξ.map_bot] at hn
        exact hn rfl
      have hc' := Ideal.absNorm_coprime_of_isCoprime_span_natCast
        (Ideal.isCoprime_iff_sup_eq.mpr ((ξ.ne_zero_iff _ h0).mp hn)).symm
      exact hp.coprime_iff_not_dvd.mp hc'.symm hf
    rw [hz, mul_zero]

variable {F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2} {ξ : HeckeChar K σ f}

omit [NeZero M] in
private theorem coeff_all (hF : ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff ξ n)
    (n : ℕ) : (qExpansion 1 F).coeff n = thetaCoeff ξ n := by
  by_cases hn : n = 0
  · subst n
    rw [CuspFormClass.qExpansion_coeff_zero F one_pos (one_mem_strictPeriods_Gamma1_map M)]
    unfold thetaCoeff
    simp_rw [Ideal.absNorm_eq_zero_iff]
    rw [finsum_cond_eq_left, ξ.map_bot]
  · exact hF ⟨n, Nat.pos_of_ne_zero hn⟩

private theorem theta_large_prime (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ))
    (hF : ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff ξ n)
    {p : ℕ} (hp : p.Prime) [NeZero p]
    (hpB : ModularForm.sturmLength ((Gamma1 M).map (mapGL ℝ)) 2 ≤ p) :
    heckeTCuspNat 2 p F = thetaCoeff ξ p • F := by
  have hΓ := one_mem_strictPeriods_Gamma1_map M
  apply CuspForm.toModularFormₗ_injective
  refine ModularForm.eq_of_coeff_eq_of_lt_sturmLength _ _ fun n hn ↦ ?_
  have hcoe (G : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2) :
      ⇑(CuspForm.toModularFormₗ G) = ⇑G := funext (CuspForm.toModularFormₗ_apply G)
  rw [strictWidthInfty_Gamma1, hcoe, hcoe]
  by_cases hn0 : n = 0
  · subst n
    rw [CuspFormClass.qExpansion_coeff_zero _ one_pos hΓ,
      CuspFormClass.qExpansion_coeff_zero _ one_pos hΓ]
  have hpn : ¬ p ∣ n := fun h ↦ (hn.trans_le hpB).not_ge (Nat.le_of_dvd
    (Nat.pos_of_ne_zero hn0) h)
  rw [heckeTCuspNat_def, qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime
      2 hp, ite_eq_right hpn, add_zero, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ,
    PowerSeries.coeff_smul, smul_eq_mul, coeff_all hF, coeff_all hF,
    thetaCoeff_prime_mul hK hd ξ hp, ite_eq_right hpn, sub_zero]

/-- At the predicted level the diamond action is forced by the theta expansion.
The only analytic hypothesis is that the expansion occurs in the cusp space of Γ₁. -/
theorem theta_mem_charSpace (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    {χ : (ZMod M)ˣ →* ℂˣ} (hχ : ThetaInduces ξ D M χ)
    (hF : ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff ξ n) :
    F ∈ cuspFormCharSpace 2 χ := by
  have hΓ := one_mem_strictPeriods_Gamma1_map M
  rw [mem_cuspFormCharSpace_iff]
  intro u
  obtain ⟨p, ⟨hp, hpu⟩, hpB⟩ := (Nat.infinite_setOfPred_prime_and_eq_mod u.isUnit).exists_notMem_finset
    (Finset.range (ModularForm.sturmLength ((Gamma1 M).map (mapGL ℝ)) 2))
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpM : p.Coprime M := (ZMod.isUnit_iff_coprime p M).mp (hpu ▸ u.isUnit)
  have he : ZMod.unitOfCoprime p hpM = u := Units.ext (by simpa using hpu)
  have hχp := hχ u (p : ℤ) (by simpa using hpu)
  rw [Int.cast_natCast, Int.cast_natCast] at hχp
  rw [diamondOpCuspHom_apply]
  refine CuspForm.qExpansion_injective one_pos hΓ (PowerSeries.ext fun n ↦ ?_)
  have h := congrArg (fun G : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2 ↦
    (qExpansion 1 G).coeff (p * n)) (theta_large_prime hK hd hF hp
      (Nat.le_of_not_gt (Finset.mem_range.not.mp hpB)))
  rw [heckeTCuspNat_def, qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime
      2 hp, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos,
    diamondOpCuspNat_of_coprime _ hpM, he, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ,
    PowerSeries.coeff_smul, smul_eq_mul, coeff_all hF, coeff_all hF,
    thetaCoeff_prime_mul hK hd ξ hp, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos,
    ← hχp, show (2 : ℤ) - 1 = 1 from rfl, zpow_one] at h
  dsimp only
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ,
    PowerSeries.coeff_smul, smul_eq_mul, coeff_all hF]
  apply mul_left_cancel₀ hp0
  linear_combination h

/-- A theta expansion at its predicted level automatically gives a normalized
simultaneous Hecke eigenform, with the character in Proposition 6.1. -/
theorem theta_eigenform (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (hM : M = D * absNorm f)
    (hF : ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff ξ n) :
    ∃ G : Eigenform M 2, G.toCuspForm = F ∧ ThetaInduces ξ D M G.χ ∧
      (qExpansion 1 G.toCuspForm).coeff 1 = 1 := by
  have hD : Int.IsFundamentalDiscr (-(D : ℤ)) :=
    hd ▸ Multiquadratic.isFundamentalDiscr_discr hK
  have hf : absNorm f ∣ M := by rw [hM]; exact dvd_mul_left _ _
  have hDM : D ∣ M := by rw [hM]; exact dvd_mul_right _ _
  let χ := (DimensionBridge.epsChar M D).toUnitHom / (part ξ).comp (integers hf)
  have hχ : ThetaInduces ξ D M χ := by
    apply (theta_iff ξ hf hD hDM χ).mpr
    simp [χ]
  have h₁ : (qExpansion 1 F).coeff 1 = 1 := (coeff_all hF 1).trans (thetaCoeff_one ξ)
  have h₀ : F ≠ 0 := by
    intro e
    simp [e, qExpansion_zero] at h₁
  have hmem := theta_mem_charSpace hK hd hχ hF
  suffices hh : ∃ G : Eigenform M 2, G.toCuspForm = F ∧ G.χ = χ by
    obtain ⟨G,he,hc⟩ := hh
    exact ⟨G,he,hc.symm ▸ hχ,he.symm ▸ h₁⟩
  apply (Eigenform.exists_toCuspForm_eq_and_χ_eq_iff_ne_zero_and_forall_prime_qExpansion_coeff_prime_mul
    hmem).mpr
  refine ⟨h₀, fun p hp ↦ ⟨thetaCoeff ξ p, fun n ↦ ?_⟩⟩
  rw [coeff_all hF, coeff_all hF, coeff_all hF, show (2 : ℤ) - 1 = 1 from rfl, zpow_one,
    thetaInduces_all_primes ξ hM hχ hp, thetaCoeff_prime_mul hK hd ξ hp]

end

end Paper60.CMBridgeWork.IdealCharacters
