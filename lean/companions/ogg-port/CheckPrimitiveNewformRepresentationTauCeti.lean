import Definitions.Def_CuspForm_PrimitiveFormGamma1
import TauCeti.NumberTheory.ModularForms.Newforms.Associated
import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient

/-! # The FLT primitive packet and the Tau Ceti classical newform -/

set_option autoImplicit false

namespace Paper60.OggPort

open CongruenceSubgroup HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup ModularFormClass UpperHalfPlane
open scoped MatrixGroups ModularForm

noncomputable section

variable {N : ℕ} {k : ℤ}

private theorem sl_slash_apply_eq_mul_iff (g : ℍ → ℂ) (γ : SL(2, ℤ))
    (τ : ℍ) (c : ℂ) :
    (g ∣[k] mapGL ℝ γ) τ = c * g τ ↔
      g (γ • τ) = c * ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ k * g τ) := by
  let d := (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ))
  have hd : d ≠ 0 := by
    simpa only [d, ModularGroup.denom_apply] using
      denom_ne_zero (γ : GL (Fin 2) ℝ) τ
  change (g ∣[k] γ) τ = c * g τ ↔ _
  rw [ModularForm.SL_slash_apply (f := g) (k := k) γ τ, ModularGroup.denom_apply, _root_.zpow_neg,
    mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero k hd)]
  exact Iff.of_eq (congrArg (g (γ • τ) = ·) (by ring))

/-- The FLT nebentypus and the Tau Ceti diamond eigenspace use the same
character on the lower-right entry of a matrix in `Γ₀(N)`. -/
theorem flt_hasNebentypus_iff_tauceti_mem_charSpace
    (ε : DirichletCharacter ℂ N) (g : CuspForm (Gamma1 N) k) :
    CuspForm.HasNebentypus ε g ↔ g ∈ TauCeti.cuspFormCharSpace k ε.toUnitHom := by
  rw [TauCeti.mem_cuspFormCharSpace_iff_nebentypus]
  constructor
  · intro h γ
    funext τ
    rw [Pi.smul_apply, smul_eq_mul, MulChar.coe_toUnitHom, MonoidHom.coe_toHomUnits, Gamma0Map_apply]
    exact (sl_slash_apply_eq_mul_iff (k := k) g γ τ _).mpr (h γ γ.property τ)
  · intro h γ hγ τ
    have hh := congrFun (h ⟨γ, hγ⟩) τ
    rw [Pi.smul_apply, smul_eq_mul, MulChar.coe_toUnitHom, MonoidHom.coe_toHomUnits, Gamma0Map_apply] at hh
    exact (sl_slash_apply_eq_mul_iff (k := k) g γ τ _).mp hh

/-- At each prime away from its level, the Tau Ceti Hecke operator on an
FLT eigenform acts by the FLT Fourier coefficient. -/
theorem tauceti_heckeTCuspNat_eq_qCoeff_smul_of_flt_isEigenformWith
    [NeZero N] {ε : DirichletCharacter ℂ N} {g : CuspForm (Gamma1 N) k}
    (hg : CuspForm.IsEigenformWith ε g) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : Nat.Coprime ℓ N) :
    heckeTCuspNat k ℓ (_hn := ⟨hℓ.ne_zero⟩) g = qCoeff g ℓ • g := by
  have hχ := (flt_hasNebentypus_iff_tauceti_mem_charSpace ε g).mp hg.hasNebentypus
  apply (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hℓ hℓN hχ _).mpr
  intro n
  rw [MulChar.coe_toUnitHom, ZMod.coe_unitOfCoprime]
  change qCoeff g (ℓ * n) = qCoeff g ℓ * qCoeff g n - _
  apply eq_sub_iff_add_eq.mpr
  have h := hg.hecke_of_not_dvd hℓ (hℓ.coprime_iff_not_dvd.mp hℓN) n
  by_cases hn : ℓ ∣ n <;> simpa [qCoeff, hn] using h

/-- The Tau Ceti newform supplies an FLT occurrence of its good eigenpacket
with the same zero-extended nebentypus. -/
theorem flt_eigenpacketOccursAt_of_tauceti_newform
    [NeZero N] (g : Newform N k) :
    CuspForm.EigenpacketOccursAt k (fun n => qCoeff g.toCuspForm n)
      (fun n => g.dirichletLift (n : ZMod N)) N := by
  have hχ : g.toCuspForm ∈ TauCeti.cuspFormCharSpace k g.dirichletLift.toUnitHom := by
    rw [g.dirichletLift_toUnitHom]
    exact g.mem_charSpace
  refine ⟨g.dirichletLift, g.toCuspForm, g.ne_zero,
    (flt_hasNebentypus_iff_tauceti_mem_charSpace g.dirichletLift g.toCuspForm).mpr hχ,
    N.primeFactors, fun ℓ hℓ hS => ⟨rfl, ?_⟩⟩
  have hℓN : ¬ ℓ ∣ N := fun h => hS (Nat.mem_primeFactors.mpr ⟨hℓ, h, NeZero.ne N⟩)
  have hcop := hℓ.coprime_iff_not_dvd.mpr hℓN
  have he := g.toEigenformAwayFromLevel.heckeTCuspNat_eq_eigenvalue_smul hℓ hcop
  have hrec := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul
    hℓ hcop g.mem_charSpace _).mp he
  intro n
  have h := hrec n
  have hEigen : g.eigenvalue ⟨ℓ, hℓ.pos⟩ hcop = qCoeff g.toCuspForm ℓ :=
    (g.qExpansion_coeff_eq_eigenvalue ⟨ℓ, hℓ.pos⟩ hcop).symm
  have hε : (g.χ (ZMod.unitOfCoprime ℓ hcop) : ℂ) = g.dirichletLift (ℓ : ZMod N) := by
    rw [← ZMod.coe_unitOfCoprime ℓ hcop, ← MulChar.coe_toUnitHom, g.dirichletLift_toUnitHom]
  rw [hEigen, hε] at h
  have h' := eq_sub_iff_add_eq.mp h
  by_cases hn : ℓ ∣ n <;> simpa only [qCoeff, hn, ite_true, ite_false, mul_zero] using h'

/-- The Tau Ceti associate of an FLT eigenform has divisor level, the
induced FLT nebentypus, and the same coefficients at all primes away from
the original level. -/
theorem exists_tauceti_newform_of_flt_isEigenformWith
    [NeZero N] {ε : DirichletCharacter ℂ N} {g : CuspForm (Gamma1 N) k}
    (hg : CuspForm.IsEigenformWith ε g) :
    ∃ (M : ℕ) (_ : NeZero M) (hM : M ∣ N) (F : Newform M k),
      F.χ.comp (ZMod.unitsMap hM) = ε.toUnitHom ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N → qCoeff F.toCuspForm p = qCoeff g p := by
  have hχ := (flt_hasNebentypus_iff_tauceti_mem_charSpace ε g).mp hg.hasNebentypus
  have hne : g ≠ 0 := by
    intro hz
    have h := hg.qCoeff_one
    simp [hz, qCoeff, UpperHalfPlane.qExpansion_zero] at h
  obtain ⟨M, hM₀, hM, F, hFχ, hF⟩ :=
    Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul hχ hne
      (fun _ hp hcop => tauceti_heckeTCuspNat_eq_qCoeff_smul_of_flt_isEigenformWith hg hp hcop)
  refine ⟨M, hM₀, hM, F, hFχ, fun p hp hpN => ?_⟩
  have hcop := hp.coprime_iff_not_dvd.mpr hpN
  exact (F.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ (hcop.coprime_dvd_right hM)).trans (hF p hp hcop)

set_option maxHeartbeats 650000 in
/-- A primitive FLT form is a Tau Ceti newform at the very same level.
Both the underlying cusp form and its zero-extended nebentypus agree,
so the entire Fourier expansion agrees. -/
theorem exists_tauceti_newform_eq_of_flt_isPrimitiveForm
    [NeZero N] {ε : DirichletCharacter ℂ N} {g : CuspForm (Gamma1 N) k}
    (hg : CuspForm.IsPrimitiveForm ε g) :
    ∃ F : Newform N k, F.toCuspForm = g ∧ F.dirichletLift = ε := by
  obtain ⟨M, hM₀, hM, F, hFχ, hF⟩ :=
    exists_tauceti_newform_of_flt_isEigenformWith hg.isEigenformWith
  have hlvl : M = N := by
    by_contra hne
    apply hg.not_eigenpacketOccursAt hM hne
    obtain ⟨epsM, w, hw₀, hwM, S, hw⟩ := flt_eigenpacketOccursAt_of_tauceti_newform F
    have hε : DirichletCharacter.changeLevel hM F.dirichletLift = ε := by
      apply MulChar.equivToUnitHom.injective
      rw [← MulChar.toUnitHom_eq, F.changeLevel_dirichletLift_toUnitHom, hFχ, MulChar.toUnitHom_eq]
    refine ⟨epsM, w, hw₀, hwM, S ∪ N.primeFactors, fun p hp hpS => ?_⟩
    have hpN : ¬ p ∣ N := fun h => hpS (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp, h, NeZero.ne N⟩))
    obtain ⟨hχp, hrec⟩ := hw p hp (fun h => hpS (Finset.mem_union_left _ h))
    have hχp' : F.dirichletLift (p : ZMod M) = ε (p : ZMod N) := by
      rw [← hε, ← ZMod.coe_unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpN),
        DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hM]
    refine ⟨hχp.trans hχp', fun n => ?_⟩
    change _ = qCoeff g p * qCoeff w n
    rw [← hF p hp hpN]
    exact hrec n
  subst M
  have hχ : F.χ = ε.toUnitHom := by
    simpa only [ZMod.unitsMap_self, MonoidHom.comp_id] using hFχ
  have hgχ := (flt_hasNebentypus_iff_tauceti_mem_charSpace ε g).mp hg.isEigenformWith.hasNebentypus
  have hgχ' : g ∈ TauCeti.cuspFormCharSpace k F.χ := hχ.symm ▸ hgχ
  have he (p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p N) :
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) g = F.eigenvalue ⟨p, hp.pos⟩ hcop • g := by
    rw [tauceti_heckeTCuspNat_eq_qCoeff_smul_of_flt_isEigenformWith hg.isEigenformWith hp hcop,
      ← hF p hp (hp.coprime_iff_not_dvd.mp hcop)]
    exact congrArg (· • g) (F.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hcop)
  have hform := F.eq_qExpansion_coeff_one_smul_of_forall_prime_heckeTCuspNat_eq_smul hgχ' he
  change g = qCoeff g 1 • F.toCuspForm at hform
  rw [hg.isEigenformWith.qCoeff_one, one_smul] at hform
  refine ⟨F, hform.symm, ?_⟩
  apply MulChar.equivToUnitHom.injective
  rw [F.dirichletLift_equivToUnitHom, hχ, MulChar.toUnitHom_eq]

#print axioms flt_hasNebentypus_iff_tauceti_mem_charSpace
#print axioms tauceti_heckeTCuspNat_eq_qCoeff_smul_of_flt_isEigenformWith
#print axioms flt_eigenpacketOccursAt_of_tauceti_newform
#print axioms exists_tauceti_newform_of_flt_isEigenformWith
#print axioms exists_tauceti_newform_eq_of_flt_isPrimitiveForm

end

end Paper60.OggPort
