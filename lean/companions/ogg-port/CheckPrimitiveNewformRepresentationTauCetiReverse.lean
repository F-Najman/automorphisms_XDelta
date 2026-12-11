import CheckPrimitiveNewformRepresentationTauCeti
import Theorems.Thm_CuspForm_exists_isPrimitiveForm_of_hasNebentypus_qCoeff_hecke_eigen
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues

/-! # The Tau Ceti classical newform as an FLT primitive form -/

set_option autoImplicit false

namespace Paper60.OggPort

open CongruenceSubgroup HeckeRing.GL2 ModularFormClass UpperHalfPlane Filter
open scoped ModularForm

noncomputable section

variable {N : ℕ} [NeZero N] {k : ℤ}

private theorem tauceti_newform_qCoeff_hecke_recurrence
    (F : Newform N k) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    qCoeff F.toCuspForm (p * n) +
      F.dirichletLift (p : ZMod N) * (p : ℂ) ^ (k - 1) *
        (if p ∣ n then qCoeff F.toCuspForm (n / p) else 0) =
      qCoeff F.toCuspForm p * qCoeff F.toCuspForm n := by
  have h := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom
    hp F.mem_charSpace _).mp (F.heckeTCuspNat_eq_qExpansion_coeff_smul hp) n
  rw [← F.dirichletLift_def] at h
  have h' := eq_sub_iff_add_eq.mp h
  by_cases hn : p ∣ n <;> simpa only [qCoeff, hn, ite_true, ite_false, mul_zero] using h'

/-- The good and bad prime recurrences of a Tau Ceti newform give the
normalized FLT eigenform with its zero-extended nebentypus. -/
theorem flt_isEigenformWith_of_tauceti_newform (F : Newform N k) :
    CuspForm.IsEigenformWith F.dirichletLift F.toCuspForm := by
  refine ⟨F.isNorm, fun p hp _ n => tauceti_newform_qCoeff_hecke_recurrence F hp n, ?_, ?_⟩
  · intro p hp hpN n
    have hz : F.dirichletLift (p : ZMod N) = 0 :=
      MulChar.map_nonunit _ (fun hu => (ZMod.isUnit_prime_iff_not_dvd hp).mp hu hpN)
    simpa only [hz, zero_mul, add_zero] using tauceti_newform_qCoeff_hecke_recurrence F hp n
  · apply (flt_hasNebentypus_iff_tauceti_mem_charSpace F.dirichletLift F.toCuspForm).mpr
    rw [F.dirichletLift_toUnitHom]
    exact F.mem_charSpace

set_option maxHeartbeats 650000 in
/-- The normalized cusp form of a Tau Ceti newform is primitive in the
FLT sense, at the same level and with the same nebentypus. -/
theorem flt_isPrimitiveForm_of_tauceti_newform (F : Newform N k) :
    CuspForm.IsPrimitiveForm F.dirichletLift F.toCuspForm := by
  have hF := flt_isEigenformWith_of_tauceti_newform F
  obtain ⟨M, hM₀, epsM, g, hMN, hg, hpacket⟩ :=
    CuspForm.exists_isPrimitiveForm_of_hasNebentypus_qCoeff_hecke_eigen N k F.dirichletLift
      F.toCuspForm F.ne_zero hF.hasNebentypus (qCoeff F.toCuspForm)
      (fun p hp _ n => tauceti_newform_qCoeff_hecke_recurrence F hp n)
  obtain ⟨G, hG, hGχ⟩ := exists_tauceti_newform_eq_of_flt_isPrimitiveForm hg
  have hχ : DirichletCharacter.changeLevel hMN epsM = F.dirichletLift := by
    rw [← DirichletCharacter.changeLevel_self F.dirichletLift (n := N)]
    apply (DirichletCharacter.changeLevel_eq_changeLevel_iff_eventually_apply_prime_eq
      hMN (dvd_refl N)).mpr
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop N] with p hpN hp
    exact (hpacket p hp (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) hpN)).2
  have hGχ' : G.χ.comp (ZMod.unitsMap hMN) = F.χ := by
    have h := congrArg MulChar.toUnitHom hχ
    rwa [← hGχ, G.changeLevel_dirichletLift_toUnitHom, F.dirichletLift_toUnitHom] at h
  have hFχ : F.χ.comp (ZMod.unitsMap (dvd_refl N)) = F.χ := by
    rw [ZMod.unitsMap_self, MonoidHom.comp_id]
  have hsame := Newform.level_eq_and_coe_eq_of_comp_unitsMap_eq G F hMN (dvd_refl N) hGχ' hFχ
    (S := ∅) fun p hp hpN _ => by
      rw [← G.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ (hpN.coprime_dvd_right hMN),
        ← F.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN, hG]
      exact (hpacket p hp (hp.coprime_iff_not_dvd.mp hpN)).1
  obtain ⟨rfl, hcoe⟩ := hsame
  have hform : g = F.toCuspForm := DFunLike.coe_injective (hG ▸ hcoe)
  have heps : epsM = F.dirichletLift := by simpa only [DirichletCharacter.changeLevel_self] using hχ
  rw [← hform, ← heps]
  exact hg

/-- At fixed level and weight, Tau Ceti newforms are exactly the FLT
primitive cusp forms with their Dirichlet characters. -/
def taucetiNewformEquivFLTPrimitive :
    Newform N k ≃ {x : DirichletCharacter ℂ N × CuspForm (Gamma1 N) k //
      CuspForm.IsPrimitiveForm x.1 x.2} where
  toFun F := ⟨(F.dirichletLift, F.toCuspForm), flt_isPrimitiveForm_of_tauceti_newform F⟩
  invFun x := (exists_tauceti_newform_eq_of_flt_isPrimitiveForm x.property).choose
  left_inv F := Newform.ext
    (exists_tauceti_newform_eq_of_flt_isPrimitiveForm (flt_isPrimitiveForm_of_tauceti_newform F)).choose_spec.1
  right_inv x := Subtype.ext (Prod.ext
    (exists_tauceti_newform_eq_of_flt_isPrimitiveForm x.property).choose_spec.2
    (exists_tauceti_newform_eq_of_flt_isPrimitiveForm x.property).choose_spec.1)

#print axioms CuspForm.exists_isPrimitiveForm_of_hasNebentypus_qCoeff_hecke_eigen
#print axioms flt_isEigenformWith_of_tauceti_newform
#print axioms flt_isPrimitiveForm_of_tauceti_newform
#print axioms taucetiNewformEquivFLTPrimitive

end

end Paper60.OggPort
