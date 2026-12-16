import TauCeti.NumberTheory.ModularForms.AtkinLehner.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
import TauCeti.NumberTheory.ModularForms.Newforms.Twist
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! The partial Atkin–Lehner transform appearing in the Fricke transform of a twist.
The dependence on the residue class of the translation is through the component
of the nebentypus at the twisting prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.OggPort.Conductor

open TauCeti HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane Matrix.GeneralLinearGroup
open scoped ZMod ModularForm MatrixGroups TauCeti.ExactDivisor BigOperators

noncomputable section

variable {N Q m : ℕ} [NeZero N] [NeZero m]

omit [NeZero N] [NeZero m] in
private theorem atkinLehner_twistTranslation (hN : N ∣ Q * m)
    {a b c : ℤ} (hab : (Q : ℤ) * a * b - m * c = 1) :
    IsAtkinLehnerMatrix N Q !![(Q : ℤ) * a, c; (Q : ℤ) * m, (Q : ℤ) * b] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simpa only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_mul] using
      (show (N : ℤ) ∣ ((Q * m : ℕ) : ℤ) by exact_mod_cast hN)
  · simp
  · rw [Matrix.det_fin_two_of]
    linear_combination (Q : ℤ) * hab

omit [NeZero N] in
private theorem translation_mul_fricke [NeZero Q]
    (hN : N ∣ Q * m) {a b c : ℤ} (hab : (Q : ℤ) * a * b - m * c = 1) :
    upperRightHom ((a : ℝ) / m) * frickeGL ℝ (Q * m * m) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (m : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne m))) *
      (atkinLehnerGL (NeZero.pos Q) (atkinLehner_twistTranslation hN hab) *
        upperRightHom (-(b : ℝ) / m)) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hr : (Q : ℝ) * a * b - m * c = 1 := by exact_mod_cast hab
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.natCast_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp <;> first | simp | (ring; done) | linear_combination hr

omit [NeZero m] in
/-- At the full exact divisor the first coefficient has norm one for every
choice of Atkin–Lehner matrix, also for nontrivial nebentypus. -/
private theorem full_atkinLehner_norm (f : Newform N 2)
    {W : Matrix (Fin 2) (Fin 2) ℤ} (hW : IsAtkinLehnerMatrix N N W) :
    ‖(qExpansion 1 (atkinLehnerOperatorGamma1Cusp (NeZero.pos N) dvd_rfl hW 2
      f.toCuspForm)).coeff 1‖ = 1 := by
  obtain ⟨γ,hγ,rfl⟩ := IsAtkinLehnerMatrix.exists_mem_Gamma0_eq_mul_left
    (NeZero.ne N) dvd_rfl isAtkinLehnerMatrix_fricke hW
  have h := atkinLehnerOperatorGamma1Cusp_mul_left_of_mem_cuspFormCharSpace
    (NeZero.pos N) dvd_rfl isAtkinLehnerMatrix_fricke hγ f.mem_charSpace
  rw [atkinLehnerOperatorGamma1Cusp_fricke] at h
  have hf : frickeOperatorCusp 2 f.toCuspForm = f.frickePseudoEigenvalue • f.conj.toCuspForm := by
    simpa [normalizedFrickeOperatorCusp_def, atkinLehnerNormalizer] using
      f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul
  let ℓ := CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map N) 2 1
  let d := (Gamma0Map N).toHomUnits ⟨γ, hγ⟩
  let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom f.χ
  have hχ : χ.toUnitHom = f.χ := MulChar.equivToUnitHom.apply_symm_apply _
  have hn : ‖(f.χ d : ℂ)‖ = 1 := by
    rw [← hχ, MulChar.coe_toUnitHom, χ.unit_norm_eq_one]
  change ‖ℓ (atkinLehnerOperatorGamma1Cusp (NeZero.pos N) dvd_rfl hW 2 f.toCuspForm)‖ = 1
  rw [h, hf, map_smul, map_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, hn,
    f.norm_frickePseudoEigenvalue, show ℓ f.conj.toCuspForm = 1 from f.conj.qExpansion_coeff_one]
  simp

/-- The factor on the complementary exact divisor. -/
def complementCharacter (f : Newform N 2) (hQ : Q ∥ N) :
    DirichletCharacter ℂ (N / Q) :=
  MulChar.ofUnitHom ((f.χ.comp hQ.unitsEquivProd.symm.toMonoidHom).comp
    (MonoidHom.inr (ZMod Q)ˣ (ZMod (N / Q))ˣ))

omit [NeZero m] in
private theorem complementCharacter_apply (f : Newform N 2) (hQ : Q ∥ N)
    (hs : N / Q ∣ m) (d : (ZMod N)ˣ) (u : (ZMod m)ˣ)
    (hd : ZMod.unitsMap hQ.dvd d = 1)
    (he : ZMod.unitsMap (Nat.div_dvd_of_dvd hQ.dvd) d = ZMod.unitsMap hs u) :
    (f.χ d : ℂ) = DirichletCharacter.changeLevel hs (complementCharacter f hQ) u := by
  have hcomp : (complementCharacter f hQ).toUnitHom =
      ((f.χ.comp hQ.unitsEquivProd.symm.toMonoidHom).comp
        (MonoidHom.inr (ZMod Q)ˣ (ZMod (N / Q))ˣ)) :=
    MulChar.equivToUnitHom.apply_symm_apply _
  rw [← MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_toUnitHom, hcomp,
    MonoidHom.comp_apply, ← he]
  conv_lhs => rw [hQ.eq_mul_comp_unitsMap f.χ, MonoidHom.mul_apply, MonoidHom.comp_apply, hd,
    map_one, one_mul, MonoidHom.comp_apply]

omit [NeZero m] in
private theorem compare_atkinLehner (f : Newform N 2) (hQ : Q ∥ N)
    (hs : N / Q ∣ m) (hN : N ∣ Q * m) {b₀ c₀ : ℤ}
    (h₀ : (Q : ℤ) * 1 * b₀ - m * c₀ = 1)
    {a b c : ℤ} (hab : (Q : ℤ) * a * b - m * c = 1)
    (u : (ZMod m)ˣ) (hu : (a : ZMod m) = u) :
    atkinLehnerOperatorGamma1Cusp hQ.pos hQ.dvd (atkinLehner_twistTranslation hN hab) 2
        f.toCuspForm =
      DirichletCharacter.changeLevel hs (complementCharacter f hQ) (↑(u⁻¹) : ZMod m) •
        atkinLehnerOperatorGamma1Cusp hQ.pos hQ.dvd (atkinLehner_twistTranslation hN h₀) 2
          f.toCuspForm := by
  obtain ⟨γ,hγ,hM⟩ := IsAtkinLehnerMatrix.exists_mem_Gamma0_eq_mul_left hQ.ne_zero hQ.dvd
    (atkinLehner_twistTranslation hN h₀) (atkinLehner_twistTranslation hN hab)
  have hd : γ 1 1 = (Q : ℤ) * b - m * c₀ := by
    have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hM
    have hd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) hM
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hc hd
    have hc' : (m : ℤ) = γ 1 0 + γ 1 1 * m := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hQ.ne_zero : (Q : ℤ) ≠ 0)
      linear_combination hc
    linear_combination c₀ * hc' - hd - γ 1 1 * h₀
  let d := (Gamma0Map N).toHomUnits ⟨γ,hγ⟩
  have hdval : (d : ZMod N) = ((γ 1 1 : ℤ) : ZMod N) := rfl
  have hdQ : ZMod.unitsMap hQ.dvd d = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_val, hdval, ZMod.cast_intCast hQ.dvd, hd,
      show (Q : ℤ) * b - m * c₀ = 1 + Q * (b - b₀) by linear_combination h₀]
    simp
  have hds : ZMod.unitsMap (Nat.div_dvd_of_dvd hQ.dvd) d = ZMod.unitsMap hs (u⁻¹) := by
    have he : (↑((Q : ℤ) * b - m * c₀) : ZMod m) = ↑(u⁻¹) := by
      symm
      apply Units.inv_eq_of_mul_eq_one_left
      rw [← hu]
      have h := congrArg (fun x : ℤ ↦ (x : ZMod m)) hab
      push_cast at h ⊢
      simp only [ZMod.natCast_self, zero_mul, sub_zero] at h ⊢
      linear_combination h
    apply Units.ext
    rw [ZMod.unitsMap_val, ZMod.unitsMap_val, hdval, ← he, ZMod.cast_intCast hs,
      ZMod.cast_intCast (Nat.div_dvd_of_dvd hQ.dvd), hd]
  rw [← complementCharacter_apply f hQ hs d _ hdQ hds]
  have hw := atkinLehnerOperatorGamma1Cusp_mul_left_of_mem_cuspFormCharSpace hQ.pos hQ.dvd
    (atkinLehner_twistTranslation hN h₀) hγ f.mem_charSpace
  have cmp {A B : Matrix (Fin 2) (Fin 2) ℤ} (ha : IsAtkinLehnerMatrix N Q A)
      (hb : IsAtkinLehnerMatrix N Q B) (e : A = B) :
      atkinLehnerOperatorGamma1Cusp hQ.pos hQ.dvd ha 2 f.toCuspForm =
        atkinLehnerOperatorGamma1Cusp hQ.pos hQ.dvd hb 2 f.toCuspForm := by
    subst B
    rfl
  exact (cmp _ _ hM).trans hw

/-- Translation by the standard representative of a unit divided by the modulus. -/
def unitShift (u : (ZMod m)ˣ) : GL (Fin 2) ℝ :=
  upperRightHom (((u : ZMod m).val : ℝ) / m)

/-- The translated summands in a primitive twist after slashing by the full Fricke matrix.
The common partial Atkin–Lehner transform has a nonzero first coefficient. -/
theorem exists_fricke_translations [NeZero Q] (f : Newform N 2) (hQ : Q ∥ N)
    (hQm : Q.Coprime m) (hs : N / Q ∣ m) (hN : N ∣ Q * m) :
    ∃ (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) (v : (ZMod m)ˣ),
      (qExpansion 1 g).coeff 1 ≠ 0 ∧
      (Q = N → ‖(qExpansion 1 g).coeff 1‖ = 1) ∧
      ∀ u : (ZMod m)ˣ,
        ((⇑f.toCuspForm ∣[(2 : ℤ)] unitShift u) ∣[(2 : ℤ)] frickeGL ℝ (Q * m * m)) =
          DirichletCharacter.changeLevel hs (complementCharacter f hQ) (↑(u⁻¹) : ZMod m) •
            (⇑g ∣[(2 : ℤ)] unitShift (v * u⁻¹)) := by
  obtain ⟨b₀,d₀,hb₀⟩ := hQm.isCoprime
  have h₀ : (Q : ℤ) * 1 * b₀ - m * (-d₀) = 1 := by linear_combination hb₀
  let w := atkinLehner_twistTranslation hN h₀
  let t := ZMod.unitOfCoprime Q hQm
  let v : (ZMod m)ˣ := (-1) * t⁻¹
  refine ⟨atkinLehnerOperatorGamma1Cusp hQ.pos hQ.dvd w 2 f.toCuspForm, v,
    f.qExpansion_coeff_one_atkinLehnerOperatorGamma1Cusp_ne_zero hQ.pos hQ.dvd w, ?_, ?_⟩
  · intro he
    subst Q
    exact full_atkinLehner_norm f _
  intro u
  let a : ℤ := (u : ZMod m).val
  let b : ℤ := -((v * u⁻¹ : (ZMod m)ˣ) : ZMod m).val
  have hcast : (↑((Q : ℤ) * a * b - 1) : ZMod m) = 0 := by
    push_cast
    have hprod : t * u * -(v * u⁻¹) = 1 := by simp [v, mul_comm, mul_left_comm, mul_assoc]
    have hprod' := congrArg (fun x : (ZMod m)ˣ ↦ (x : ZMod m)) hprod
    simpa [a, b, t, ← sub_eq_zero] using hprod'
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  have hab : (Q : ℤ) * a * b - m * c = 1 := by linarith
  have hu : (a : ZMod m) = u := by simp [a]
  have hw := congrArg DFunLike.coe (compare_atkinLehner f hQ hs hN h₀ hab u hu)
  rw [coe_atkinLehnerOperatorGamma1Cusp, FunLike.coe_smul] at hw
  rw [show unitShift u = upperRightHom ((a : ℝ) / m) by simp [unitShift, a],
    ← SlashAction.slash_mul, translation_mul_fricke hN hab, SlashAction.slash_mul,
    ModularForm.slash_scalar]
  simp only [sub_self, zpow_zero, one_smul, SlashAction.slash_mul, hw]
  rw [ModularForm.smul_slash_of_det_pos]
  · simp [b, unitShift]
  · simp

#print axioms exists_fricke_translations

end
end Paper60.OggPort.Conductor
