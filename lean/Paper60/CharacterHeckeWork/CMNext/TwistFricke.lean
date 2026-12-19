import TauCeti.NumberTheory.ModularForms.AtkinLehner.Sign
import TauCeti.NumberTheory.ModularForms.Twist.Basic

/-!
# The Fricke action on coefficientwise quadratic twists

When `Q ∥ N`, `Q` is coprime to the twisting modulus `m`, and `N ∣ Q*m`,
a coefficientwise quadratic twist of a trivial-nebentypus weight-two newform
has a Fricke sign at level `Q*m²`. The calculation takes place before passing
to the primitive associate of the twist.
-/

namespace Paper60.CharacterHeckeWork.CMNext

open TauCeti HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane Matrix.GeneralLinearGroup
open scoped ZMod ModularForm MatrixGroups TauCeti.ExactDivisor BigOperators

noncomputable section

abbrev twistLevel (Q m : ℕ) := Q * m * m

private theorem atkinLehner_twistTranslation {Q m N : ℕ} (hN : N ∣ Q * m)
    {a b c : ℤ} (hab : (Q : ℤ) * a * b - m * c = 1) :
    IsAtkinLehnerMatrix N Q !![(Q : ℤ) * a, c; (Q : ℤ) * m, (Q : ℤ) * b] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simpa only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_mul] using
      (show (N : ℤ) ∣ ((Q * m : ℕ) : ℤ) by exact_mod_cast hN)
  · simp
  · rw [Matrix.det_fin_two_of]
    linear_combination (Q : ℤ) * hab

private theorem translation_mul_fricke {Q m N : ℕ} [NeZero Q] [NeZero m]
    (hN : N ∣ Q * m) {a b c : ℤ} (hab : (Q : ℤ) * a * b - m * c = 1) :
    upperRightHom ((a : ℝ) / m) * frickeGL ℝ (twistLevel Q m) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (m : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne m))) *
      (atkinLehnerGL (NeZero.pos Q) (atkinLehner_twistTranslation hN hab) *
        upperRightHom (-(b : ℝ) / m)) := by
  letI : NeZero (twistLevel Q m) := ⟨mul_ne_zero (mul_ne_zero (NeZero.ne Q) (NeZero.ne m)) (NeZero.ne m)⟩
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hr : (Q : ℝ) * a * b - m * c = 1 := by exact_mod_cast hab
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.natCast_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      twistLevel, Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp <;> first | (simp; done) | (ring; done) | linear_combination hr

private theorem slash_atkinLehner_eq_sign {Q N : ℕ} [NeZero N] (f : Newform N 2)
    (hχ : f.χ = 1) (hQ : Q ∥ N) {W : Matrix (Fin 2) (Fin 2) ℤ}
    (hW : IsAtkinLehnerMatrix N Q W) :
    ⇑f.toCuspForm ∣[(2 : ℤ)] atkinLehnerGL hQ.pos hW = f.atkinLehnerSign hχ hQ • ⇑f.toCuspForm := by
  have h := congrArg DFunLike.coe
    (f.normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul hχ hQ)
  rw [hQ.coe_normalizedAtkinLehnerOperatorCusp, FunLike.coe_smul, f.coe_toCuspFormGamma0 hχ] at h
  have hsame := congrArg DFunLike.coe
    (hQ.atkinLehnerOperatorCusp_eq hW (f.toCuspFormGamma0 hχ))
  rw [hQ.atkinLehnerOperatorCusp_eq (isAtkinLehnerMatrix_atkinLehnerMatrix hQ),
    coe_atkinLehnerOperatorCusp, coe_atkinLehnerOperatorCusp, f.coe_toCuspFormGamma0 hχ] at hsame
  simpa [atkinLehnerNormalizer, hsame] using h

private theorem slash_translation_slash_fricke {Q m N : ℕ} [NeZero Q] [NeZero m] [NeZero N]
    (f : Newform N 2) (hχ : f.χ = 1) (hQ : Q ∥ N) (hN : N ∣ Q * m)
    {a b c : ℤ} (hab : (Q : ℤ) * a * b - m * c = 1) :
    ((⇑f.toCuspForm ∣[(2 : ℤ)] upperRightHom ((a : ℝ) / m)) ∣[(2 : ℤ)]
      frickeGL ℝ (twistLevel Q m)) = f.atkinLehnerSign hχ hQ •
      (⇑f.toCuspForm ∣[(2 : ℤ)] upperRightHom (-(b : ℝ) / m)) := by
  letI : NeZero (twistLevel Q m) := ⟨mul_ne_zero (mul_ne_zero (NeZero.ne Q) (NeZero.ne m)) (NeZero.ne m)⟩
  rw [← SlashAction.slash_mul, translation_mul_fricke hN hab, SlashAction.slash_mul,
    ModularForm.slash_scalar]
  simp only [sub_self, zpow_zero, one_smul, SlashAction.slash_mul, slash_atkinLehner_eq_sign f hχ hQ]
  rw [ModularForm.smul_slash_of_det_pos]
  simp

private theorem coe_twist_eq_sum_translations {N Q m : ℕ} [NeZero N] [NeZero m]
    (f : Newform N 2) (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive)
    (hψsq : ψ ^ 2 = 1) (hN : N ∣ Q * m) :
    let hNm : N * m ∣ twistLevel Q m := Nat.mul_dvd_mul_right hN m
    let hmm : m * m ∣ twistLevel Q m := ⟨Q, by simp [twistLevel]; ring⟩
    ⇑(CuspForm.twist ψ hNm hmm f.toCuspForm) =
      ((m : ℂ)⁻¹ * (ψ (-1) * gaussSum ψ ZMod.stdAddChar)) •
        ∑ u : (ZMod m)ˣ, ψ u • (⇑f.toCuspForm ∣[(2 : ℤ)]
          upperRightHom ((((u : ZMod m).val : ℕ) : ℝ) / m)) := by
  have hinv : ψ⁻¹ = ψ := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hψsq)
  have hF (a : ZMod m) : 𝓕 ψ a = (ψ (-1) * gaussSum ψ ZMod.stdAddChar) * ψ a := by
    rw [hψ.fourierTransform_eq_inv_mul_gaussSum, hinv, ← neg_one_mul, map_mul]
    ring
  ext τ
  simp only [CuspForm.twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ModularForm.slash_upperRightHom_apply]
  simp_rw [hF, mul_assoc]
  simp_rw [← Finset.mul_sum]
  rw [ψ.sum_mul_eq_sum_units]

/-- At the level `Q*m²`, the coefficientwise twist is an eigenfunction of the weight-two
Fricke operator, with eigenvalue of absolute value one. -/
theorem exists_frickeOperatorCusp_twist_eq_smul {N Q m : ℕ} [NeZero N] [NeZero m]
    (f : Newform N 2) (hχ : f.χ = 1) (hQ : Q ∥ N) (hQm : Q.Coprime m)
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsPrimitive) (hψsq : ψ ^ 2 = 1) (hN : N ∣ Q * m) :
    haveI : NeZero Q := ⟨hQ.pos.ne'⟩
    let hNm : N * m ∣ twistLevel Q m := Nat.mul_dvd_mul_right hN m
    let hmm : m * m ∣ twistLevel Q m := ⟨Q, by simp [twistLevel]; ring⟩
    let F := CuspForm.twist ψ hNm hmm f.toCuspForm
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ frickeOperatorCusp 2 F = ε • F := by
  letI : NeZero Q := ⟨hQ.pos.ne'⟩
  let q := ZMod.unitOfCoprime Q hQm
  let r : (ZMod m)ˣ := (-1) * q⁻¹
  let e : (ZMod m)ˣ ≃ (ZMod m)ˣ := (Equiv.inv _).trans (Equiv.mulLeft r)
  let tr (u : (ZMod m)ˣ) := upperRightHom (((u : ZMod m).val : ℝ) / m)
  let A (u : (ZMod m)ˣ) := ⇑f.toCuspForm ∣[(2 : ℤ)] tr u
  let w := frickeGL ℝ (twistLevel Q m)
  let ε := f.atkinLehnerSign hχ hQ * ψ (r : ZMod m)
  have hψunit (u : (ZMod m)ˣ) : ψ (u : ZMod m) ^ 2 = 1 := by
    have hu := DFunLike.congr_fun hψsq (u : ZMod m)
    rwa [MulChar.pow_apply_coe, MulChar.one_apply u.isUnit] at hu
  have hε : ‖ε‖ = 1 := by
    rcases f.atkinLehnerSign_eq_one_or_neg_one hχ hQ with hsgn | hsgn <;>
      rcases (sq_eq_one_iff.mp (hψunit r)) with hψr | hψr <;> simp [ε, hsgn, hψr]
  refine ⟨ε, hε, DFunLike.coe_injective ?_⟩
  rw [coe_frickeOperatorCusp, FunLike.coe_smul, coe_twist_eq_sum_translations f ψ hψ hψsq hN]
  have hsmul (c : ℂ) (G : ℍ → ℂ) : (c • G) ∣[(2 : ℤ)] w = c • (G ∣[(2 : ℤ)] w) :=
    ModularForm.smul_slash_of_det_pos 2 val_det_frickeGL_pos G c
  rw [hsmul, SlashAction.sum_slash, smul_comm ε]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv e _ _ fun u ↦ ?_
  rw [hsmul]
  have heu : e u = r * u⁻¹ := rfl
  have harg : A u ∣[(2 : ℤ)] w = f.atkinLehnerSign hχ hQ • A (e u) := by
    let a : ℤ := (u : ZMod m).val
    let b : ℤ := -((e u : (ZMod m)ˣ) : ZMod m).val
    have hcast : (↑((Q : ℤ) * a * b - 1) : ZMod m) = 0 := by
      push_cast
      have hprod : q * u * -(e u) = 1 := by rw [heu]; simp [r, mul_comm, mul_left_comm, mul_assoc]
      have hprod' := congrArg (fun x : (ZMod m)ˣ ↦ (x : ZMod m)) hprod
      simpa [a, b, q, ← sub_eq_zero] using hprod' 
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    have hab : (Q : ℤ) * a * b - m * c = 1 := by linarith
    simpa [A, tr, w, a, b] using slash_translation_slash_fricke f hχ hQ hN hab
  rw [harg, smul_smul, smul_smul]
  have hχinv : ψ (↑(u⁻¹) : ZMod m) = ψ (u : ZMod m) := by
    have hprod : ψ (u : ZMod m) * ψ (↑(u⁻¹) : ZMod m) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    linear_combination ψ (u : ZMod m) * hprod - ψ (↑(u⁻¹) : ZMod m) * hψunit u
  rw [heu, Units.val_mul, map_mul, hχinv]
  dsimp [ε]
  congr 1
  linear_combination -(f.atkinLehnerSign hχ hQ * ψ (u : ZMod m)) * hψunit r

end
end Paper60.CharacterHeckeWork.CMNext
