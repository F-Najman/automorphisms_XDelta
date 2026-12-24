import CheckArithmeticCuspsRational
import CheckFrickeCyclotomicDescent

/-! # Remark 9.3: rationality for the marked (twisted) rational structure — PARTIAL

The marked model `Arithmetic.RationalCurve 37 Δ κ` (companions/moduli) has as function field over `ℚ`
the twisted invariants `twistedInvariants 37 Δ κ ⊆ F_Δ = xHFunctionFieldBar 37 Δ`, i.e. the elements
fixed by the twisted Galois action `cyclotomicDiamondGalois 37 Δ κ s = D(χ(s)) ∘ c_s`
(`MarkedField.twistedInvariants`). The cusp classes of `Cusps37.rationalDifference` are fixed by the
plain coefficient action `c_s` (Fricke labelling of the Fourier model).

Here: the Fricke intertwiner `w` of `exists_fricke_intertwines_cyclotomicDiamondGalois`
(`w ∘ c_s = tw_s ∘ w`, `w` the slash action of `(0 -1; 37 0)` on `q`-expansions) carries
`(0ᵢ) - (0ⱼ)` to a class of order `21` fixed by every twisted `tw_s`, i.e. a class rational for the
marked rational structure, given by the difference of the two places `w • zeroPlace x`, `w • zeroPlace y`.

NOT proved: that `w • zeroPlace x` is the place of the marked model at the analytic cusp `x` itself
(this needs the comparison of `w` on places with the analytic Fricke involution), and any statement on
the `Pic⁰` of the scheme `R.model` (only the fixed-point formulation inside `Pic⁰(F_Δ)` is used).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.RMRemark93Marked

open AlgebraicCurve ModularCurve Paper60.OggPort Paper60.OggHecke
open scoped MatrixGroups

noncomputable section

local notation "Qb" => AlgebraicClosure ℚ
local notation "Fa" => xHFunctionFieldBar 37 delta37

/-- Semilinear automorphisms with the same action on the field are equal. -/
theorem semilinear_ext {K F : Type*} [Field K] [Field F] [Algebra K F] (g h : SemilinearAut K F)
    (H : ∀ x : F, g • x = h • x) : g = h := by
  have h1 : (g : RingAut F × RingAut K).1 = (h : RingAut F × RingAut K).1 := by
    ext x
    have := H x
    rw [SemilinearAut.smul_def, SemilinearAut.smul_def] at this
    exact this
  apply Subtype.ext
  refine Prod.ext h1 ?_
  ext a
  apply (algebraMap K F).injective
  rw [← g.2 a, ← h.2 a, h1]

/-- The Fricke matrix `(0 -1; 37 0)`. -/
def W37 : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℝ), -1; (37 : ℕ), 0] (by
    rw [Matrix.det_fin_two_of]; norm_num)

theorem coe_W37 : (W37 : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; ((37 : ℕ) : ℝ), 0] := rfl

variable (κ : CyclotomicField 37 ℚ →ₐ[ℚ] Qb) (ι : Qb →ₐ[ℚ] ℂ)

/-- **Remark 9.3, marked rational structure (partial).** For distinct `x, y` in the zero fibre there is
a `ℚ̄`-automorphism `w` of `F_Δ` (the Fricke slash action, characterized on quotients of modular
forms) intertwining coefficient Galois with the twisted Galois action of the marked model, such that
`w • ((0ᵢ) - (0ⱼ))` is a difference of two places, fixed by every twisted `cyclotomicDiamondGalois s`,
and has order `21`. -/
theorem marked_rational (x y : Cusps37.ZeroFibre) (hne : x ≠ y) :
    ∃ w : Fa ≃ₐ[Qb] Fa,
      (∀ (s : Qb ≃ₐ[ℚ] Qb) (f : Fa),
        w (arithmeticGalois (xHFunctionField 37 delta37) s • f) =
          cyclotomicDiamondGalois 37 delta37 κ s • w f) ∧
      let T : JH 37 delta37 :=
        SemilinearAut.ofAlgAut w • (Cusps37.rationalDifference ι x y : JH 37 delta37)
      T = Pic0.mk (arithmeticDifference 37 delta37
          (SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι x)
          (SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι y)) ∧
      (∀ s : Qb ≃ₐ[ℚ] Qb, cyclotomicDiamondGalois 37 delta37 κ s • T = T) ∧
      (∀ s : Qb ≃ₐ[ℚ] Qb, cyclotomicDiamondGalois 37 delta37 κ s •
          (SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι x) =
        SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι x) ∧
      addOrderOf T = 21 := by
  obtain ⟨w, -, hw⟩ := exists_fricke_intertwines_cyclotomicDiamondGalois 37 delta37 κ ι W37 coe_W37
  -- the semilinear identity `tw_s * w = w * c_s`
  have hsl (s : Qb ≃ₐ[ℚ] Qb) :
      cyclotomicDiamondGalois 37 delta37 κ s * SemilinearAut.ofAlgAut w =
        SemilinearAut.ofAlgAut w * arithmeticGalois (xHFunctionField 37 delta37) s := by
    apply semilinear_ext
    intro f
    rw [mul_smul, mul_smul]
    change cyclotomicDiamondGalois 37 delta37 κ s • w f =
      w (arithmeticGalois (xHFunctionField 37 delta37) s • f)
    exact (hw s f).symm
  refine ⟨w, hw, ?_⟩
  intro T
  refine ⟨?_, ?_, ?_, ?_⟩
  · change SemilinearAut.ofAlgAut w • Pic0.mk (arithmeticDifference 37 delta37 _ _) = _
    rw [SemilinearAut.pic0_smul_mk]
    apply congrArg Pic0.mk
    apply Subtype.ext
    rw [SemilinearAut.coe_degZeroSMulHom]
    change SemilinearAut.ofAlgAut w •
        (Finsupp.single (Cusps37.zeroPlace ι x) (1 : ℤ) - Finsupp.single (Cusps37.zeroPlace ι y) 1) = _
    rw [smul_sub, SemilinearAut.smul_single, SemilinearAut.smul_single]
    rfl
  · intro s
    change cyclotomicDiamondGalois 37 delta37 κ s •
        (SemilinearAut.ofAlgAut w • (Cusps37.rationalDifference ι x y : JH 37 delta37)) = _
    rw [← mul_smul, hsl, mul_smul]
    congr 1
    exact (Cusps37.rationalDifference ι x y).2 s
  · intro s
    rw [← mul_smul, hsl, mul_smul, Cusps37.zeroPlace_fixed]
  · change addOrderOf (DistribMulAction.toAddAut _ (JH 37 delta37) (SemilinearAut.ofAlgAut w)
      (Cusps37.rationalDifference ι x y : JH 37 delta37)) = 21
    rw [AddEquiv.addOrderOf_eq]
    exact (AddSubgroup.addOrderOf_coe _).trans (Cusps37.remark93_rational ι x y hne)

end

end Paper60.RMRemark93Marked

#print axioms Paper60.RMRemark93Marked.marked_rational
