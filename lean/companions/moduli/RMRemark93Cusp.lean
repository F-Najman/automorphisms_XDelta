import RMRemark93Marked

/-! # Remark 9.3 on the marked rational structure: reformulation with places (goal (b))

Goal (a) — `w • zeroPlace x` is the place of the analytic cusp `x` — is NOT proved; the missing lemma
is stated in `PROGRESS.md` (Fricke descent: `AnalyticAutDescends 37 Δ₃₇ ι (frickeAut Δ₃₇) w⁻¹`).

What is proved here (`marked_cusp_pair`): for the Fricke intertwiner `w` of
`exists_fricke_intertwines_cyclotomicDiamondGalois` and distinct labels `x ≠ y` of the zero fibre,
the places `P' = w • zeroPlace x`, `Q' = w • zeroPlace y` of the geometric function field `F_Δ` satisfy:

* `P' ≠ Q'`;
* both are poles of `w(j)`, where `j = arithmeticJ` (they are images of poles of `j`; `w(j)` is the
  Fricke transform of `j`, i.e. `j(37τ)` — the identification of its Laurent series is FLT's
  `coe_apply_eq_qExpand_jqModC_of_forall_coeffMap_mul_qExpansion_slash_fricke_eq`, which is not built
  on the path and is not imported);
* both are fixed by every twisted Galois element `cyclotomicDiamondGalois 37 Δ₃₇ κ s`, the action whose
  fixed field `twistedInvariants 37 Δ₃₇ κ` is the function field of `Arithmetic.RationalCurve 37 Δ₃₇ κ`
  (i.e. they are rational places of the marked model);
* `[P' - Q']` is fixed by the twisted action and has order `21`.

Comparison with the manuscript (`(0_i) - (0_1)` on the marked curve): missing only the
identification of `P', Q'` with the cusps `0ᵢ, 0ⱼ` (poles of `j` above the cusp `0` of `X₀(37)`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.RMRemark93Cusp

open AlgebraicCurve ModularCurve Paper60.OggPort Paper60.OggHecke Paper60.RMRemark93Marked
open scoped MatrixGroups

noncomputable section

local notation "Qb" => AlgebraicClosure ℚ
local notation "Fa" => xHFunctionFieldBar 37 delta37

variable (κ : CyclotomicField 37 ℚ →ₐ[ℚ] Qb) (ι : Qb →ₐ[ℚ] ℂ)

/-- The Fricke-labelled places are poles of `j`. -/
theorem zeroPlace_isCusp (x : Cusps37.ZeroFibre) :
    IsArithmeticCusp 37 delta37 (Cusps37.zeroPlace ι x) := by
  obtain ⟨i, hi⟩ := Cusps37.fricke_label x
  exact (isArithmeticCusp_iff 37 delta37 ι _).mpr ⟨_, (Cusps37.zeroPlace_spec ι x).trans hi⟩

/-- The image of a pole of `j` under a field automorphism `w` is a pole of `w j`. -/
theorem not_mem_smul (w : Fa ≃ₐ[Qb] Fa) (v : AlgebraicCurve.Place Qb Fa) (f : Fa)
    (hf : f ∉ v.toValuationSubring) :
    w f ∉ (SemilinearAut.ofAlgAut w • v).toValuationSubring := by
  rw [SemilinearAut.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ← map_inv, SemilinearAut.ofAlgAut_smul]
  change w.symm (w f) ∉ _
  rwa [AlgEquiv.symm_apply_apply]

/-- **Remark 9.3, marked rational structure, reformulated (goal (b)).** -/
theorem marked_cusp_pair (x y : Cusps37.ZeroFibre) (hne : x ≠ y) :
    ∃ w : Fa ≃ₐ[Qb] Fa,
      (∀ (s : Qb ≃ₐ[ℚ] Qb) (f : Fa),
        w (arithmeticGalois (xHFunctionField 37 delta37) s • f) =
          cyclotomicDiamondGalois 37 delta37 κ s • w f) ∧
      ∃ P Q : AlgebraicCurve.Place Qb Fa,
        P = SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι x ∧
        Q = SemilinearAut.ofAlgAut w • Cusps37.zeroPlace ι y ∧
        P ≠ Q ∧
        w (arithmeticJ 37 delta37) ∉ P.toValuationSubring ∧
        w (arithmeticJ 37 delta37) ∉ Q.toValuationSubring ∧
        (∀ s : Qb ≃ₐ[ℚ] Qb, cyclotomicDiamondGalois 37 delta37 κ s • P = P) ∧
        (∀ s : Qb ≃ₐ[ℚ] Qb, cyclotomicDiamondGalois 37 delta37 κ s • Q = Q) ∧
        (∀ s : Qb ≃ₐ[ℚ] Qb, cyclotomicDiamondGalois 37 delta37 κ s •
          (Pic0.mk (arithmeticDifference 37 delta37 P Q) : JH 37 delta37) =
            Pic0.mk (arithmeticDifference 37 delta37 P Q)) ∧
        addOrderOf (Pic0.mk (arithmeticDifference 37 delta37 P Q) : JH 37 delta37) = 21 := by
  obtain ⟨w, hw, hT, hfixT, hfixP, hord⟩ := marked_rational κ ι x y hne
  have hsl (s : Qb ≃ₐ[ℚ] Qb) :
      cyclotomicDiamondGalois 37 delta37 κ s * SemilinearAut.ofAlgAut w =
        SemilinearAut.ofAlgAut w * arithmeticGalois (xHFunctionField 37 delta37) s := by
    apply semilinear_ext
    intro f
    rw [mul_smul, mul_smul]
    change cyclotomicDiamondGalois 37 delta37 κ s • w f =
      w (arithmeticGalois (xHFunctionField 37 delta37) s • f)
    exact (hw s f).symm
  refine ⟨w, hw, _, _, rfl, rfl, ?_, ?_, ?_, hfixP, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun v => (SemilinearAut.ofAlgAut w)⁻¹ • v) h
    simp only [inv_smul_smul] at h'
    exact hne (Cusps37.zeroPlace_injective ι h')
  · exact not_mem_smul w _ _ (zeroPlace_isCusp ι x)
  · exact not_mem_smul w _ _ (zeroPlace_isCusp ι y)
  · intro s
    rw [← mul_smul, hsl, mul_smul, Cusps37.zeroPlace_fixed]
  · intro s
    rw [← hT]
    exact hfixT s
  · rw [← hT]
    exact hord

end

end Paper60.RMRemark93Cusp

#print axioms Paper60.RMRemark93Cusp.zeroPlace_isCusp
#print axioms Paper60.RMRemark93Cusp.marked_cusp_pair
