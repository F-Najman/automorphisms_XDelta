import CheckOldformDegeneracyGeometry
import Theorems.Thm_ModularCurve_exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar
import Theorems.Thm_ModularCurve_coe_diamondAutHBar_eq_diamondAutBar_of_coe_eq
import Theorems.Thm_AlgebraicCurve_Divisor_ofAlgAut_smul_correspondence_eq_correspondence_ofAlgAut_smul_of_comp_eq_comp
import Theorems.Thm_ModularCurve_JOne_pushforwardAlongHom_x1LevelInclBar_pullbackAlongHom_x1LevelSubstBar_eq_finrankAlong_smul_heckeOperatorOneBar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (N q : ℕ) [NeZero N] [NeZero q] [Fact q.Prime]

local notation "F" => x1FunctionFieldBar N
local notation "R" => laurentBaseChange ℚbar (x1x0FunctionFieldC ℚ N (N * q))
local notation "α" => heckeAlphaOneBar ℚbar N q
local notation "β" => heckeBetaOneBar ℚbar N q

private theorem exists_intermediateFieldEquiv_coe {L E : Type} [Field L] [Field E] [Algebra L E]
    {S T : IntermediateField L E} (h : S = T) : ∃ e : S ≃ₐ[L] T, ∀ x : S, (e x : E) = x :=
  ⟨IntermediateField.equivOfEq h, fun _ => rfl⟩

private theorem transportRoofSwap {L F₀ F₁ R₀ R₁ : Type} [Field L]
    [Field F₀] [Field F₁] [Field R₀] [Field R₁] [Algebra L F₀] [Algebra L F₁] [Algebra L R₀] [Algebra L R₁]
    (eF : F₀ ≃ₐ[L] F₁) (eR : R₀ ≃ₐ[L] R₁)
    (a b : F₀ →ₐ[L] R₀) (a' b' : F₁ →ₐ[L] R₁) (d : F₀ ≃ₐ[L] F₀) (d' : F₁ ≃ₐ[L] F₁)
    (w : R₀ ≃ₐ[L] R₀) (hαsq : ∀ x, eR (a x) = a' (eF x)) (hβsq : ∀ x, eR (b x) = b' (eF x))
    (hδsq : ∀ x, eF (d x) = d' (eF x)) (hwα : ∀ x, w (a x) = b x)
    (hwβ : ∀ x, w (b x) = a (d x)) :
    ∃ w' : R₁ ≃ₐ[L] R₁, (∀ x, w' (a' x) = b' x) ∧ (∀ x, w' (b' x) = a' (d' x)) := by
  refine ⟨(eR.symm.trans w).trans eR, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := eF.surjective x
    change eR (w (eR.symm (a' (eF y)))) = b' (eF y)
    rw [← hαsq, AlgEquiv.symm_apply_apply, hwα, hβsq]
  · intro x
    obtain ⟨y, rfl⟩ := eF.surjective x
    change eR (w (eR.symm (b' (eF y)))) = a' (d' (eF y))
    rw [← hβsq, AlgEquiv.symm_apply_apply, hwβ, hαsq, hδsq]

/-- At a good prime the Atkin–Lehner map swaps the two maps from the `Γ₁`
Hecke roof, with the native diamond on the second swap. -/
theorem exists_oneHeckeRoof_swap (hqN : ¬ q ∣ N) :
    ∃ w : R ≃ₐ[ℚbar] R,
      (∀ x : F, w (α x) = β x) ∧
      (∀ x : F, w (β x) = α (diamondAutBar N q x)) := by
  let H : Subgroup (ZMod N)ˣ := ⊥
  have hF : xHFunctionFieldBar N H = F :=
    congrArg (laurentBaseChange ℚbar) (xHFunctionFieldC_bot ℚ N)
  have hR : laurentBaseChange ℚbar (xHTopFunctionFieldC ℚ N H (N * q)) = R :=
    congrArg (fun Γ => laurentBaseChange ℚbar
      (qExpFunctionFieldC ℚ (Γ ⊓ CongruenceSubgroup.Gamma0 (N * q)))) (GammaH_bot N)
  obtain ⟨eF, heF⟩ := exists_intermediateFieldEquiv_coe hF
  obtain ⟨eR, heR⟩ := exists_intermediateFieldEquiv_coe hR
  have hβ := ((heckeDiamondInputsAll N).1 (Subtype.mk q (Fact.out : q.Prime))).1
  have hβH := ((heckeDiamondInputsHAll N H).heckeInputsHAlong q Fact.out).betaHDefined
  have hαsq (x : xHFunctionFieldBar N H) :
      eR (heckeAlphaHBar ℚbar N H q x) = α (eF x) := by
    apply Subtype.ext
    rw [heR, coe_heckeAlphaHBar, coe_heckeAlphaOneBar, heF]
  have hβsq (x : xHFunctionFieldBar N H) :
      eR (heckeBetaHBar ℚbar N H q x) = β (eF x) := by
    apply Subtype.ext
    rw [heR, coe_heckeBetaHBar N H q hβH, coe_heckeBetaOneBar N q hβ, heF]
  have hd := (Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mpr hqN
  have hδsq (x : xHFunctionFieldBar N H) :
      eF (diamondAutHBar N H (ZMod.unitOfCoprime q hd) x) = diamondAutBar N q (eF x) :=
    coe_diamondAutHBar_eq_diamondAutBar_of_coe_eq N H (heckeDiamondInputsAll N)
      eF.toAlgHom heF q hd x
  obtain ⟨w, hwα, hwβ⟩ :=
    exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar N H hqN (heckeDiamondInputsHAll N H)
  exact transportRoofSwap eF eR _ _ α β _ _ w hαsq hβsq hδsq hwα hwβ

local notation "J" => x1x0LevelInclBar ℚbar q (dvd_refl (N * q))
local notation "a" => x1LevelInclBar ℚbar (dvd_mul_right N q)
local notation "b" => x1LevelSubstBar ℚbar q (dvd_refl (N * q))

omit [Fact q.Prime] in
private theorem levelDegeneracyMixed_divisor (φ ψ : F →ₐ[ℚbar] R)
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hf : ((J).comp φ).toRingHom.IsIntegral) (hg : ((J).comp ψ).toRingHom.IsIntegral)
    [HasPrincipalDivisors ℚbar R] [HasPrincipalDivisors ℚbar (x1FunctionFieldBar (N * q))]
    (D : Divisor ℚbar F) :
    Divisor.pushforwardAlong ((J).comp ψ) hg (Divisor.pullbackAlong ((J).comp φ) hf D) =
      (finrankAlong ℚbar J : ℤ) • Divisor.correspondence φ ψ hφ hψ D := by
  have hj := isIntegral_x1x0LevelInclBar ℚbar q (dvd_refl (N * q))
  have hjfin := finiteAlong_x1x0LevelInclBar ℚbar q (dvd_refl (N * q))
  have hjsep := separableAlong_of_charZero J hj
  open P2MW.S_ModularCurve_JOne_pushforwardAlongHom_x1LevelInclBar_pullbackAlongHom_x1LevelSubstBar_eq_finrankAlong_smul_heckeOperatorOneBar.X1Trio in
  rw [← Divisor.pullbackAlong_pullbackAlong φ J hφ hj hf,
    ← Divisor.pushforwardAlong_pushforwardAlong ψ J hψ hj hg,
    pushforwardAlong_pullbackAlong_eq_finrankAlong_smul J hj hjfin hjsep,
    map_zsmul, Divisor.correspondence_apply]

/-- The two mixed compositions of the prime-level Jacobian pullbacks and
pushforwards differ by the native diamond. The proof uses the Hecke roof. -/
theorem onePrimeDegeneracy_reverse (hqN : ¬ q ∣ N)
    [HasPrincipalDivisors ℚbar (x1FunctionFieldBar (N * q))]
    (ha : (a).toRingHom.IsIntegral) (hb : (b).toRingHom.IsIntegral)
    (hFIa : FundamentalIdentityAlong ℚbar a ha) (hFIb : FundamentalIdentityAlong ℚbar b hb)
    (hfina : FiniteAlong ℚbar a) (hfinb : FiniteAlong ℚbar b)
    (hNa : NormFormulaAlong ℚbar a hfina) (hNb : NormFormulaAlong ℚbar b hfinb)
    (x : JOne N) :
    diamondOneBar N q (Pic0.pushforwardAlongHom b hb hfinb hNb (Pic0.pullbackAlongHom a ha hFIa x)) =
      Pic0.pushforwardAlongHom a ha hfina hNa (Pic0.pullbackAlongHom b hb hFIb x) := by
  obtain ⟨_, hα, hβ, hP, -⟩ := (heckeDiamondInputsAll N).1 (Subtype.mk q (Fact.out : q.Prime))
  have := hP
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackInputs.X1DPIInputs in
  have := hasPrincipalDivisors_top N
  have ea : a = (J).comp α := by
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    rw [coe_x1LevelInclBar, AlgHom.comp_apply, coe_x1x0LevelInclBar, coe_heckeAlphaOneBar]
  have hab (φ ψ : F →ₐ[ℚbar] R) {s t : F →ₐ[ℚbar] x1FunctionFieldBar (N * q)}
      (es : s = (J).comp φ) (et : t = (J).comp ψ)
      (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
      (hs : s.toRingHom.IsIntegral) (ht : t.toRingHom.IsIntegral) (D : Divisor ℚbar F) :
      Divisor.pushforwardAlong t ht (Divisor.pullbackAlong s hs D) =
        (finrankAlong ℚbar J : ℤ) • Divisor.correspondence φ ψ hφ hψ D := by
    subst s t
    exact levelDegeneracyMixed_divisor N q φ ψ hφ hψ hs ht D
  obtain ⟨w, hwα, hwβ⟩ := exists_oneHeckeRoof_swap N q hqN
  let δ := diamondAutBar N q
  have hw₁ : w.toAlgHom.comp β = (α).comp δ.toAlgHom := AlgHom.ext hwβ
  have hw₂ : w.toAlgHom.comp α = (β).comp (1 : F ≃ₐ[ℚbar] F).toAlgHom := AlgHom.ext hwα
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [Pic0.pullbackAlongHom_mk, Pic0.pushforwardAlongHom_mk, diamondOneBar_apply, SemilinearAut.pic0_smul_mk,
    Pic0.pullbackAlongHom_mk, Pic0.pushforwardAlongHom_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  simp only [SemilinearAut.coe_degZeroSMulHom, Pic0.coe_pushforwardAlongDegZero,
    Pic0.coe_pullbackAlongDegZeroHom]
  rw [hab α β (s := a) (t := b) ea rfl hα hβ ha hb,
    hab β α (s := b) (t := a) rfl ea hβ hα hb ha]
  have hDiv : SemilinearAut.ofAlgAut δ • Divisor.correspondence α β hα hβ D =
      Divisor.correspondence β α hβ hα D := by
    simpa only [map_one, one_smul] using
      Divisor.ofAlgAut_smul_correspondence_eq_correspondence_ofAlgAut_smul_of_comp_eq_comp
        α β hα hβ w δ 1 hw₁ hw₂ (D : Divisor ℚbar F)
  change (DistribSMul.toAddMonoidHom (Divisor ℚbar F) (SemilinearAut.ofAlgAut δ))
    ((finrankAlong ℚbar J : ℤ) • Divisor.correspondence α β hα hβ D) = _
  rw [map_zsmul]
  exact congrArg ((finrankAlong ℚbar J : ℤ) • ·) hDiv

#print axioms exists_oneHeckeRoof_swap
#print axioms onePrimeDegeneracy_reverse

end
end Paper60.OggPort
