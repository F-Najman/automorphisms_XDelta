import Theorems.Thm_ModularCurve_exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar
import Theorems.Thm_AlgebraicCurve_Divisor_ofAlgAut_smul_correspondence_eq_correspondence_ofAlgAut_smul_of_comp_eq_comp
import Theorems.Thm_ModularCurve_diamondAutHBar_mul_and_diamondAutHBar_one
import Theorems.Thm_ModularCurve_diamondHBar_mul
import Theorems.Thm_ModularCurve_heckeOperatorHAlong_diamondHBar_comm
import Theorems.Thm_ModularCurve_heckeDiamondInputsHAll
import Theorems.Thm_ModularCurve_frobeniusQuadratic_tateModule_jH
import Theorems.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_laurentBaseChange
import Theorems.Thm_AlgebraicCurve_hasPrincipalDivisors_of_transcendental
import Theorems.Thm_AlgebraicCurve_finiteAlong_of_surjective
import Theorems.Thm_AlgebraicCurve_finiteAlong_comp
import Theorems.Thm_AlgebraicCurve_fundamentalIdentityAlong
import Theorems.Thm_AlgebraicCurve_normFormulaAlong
import Theorems.Thm_AlgebraicCurve_separableAlong_of_charZero

set_option autoImplicit false

namespace Paper60.OggHecke

open AlgebraicCurve ModularCurve

local notation "ℚbar" => AlgebraicClosure ℚ

noncomputable section

variable {M : ℕ} [NeZero M] (H : Subgroup (ZMod M)ˣ) {ℓ : ℕ} [Fact ℓ.Prime]

/-- The arithmetic diamond label of the auxiliary Hecke prime. -/
def primeDiamond (hgood : ¬ ℓ ∣ M) : (ZMod M)ˣ :=
  ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hgood)

/-- The order of projections in the paper’s Hecke correspondence gives the inverse-diamond
normalization on the arithmetic Fourier-field Picard group. -/
def inverseDiamondHecke (hgood : ¬ ℓ ∣ M) : JH M H →+ JH M H :=
  (diamondHBar M H (primeDiamond hgood)⁻¹).comp (heckeOperatorHAlong ℚbar M H ℓ)

private theorem diamond_one (x : JH M H) : diamondHBar M H 1 x = x := by
  rw [diamondHBar_apply, (diamondAutHBar_mul_and_diamondAutHBar_one M H).2, map_one, one_smul]

private theorem diamond_right_inv (d : (ZMod M)ˣ) (x : JH M H) :
    diamondHBar M H d (diamondHBar M H d⁻¹ x) = x := by
  rw [← diamondHBar_mul, mul_inv_cancel, diamond_one]

private theorem diamond_left_inv (d : (ZMod M)ˣ) (x : JH M H) :
    diamondHBar M H d⁻¹ (diamondHBar M H d x) = x := by
  rw [← diamondHBar_mul, inv_mul_cancel, diamond_one]

private theorem hasPrincipalDivisors_base : HasPrincipalDivisors ℚbar (xHFunctionFieldBar M H) := by
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  obtain ⟨x, hx, hfin⟩ := JOneES.exists_transcendental_finiteDimensional_laurentBaseChange
    ℚbar (CohCarrier.GammaH M H) (translation_mem_GammaH M H)
  exact @AlgebraicCurve.hasPrincipalDivisors_of_transcendental ℚbar _ _ _ _ _ x hx hfin

local notation "Ftop" => laurentBaseChange ℚbar (xHTopFunctionFieldC ℚ M H (M * ℓ))
local notation "α" => heckeAlphaHBar ℚbar M H ℓ
local notation "β" => heckeBetaHBar ℚbar M H ℓ

/-- The swapped correspondence on the actual native Jacobian is obtained by composing the native
Hecke endomorphism with the inverse diamond. Both degeneracy maps are the FLT maps. -/
theorem heckePic0HBarTranspose_eq_inverseDiamondHecke (hgood : ¬ ℓ ∣ M)
    (hα : HeckeAlphaHBarIntegral ℚbar M H ℓ) (hβ : HeckeBetaHBarIntegral ℚbar M H ℓ)
    [HasPrincipalDivisors ℚbar Ftop]
    (hFIα : FundamentalIdentityAlong ℚbar α hα)
    (hfinβ : FiniteAlong ℚbar β) (hNβ : NormFormulaAlong ℚbar β hfinβ) :
    heckePic0HBarTranspose hα hβ hFIα hfinβ hNβ = inverseDiamondHecke H hgood := by
  have hin := heckeDiamondInputsHAll M H
  obtain ⟨w, hwα, hwβ⟩ := exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar M H hgood hin
  let d := primeDiamond hgood
  let δ := diamondAutHBar M H d
  let β' : ↥(xHFunctionFieldBar M H) →ₐ[ℚbar] Ftop := β
  let α' : ↥(xHFunctionFieldBar M H) →ₐ[ℚbar] Ftop := α
  have hswap₁ : w.toAlgHom.comp α' =
      β'.comp (AlgHom.id ℚbar ↥(xHFunctionFieldBar M H)) :=
    AlgHom.ext fun x => hwα x
  have hswap₂ : w.toAlgHom.comp β' = α'.comp δ.toAlgHom := AlgHom.ext hwβ
  have := hasPrincipalDivisors_base H
  obtain ⟨h0, _, _, _, hfinα, hFIβ, hNα⟩ :=
    hin.heckeInputsHAlong ℓ Fact.out
  let T := heckeOperatorHAlong ℚbar M H ℓ
  let S := heckePic0HBarTranspose hα hβ hFIα hfinβ hNβ
  have hcomp (x : JH M H) : S (diamondHBar M H d x) = T x := by
    obtain ⟨C, rfl⟩ := Pic0.mk_surjective x
    change heckePic0HBarTranspose hα hβ hFIα hfinβ hNβ (diamondHBar M H d (Pic0.mk C)) =
      heckeOperatorHAlong ℚbar M H ℓ (Pic0.mk C)
    rw [heckeOperatorHAlong_eq h0 hα hβ hFIβ hfinα hNα, diamondHBar_apply, SemilinearAut.pic0_smul_mk]
    change Pic0.mk (Pic0.degZeroCorrespondence α β hα hβ hFIα
        (SemilinearAut.degZeroSMulHom (SemilinearAut.ofAlgAut δ) C)) =
      Pic0.mk (Pic0.degZeroCorrespondence β α hβ hα hFIβ C)
    apply congrArg (Pic0.mk (K := ℚbar) (F := ↥(xHFunctionFieldBar M H)))
    apply Subtype.ext
    change Divisor.correspondence α' β' hα hβ
        (SemilinearAut.ofAlgAut δ • (C : Divisor ℚbar ↥(xHFunctionFieldBar M H))) =
      Divisor.correspondence β' α' hβ hα C
    simpa only [map_one, one_smul] using
      (Divisor.ofAlgAut_smul_correspondence_eq_correspondence_ofAlgAut_smul_of_comp_eq_comp
        β' α' hβ hα w 1 δ hswap₁ hswap₂ C).symm
  ext x
  change S x = diamondHBar M H d⁻¹ (T x)
  calc
    S x = S (diamondHBar M H d (diamondHBar M H d⁻¹ x)) := by rw [diamond_right_inv]
    _ = T (diamondHBar M H d⁻¹ x) := hcomp _
    _ = diamondHBar M H d⁻¹ (T x) := heckeOperatorHAlong_diamondHBar_comm M H ℓ _ x

/-- The good-prime hypotheses suffice to construct the Picard correspondence with the
forgetful projection used for pullback and the scaling projection used for pushforward. -/
theorem exists_heckeTransposeInputs (hgood : ¬ ℓ ∣ M) :
    ∃ (hα : HeckeAlphaHBarIntegral ℚbar M H ℓ) (hβ : HeckeBetaHBarIntegral ℚbar M H ℓ)
      (hP : HasPrincipalDivisors ℚbar Ftop),
      letI := hP
      ∃ (hFIα : FundamentalIdentityAlong ℚbar α hα)
        (hfinβ : FiniteAlong ℚbar β) (hNβ : NormFormulaAlong ℚbar β hfinβ),
        heckePic0HBarTranspose hα hβ hFIα hfinβ hNβ = inverseDiamondHecke H hgood := by
  have hin := heckeDiamondInputsHAll M H
  obtain ⟨_, hα, hβ, hP, hfinα, _, _⟩ := hin.heckeInputsHAlong ℓ Fact.out
  have := hP
  obtain ⟨w, hwα, _⟩ := exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar M H hgood hin
  have heq : w.toAlgHom.comp α = β := AlgHom.ext hwα
  have hwfin := finiteAlong_of_surjective w.toAlgHom w.surjective
  have hfinβ : FiniteAlong ℚbar β := heq ▸ finiteAlong_comp α w.toAlgHom hfinα hwfin
  have hFIα := fundamentalIdentityAlong α hα hfinα (separableAlong_of_charZero α hα)
  have hNβ := normFormulaAlong β hfinβ (separableAlong_of_charZero β hβ)
  exact ⟨hα, hβ, hP, hFIα, hfinβ, hNβ,
    heckePic0HBarTranspose_eq_inverseDiamondHecke H hgood hα hβ hFIα hfinβ hNβ⟩

/-- Normalized arithmetic Frobenius formula for the transpose Hecke correspondence. -/
theorem tate_inverseDiamondHecke_of_frobenius (hgood : ¬ ℓ ∣ M)
    (p : ℕ) [Fact p.Prime] (hne : ℓ ≠ p)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ ℓ) (x : TateModule p (JH M H)) :
    JH.tateEnd M H p (inverseDiamondHecke H hgood) x =
      JH.tateGaloisRep M H p σ x +
        ℓ • JH.tateEnd M H p (diamondHBar M H (primeDiamond hgood)⁻¹)
          (JH.tateGaloisRep M H p σ⁻¹ x) := by
  let d := primeDiamond hgood
  let dia : AddMonoid.End (JH M H) := diamondHBar M H d
  let diaInv : AddMonoid.End (JH M H) := diamondHBar M H d⁻¹
  let D := JH.tateEnd M H p dia
  let Dinv := JH.tateEnd M H p diaInv
  let F := JH.tateGaloisRep M H p σ
  let Finv := JH.tateGaloisRep M H p σ⁻¹
  let hecke : AddMonoid.End (JH M H) := heckeOperatorHAlong ℚbar M H ℓ
  let T := JH.tateEnd M H p hecke
  have hFD : F (Finv x) = x := by
    change (JH.tateGaloisRep M H p σ * JH.tateGaloisRep M H p σ⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hD (y : TateModule p (JH M H)) : Dinv (D y) = y := by
    have hprod : diaInv * dia = 1 :=
      AddMonoidHom.ext (diamond_left_inv H d)
    change (JH.tateEnd M H p diaInv * JH.tateEnd M H p dia) y = y
    rw [← map_mul, hprod, map_one, one_apply_eq_self]
  have hq := ModularCurve.frobeniusQuadratic_tateModule_jH M p H ∅
    (heckeDiamondInputsHAll M H) Fact.out (Set.notMem_empty ℓ) hgood hne A hA σ hσ (Finv x)
  unfold tateGenOpH at hq
  rw [genOpH_dia, genOpH_T] at hq
  change D (F (F (Finv x))) - T (F (Finv x)) + ℓ • Finv x = 0 at hq
  rw [hFD, sub_add_eq_add_sub] at hq
  have hTx : T x = D (F x) + ℓ • Finv x := (sub_eq_zero.mp hq).symm
  change JH.tateEnd M H p (diaInv * hecke) x =
    F x + ℓ • Dinv (Finv x)
  rw [map_mul]
  change Dinv (T x) = F x + ℓ • Dinv (Finv x)
  rw [hTx, map_add, map_nsmul, hD]

#print axioms heckePic0HBarTranspose_eq_inverseDiamondHecke
#print axioms exists_heckeTransposeInputs
#print axioms tate_inverseDiamondHecke_of_frobenius

end
end Paper60.OggHecke
