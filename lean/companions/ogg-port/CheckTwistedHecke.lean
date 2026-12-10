import CheckAnalyticGaloisConjugation
import CheckPicardCorrespondenceComposition
import CheckTateFaithfulness

set_option autoImplicit false

/-! The Frobenius argument in Paper 60, Proposition 3.5, with the conjugation
and geometric faithfulness inputs stated over the actual compact curve. -/

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve
  Paper60.GonalityBridge Paper60.Hecke Paper60.OggHecke
open TauCeti TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "ΓΔ" => gammaDelta N Δ
local notation "XΔ" => Analytic.Curve ΓΔ
local notation "JΔ" => AnalyticPicZero XΔ
local notation "PicAction" => analyticBiholomorphPicZero

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable (ℓ p : ℕ) [Fact ℓ.Prime] [Fact p.Prime]

/-- The twisted Hecke equality on the Tate module follows from the two
Frobenius covariance identities and the inverse-diamond conjugation identity. -/
theorem analyticHeckeTate_twisted_of_covariance
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ p)
    (γ : Gamma0 N) (hγ : gamma0UnitMap N γ = primeDiamond hg)
    (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ ℓ)
    (u v w : Analytic.Aut ΓΔ)
    (hforward : analyticTateGaloisRep N Δ p ι x₀ σ * analyticAutTate N Δ p u =
      analyticAutTate N Δ p v * analyticTateGaloisRep N Δ p ι x₀ σ)
    (hbackward : analyticTateGaloisRep N Δ p ι x₀ σ⁻¹ * analyticAutTate N Δ p u =
      analyticAutTate N Δ p w * analyticTateGaloisRep N Δ p ι x₀ σ⁻¹)
    (hdiamond : analyticInverseDiamondTate N Δ p γ * analyticAutTate N Δ p w =
      analyticAutTate N Δ p v * analyticInverseDiamondTate N Δ p γ) :
    analyticHeckeTate N Δ ℓ p hg * analyticAutTate N Δ p u =
      analyticAutTate N Δ p v * analyticHeckeTate N Δ ℓ p hg := by
  let F := analyticTateGaloisRep N Δ p ι x₀ σ
  let F' := analyticTateGaloisRep N Δ p ι x₀ σ⁻¹
  let D := analyticInverseDiamondTate N Δ p γ
  let U := analyticAutTate N Δ p u
  let V := analyticAutTate N Δ p v
  let W := analyticAutTate N Δ p w
  have hsecond : (D * F') * U = V * (D * F') := calc
    (D * F') * U = D * (F' * U) := mul_assoc _ _ _
    _ = D * (W * F') := congrArg (D * ·) hbackward
    _ = (D * W) * F' := (mul_assoc _ _ _).symm
    _ = (V * D) * F' := congrArg (· * F') hdiamond
    _ = V * (D * F') := mul_assoc _ _ _
  rw [analyticHeckeTate_eq_frobenius_add_inverse_of_representative N Δ ℓ p hg hs hne
    γ hγ ι x₀ A hA σ hσ]
  apply LinearMap.ext
  intro x
  change F (U x) + ℓ • ((D * F' * U) x) = V (F x + ℓ • ((D * F') x))
  rw [map_add, map_nsmul, hsecond]
  exact congrArg (· + ℓ • V ((D * F') x)) (DFunLike.congr_fun hforward x)


/-- The arithmetic descent of the three biholomorphic pullbacks and the geometric
diamond identity give the two Galois covariances and the diamond covariance on Tate. -/
theorem analyticHeckeTate_twisted_of_geometricConjugation
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ p)
    (γ : Gamma0 N) (hγ : gamma0UnitMap N γ = primeDiamond hg)
    (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ ℓ)
    (a : xHFunctionFieldBar N Δ ≃ₐ[ℚbar] xHFunctionFieldBar N Δ)
    (u v w : Analytic.Aut ΓΔ)
    (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v (arithmeticAutGaloisConj N Δ σ a))
    (hw : AnalyticAutDescends N Δ ι w (arithmeticAutGaloisConj N Δ σ⁻¹ a))
    (hdiamond : ∀ x : XΔ, (analyticDiamond N Δ γ).symm (w x) = v ((analyticDiamond N Δ γ).symm x)) :
    analyticHeckeTate N Δ ℓ p hg * analyticAutTate N Δ p u =
      analyticAutTate N Δ p v * analyticHeckeTate N Δ ℓ p hg :=
  analyticHeckeTate_twisted_of_covariance N Δ ℓ p hg hs hne γ hγ ι x₀ A hA σ hσ u v w
    (analyticAutTate_galois_covariance N Δ p ι x₀ σ a u v hu hv)
    (analyticAutTate_galois_covariance_inv N Δ p ι x₀ σ a u w hu hw)
    (analyticInverseDiamondTate_intertwines N Δ p γ w v hdiamond)

private theorem tateAction_conj_eq {B C : Type} [AddCommGroup B] [AddCommGroup C]
    (e : B ≃+ C) (P Q : AddMonoid.End B) (P' Q' : AddMonoid.End C)
    (hP : ∀ x, e (P x) = P' (e x)) (hQ : ∀ x, e (Q x) = Q' (e x))
    (h : TateModule.rep p B (AddMonoid.End B) P = TateModule.rep p B (AddMonoid.End B) Q) :
    TateModule.rep p C (AddMonoid.End C) P' = TateModule.rep p C (AddMonoid.End C) Q' := by
  apply LinearMap.ext
  intro t
  let s : TateModule p B := ⟨fun n => e.symm ((t : ℕ → C) n), fun n => by
    constructor
    · rw [← map_zsmul, TateModule.torsion, map_zero]
    · rw [← map_zsmul, TateModule.compat]⟩
  apply Subtype.ext
  funext n
  have he := congrArg (fun z : TateModule p B => e ((z : ℕ → B) n)) (DFunLike.congr_fun h s)
  change e (P (e.symm ((t : ℕ → C) n))) = e (Q (e.symm ((t : ℕ → C) n))) at he
  rw [hP, hQ, e.apply_symm_apply] at he
  exact he

local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => heckeBetaHBar ℂ N Δ ℓ

/-- The native complex Picard correspondence for maps between the two Fourier fields.
This also covers the maps obtained by inserting curve automorphisms. -/
def complexHeckePicardFor (φ ψ : Fc →ₐ[ℂ] Lc) : AddMonoid.End (Pic0 ℂ Fc) :=
  letI := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
  let hφ := complexHecke_isIntegral N Δ ℓ φ
  let hψ := complexHecke_isIntegral N Δ ℓ ψ
  let hFI := complexHecke_fundamentalIdentityAlong N Δ ℓ φ hφ
  let hfin := complexHecke_finiteAlong N Δ ℓ ψ
  let hN := complexHecke_normFormulaAlong N Δ ℓ ψ hfin
  Pic0.correspondence φ ψ hφ hψ hFI hfin hN

private theorem analyticHecke_on_complexPicard (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x₀ : XΔ) (x : JΔ) :
    analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ (picardAction N ℓ Δ hg x) =
      complexHeckePicardFor N Δ ℓ α β (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ x) :=
  DFunLike.congr_fun (hecke_fourierPicard_conjugates_transpose N Δ ℓ hg hs x₀) x

set_option maxHeartbeats 1600000 in
theorem analyticHecke_precompose_on_complexPicard (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x₀ : XΔ) (u : Analytic.Aut ΓΔ) (x : JΔ) :
    analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ (picardAction N ℓ Δ hg (PicAction u x)) =
      complexHeckePicardFor N Δ ℓ ((α).comp ((analyticAutComplex N Δ u)⁻¹).toAlgHom) β
        (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ x) := by
  rw [analyticHecke_on_complexPicard N Δ ℓ hg hs, analyticAutComplex_picard N Δ]
  let a := (analyticAutComplex N Δ u)⁻¹
  let := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
  exact (nativePicardCorrespondence_precompose α β a
    (complexHecke_isIntegral N Δ ℓ α) (complexHecke_isIntegral N Δ ℓ β)
    (complexHecke_isIntegral N Δ ℓ ((α).comp a.toAlgHom))
    (complexHecke_fundamentalIdentityAlong N Δ ℓ α _)
    (complexHecke_fundamentalIdentityAlong N Δ ℓ ((α).comp a.toAlgHom) _)
    (complexHecke_finiteAlong N Δ ℓ β) (complexHecke_normFormulaAlong N Δ ℓ β _)
    (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ x)).symm

set_option maxHeartbeats 1600000 in
theorem analyticHecke_postcompose_on_complexPicard (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x₀ : XΔ) (v : Analytic.Aut ΓΔ) (x : JΔ) :
    analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ (PicAction v (picardAction N ℓ Δ hg x)) =
      complexHeckePicardFor N Δ ℓ α ((β).comp (analyticAutComplex N Δ v).toAlgHom)
        (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ x) := by
  rw [analyticAutComplex_picard N Δ, analyticHecke_on_complexPicard N Δ ℓ hg hs]
  let b := analyticAutComplex N Δ v
  obtain ⟨f, hf, _⟩ := (intermediateFourierFieldGenerators N Δ).2
  obtain ⟨g, hg, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  have := isCurveOver_of_isAlgClosed_of_transcendental f hf
  have := isCurveOver_of_isAlgClosed_of_transcendental g hg
  exact (nativePicardCorrespondence_postcompose α β b
    (complexHecke_isIntegral N Δ ℓ α) (complexHecke_isIntegral N Δ ℓ β)
    (complexHecke_isIntegral N Δ ℓ ((β).comp b.toAlgHom))
    (complexHecke_fundamentalIdentityAlong N Δ ℓ α _)
    (complexHecke_finiteAlong N Δ ℓ β) (complexHecke_normFormulaAlong N Δ ℓ β _)
    (complexHecke_finiteAlong N Δ ℓ ((β).comp b.toAlgHom))
    (complexHecke_normFormulaAlong N Δ ℓ ((β).comp b.toAlgHom) _)
    (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ x)).symm

/-- The twisted Tate equality transports to the two actual native finite correspondences
required to compare the geometric Picard actions. -/
theorem analyticHecke_twisted_to_nativeTate (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x₀ : XΔ) (u v : Analytic.Aut ΓΔ)
    (hTate : analyticHeckeTate N Δ ℓ p hg * analyticAutTate N Δ p u =
      analyticAutTate N Δ p v * analyticHeckeTate N Δ ℓ p hg) :
    let rep := TateModule.rep p (Pic0 ℂ Fc) (AddMonoid.End (Pic0 ℂ Fc))
    rep (complexHeckePicardFor N Δ ℓ ((α).comp ((analyticAutComplex N Δ u)⁻¹).toAlgHom) β) =
      rep (complexHeckePicardFor N Δ ℓ α ((β).comp (analyticAutComplex N Δ v).toAlgHom)) := by
  let T : AddMonoid.End JΔ := picardAction N ℓ Δ hg
  let U : AddMonoid.End JΔ := PicAction u
  let V : AddMonoid.End JΔ := PicAction v
  let e := analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀
  apply tateAction_conj_eq p e (T.comp U) (V.comp T)
  · exact analyticHecke_precompose_on_complexPicard N Δ ℓ hg hs x₀ u
  · exact analyticHecke_postcompose_on_complexPicard N Δ ℓ hg hs x₀ v
  · change TateModule.rep p JΔ (AddMonoid.End JΔ) (T * U) =
      TateModule.rep p JΔ (AddMonoid.End JΔ) (V * T)
    rw [map_mul, map_mul]
    exact hTate

set_option maxHeartbeats 2400000 in
/-- Equality on the Tate module detects equality of the two geometric Hecke composites.
Both composites lift to linear maps through the same Abel–Jacobi period quotient. -/
theorem analyticHeckePicard_twisted_of_tate (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x₀ : XΔ) (u v : Analytic.Aut ΓΔ)
    (hTate : analyticHeckeTate N Δ ℓ p hg * analyticAutTate N Δ p u =
      analyticAutTate N Δ p v * analyticHeckeTate N Δ ℓ p hg) :
    (picardAction N ℓ Δ hg).comp (PicAction u) = (PicAction v).comp (picardAction N ℓ Δ hg) := by
  have hfg := (intermediateFourierFieldGenerators N Δ).2
  have : IsCurveOver ℂ Fc := by
    obtain ⟨f, hf, _⟩ := hfg
    exact isCurveOver_of_isAlgClosed_of_transcendental f hf
  have : IsCurveOver ℂ Lc := by
    obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
    exact isCurveOver_of_isAlgClosed_of_transcendental f hf
  obtain ⟨n, L, hfree, q, hspan, hq, hker, hcorr⟩ :=
    exists_periodRealization_for_picardCorrespondences Fc hfg
  let := hfree
  have hLift (φ ψ : Fc →ₐ[ℂ] Lc) : HasPeriodLinearLift q (complexHeckePicardFor N Δ ℓ φ ψ) :=
    hcorr Lc φ ψ (complexHecke_isIntegral N Δ ℓ φ) (complexHecke_isIntegral N Δ ℓ ψ)
      (complexHecke_fundamentalIdentityAlong N Δ ℓ φ _) (complexHecke_finiteAlong N Δ ℓ ψ)
      (complexHecke_normFormulaAlong N Δ ℓ ψ _)
  let φ := (α).comp ((analyticAutComplex N Δ u)⁻¹).toAlgHom
  let ψ := (β).comp (analyticAutComplex N Δ v).toAlgHom
  have he : complexHeckePicardFor N Δ ℓ φ β = complexHeckePicardFor N Δ ℓ α ψ :=
    eq_of_tateRep_eq_of_periodLinearLift p L hspan q hq hker _ _
      (hLift φ β) (hLift α ψ) (analyticHecke_twisted_to_nativeTate N Δ ℓ p hg hs x₀ u v hTate)
  let e := analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀
  apply AddMonoidHom.ext
  intro x
  apply e.injective
  change e (picardAction N ℓ Δ hg (PicAction u x)) =
    e (PicAction v (picardAction N ℓ Δ hg x))
  rw [analyticHecke_precompose_on_complexPicard N Δ ℓ hg hs, analyticHecke_postcompose_on_complexPicard N Δ ℓ hg hs]
  exact DFunLike.congr_fun he (e x)

/-- Proposition 3.5 on the compact analytic Picard group, from arithmetic descent
of the conjugate pullbacks and the geometric inverse-diamond relation. -/
theorem analyticHeckePicard_twisted_of_geometricConjugation
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ p)
    (γ : Gamma0 N) (hγ : gamma0UnitMap N γ = primeDiamond hg)
    (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ ℓ)
    (a : xHFunctionFieldBar N Δ ≃ₐ[ℚbar] xHFunctionFieldBar N Δ)
    (u v w : Analytic.Aut ΓΔ)
    (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v (arithmeticAutGaloisConj N Δ σ a))
    (hw : AnalyticAutDescends N Δ ι w (arithmeticAutGaloisConj N Δ σ⁻¹ a))
    (hdiamond : ∀ x : XΔ, (analyticDiamond N Δ γ).symm (w x) = v ((analyticDiamond N Δ γ).symm x)) :
    (picardAction N ℓ Δ hg).comp (PicAction u) = (PicAction v).comp (picardAction N ℓ Δ hg) :=
  analyticHeckePicard_twisted_of_tate N Δ ℓ p hg hs x₀ u v
    (analyticHeckeTate_twisted_of_geometricConjugation N Δ ℓ p hg hs hne γ hγ ι x₀ A hA σ hσ
      a u v w hu hv hw hdiamond)

/-- Proposition 4.1(c)'s gonality threshold turns the twisted equality on Tate
into equality of the actual weighted Hecke point divisors. -/
theorem analyticHeckePointDivisor_twisted_of_tate (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x₀ : XΔ) (u v : Analytic.Aut ΓΔ)
    (hTate : analyticHeckeTate N Δ ℓ p hg * analyticAutTate N Δ p u =
      analyticAutTate N Δ p v * analyticHeckeTate N Δ ℓ p hg)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction XΔ)) (P : XΔ) :
    pointDivisor N ℓ Δ hg (u P) =
      TauCeti.AlgebraicGeometry.WeilDivisor.pushforward v (pointDivisor N ℓ Δ hg P) :=
  correspondence_identity N ℓ Δ hg hs u v
    (analyticHeckePicard_twisted_of_tate N Δ ℓ p hg hs x₀ u v hTate) hgon P

#print axioms analyticHeckeTate_twisted_of_covariance
#print axioms analyticHeckeTate_twisted_of_geometricConjugation
#print axioms analyticHecke_precompose_on_complexPicard
#print axioms analyticHecke_postcompose_on_complexPicard
#print axioms analyticHecke_twisted_to_nativeTate
#print axioms analyticHeckePicard_twisted_of_tate
#print axioms analyticHeckePicard_twisted_of_geometricConjugation
#print axioms analyticHeckePointDivisor_twisted_of_tate

end
end Paper60.OggPort
