import CheckAnalyticDiamond
import CheckHeckeTranspose
import CheckPicardTorsionExtension
import Definitions.Def_CohCarrier_Inst

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve
  Paper60.GonalityBridge Paper60.Hecke Paper60.OggHecke
open scoped Manifold

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

private def tateMap {p : ℕ} [Fact p.Prime] {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    TateModule p A →ₗ[ℤ_[p]] TateModule p B where
  toFun x := ⟨fun n => f ((x : ℕ → A) n), fun n => by
    constructor
    · rw [← map_zsmul, (x.2 n).1, map_zero]
    · rw [← map_zsmul, (x.2 n).2]⟩
  map_add' x y := Subtype.ext (funext fun n => map_add f ((x : ℕ → A) n) ((y : ℕ → A) n))

  map_smul' r x := Subtype.ext (funext fun n => by
    change f (((r.appr n : ℕ) : ℤ) • ((x : ℕ → A) n)) =
      ((r.appr n : ℕ) : ℤ) • f ((x : ℕ → A) n)
    exact map_zsmul f _ _)

private theorem tateMap_injective {p : ℕ} [Fact p.Prime] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (hf : Function.Injective f) : Function.Injective (tateMap (p := p) f) := by
  intro x y he
  apply Subtype.ext
  funext n
  exact hf (congrArg (fun z : TateModule p B => (z : ℕ → B) n) he)


private theorem tateMap_surjective_of_torsion {p : ℕ} [Fact p.Prime] {A B : Type}
    [AddCommGroup A] [AddCommGroup B] {f : A →+ B} (hf : Function.Injective f)
    (ht : ∀ (m : ℕ) (y : B), m ≠ 0 → (m : ℤ) • y = 0 → ∃ x, f x = y) :
    Function.Surjective (tateMap (p := p) f) := by
  intro y
  have hp : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have hl (n : ℕ) : ∃ x : A, f x = (y : ℕ → B) n :=
    ht (p ^ n) _ (pow_ne_zero _ hp) (TateModule.torsion y n)
  choose x hx using hl
  let z : TateModule p A := ⟨x, fun n => by
    constructor
    · apply hf
      rw [map_zsmul, hx, TateModule.torsion, map_zero]
    · apply hf
      rw [map_zsmul, hx, TateModule.compat, hx]⟩
  exact ⟨z, Subtype.ext (funext hx)⟩

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "XΔ" => Analytic.Curve (gammaDelta N Δ)
local notation "Jₐ" => JH N Δ
local notation "Jₓ" => AnalyticPicZero XΔ

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Scalar extension from the arithmetic Jacobian to the compact analytic Picard group. -/
def analyticArithmeticPicard (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ) : Jₐ →+ Jₓ :=
  (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀).symm.toAddMonoidHom.comp
    (complexFourierPicardConorm ι (xHFunctionField N Δ) (intermediateFourierFieldGenerators N Δ))

theorem analyticArithmeticPicard_injective (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ) :
    Function.Injective (analyticArithmeticPicard N Δ ι x₀) :=
  (analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀).symm.injective.comp
    (complexFourierPicardConorm_injective ι _ _)

/-- Scalar extension on Tate modules, defined coordinatewise by the Picard conorm. -/
def analyticArithmeticTate (p : ℕ) [Fact p.Prime] (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ) :
    TateModule p Jₐ →ₗ[ℤ_[p]] TateModule p Jₓ :=
  tateMap (analyticArithmeticPicard N Δ ι x₀)

theorem analyticArithmeticTate_injective (p : ℕ) [Fact p.Prime] (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ) :
    Function.Injective (analyticArithmeticTate N Δ p ι x₀) :=
  tateMap_injective (analyticArithmeticPicard_injective N Δ ι x₀)

/-- The arithmetic comparison is an isomorphism on the entire analytic Tate module.
Every torsion coordinate descends and injectivity preserves the transition equations. -/
def analyticArithmeticTateEquiv (p : ℕ) [Fact p.Prime] (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ) :
    TateModule p Jₐ ≃ₗ[ℤ_[p]] TateModule p Jₓ := by
  refine LinearEquiv.ofBijective (analyticArithmeticTate N Δ p ι x₀)
    ⟨analyticArithmeticTate_injective N Δ p ι x₀, ?_⟩
  apply tateMap_surjective_of_torsion (analyticArithmeticPicard_injective N Δ ι x₀)
  intro m y hm hy
  let e := analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀
  have htorsion : m • e y = 0 := by
    rw [← map_nsmul, ← natCast_zsmul, hy, map_zero]
  obtain ⟨x, _, hx⟩ := complexFourierPicardConorm_surjectiveOn_torsion ι
    (xHFunctionField N Δ) (intermediateFourierFieldGenerators N Δ) m hm (e y) htorsion
  exact ⟨x, e.symm_apply_eq.mpr hx⟩

/-- Transport the arithmetic Galois representation to the analytic Tate module. -/
def analyticTateGaloisRep (p : ℕ) [Fact p.Prime] (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ) :
    (ℚbar ≃ₐ[ℚ] ℚbar) →* Module.End ℤ_[p] (TateModule p Jₓ) :=
  (analyticArithmeticTateEquiv N Δ p ι x₀).conjRingEquiv.toMonoidHom.comp
    (JH.tateGaloisRep N Δ p)

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- A representative of the diamond at a good prime in Paper 60's lower-right convention. -/
def goodPrimeDiamondRepresentative (hg : ¬ ℓ ∣ N) : Gamma0 N :=
  Classical.choose (CohCarrier.gamma0Units_surjective N (primeDiamond hg))

theorem goodPrimeDiamondRepresentative_label (hg : ¬ ℓ ∣ N) :
    gamma0UnitMap N (goodPrimeDiamondRepresentative N ℓ hg) = primeDiamond hg := by
  have he : gamma0UnitMap N = CohCarrier.gamma0Units N := MonoidHom.ext fun _ => Units.ext rfl
  rw [he]
  exact Classical.choose_spec (CohCarrier.gamma0Units_surjective N (primeDiamond hg))

set_option maxHeartbeats 1500000 in
theorem analyticHecke_on_arithmetic (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ) (x : Jₐ) :
    picardAction N ℓ Δ hg (analyticArithmeticPicard N Δ ι x₀ x) =
      analyticArithmeticPicard N Δ ι x₀ (inverseDiamondHecke Δ hg x) := by
  let e := analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀
  let c := complexFourierPicardConorm ι (xHFunctionField N Δ)
    (intermediateFourierFieldGenerators N Δ)
  let α := heckeAlphaHBar ℂ N Δ ℓ
  let β := heckeBetaHBar ℂ N Δ ℓ
  let _ := complexHeckeTop_hasPrincipalDivisors N Δ ℓ
  let hα := complexHecke_isIntegral N Δ ℓ α
  let hβ := complexHecke_isIntegral N Δ ℓ β
  let hFI := complexHecke_fundamentalIdentityAlong N Δ ℓ α hα
  let hfin := complexHecke_finiteAlong N Δ ℓ β
  let hN := complexHecke_normFormulaAlong N Δ ℓ β hfin
  obtain ⟨hαa, hβa, hPa, hFIa, hfina, hNa, hTa⟩ :=
    exists_heckeTransposeInputs Δ hg
  have := hPa
  apply e.injective
  change e (picardAction N ℓ Δ hg (e.symm (c x))) =
    e (e.symm (c (inverseDiamondHecke Δ hg x)))
  rw [e.apply_symm_apply]
  trans heckePic0HBarTranspose hα hβ hFI hfin hN (c x)
  · have h := DFunLike.congr_fun (hecke_fourierPicard_conjugates_transpose N Δ ℓ hg hs x₀) (e.symm (c x))
    change e (picardAction N ℓ Δ hg (e.symm (c x))) =
      heckePic0HBarTranspose hα hβ hFI hfin hN (e (e.symm (c x))) at h
    simpa only [e.apply_symm_apply] using h
  · have h := complexFourierPicardConorm_heckeTranspose ι N Δ ℓ
      hαa hα hβa hβ hFIa hFI hfina hfin hNa hN x
    change c (heckePic0HBarTranspose hαa hβa hFIa hfina hNa x) =
      heckePic0HBarTranspose hα hβ hFI hfin hN (c x) at h
    rw [hTa] at h
    exact h.symm

theorem analyticInverseDiamond_on_arithmetic (hg : ¬ ℓ ∣ N) (γ : Gamma0 N)
    (hγ : gamma0UnitMap N γ = primeDiamond hg)
    (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ) (x : Jₐ) :
    analyticBiholomorphPicZero (analyticDiamond N Δ γ).symm (analyticArithmeticPicard N Δ ι x₀ x) =
      analyticArithmeticPicard N Δ ι x₀ (diamondHBar N Δ (primeDiamond hg)⁻¹ x) := by
  let e := analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀
  let c := complexFourierPicardConorm ι (xHFunctionField N Δ)
    (intermediateFourierFieldGenerators N Δ)
  obtain ⟨τ, hτ, _, hDinv⟩ := analyticDiamond_matches_arithmetic N Δ ι γ (primeDiamond hg) hγ x₀
  apply e.injective
  change e (analyticBiholomorphPicZero (analyticDiamond N Δ γ).symm (e.symm (c x))) =
    e (e.symm (c (diamondHBar N Δ (primeDiamond hg)⁻¹ x)))
  rw [e.apply_symm_apply]
  trans τ⁻¹ • c x
  · have h := DFunLike.congr_fun hDinv (e.symm (c x))
    change e (analyticBiholomorphPicZero (analyticDiamond N Δ γ).symm (e.symm (c x))) =
      τ⁻¹ • e (e.symm (c x)) at h
    simpa only [e.apply_symm_apply] using h
  · exact (complexFourierPicardConorm_inverseDiamond ι N Δ
      (primeDiamond hg) τ hτ x).symm


variable (p : ℕ) [Fact p.Prime]

/-- The good-prime Hecke correspondence on the analytic Tate module. -/
def analyticHeckeTate (hg : ¬ ℓ ∣ N) : Module.End ℤ_[p] (TateModule p Jₓ) :=
  TateModule.rep p Jₓ (AddMonoid.End Jₓ) (picardAction N ℓ Δ hg)

/-- The inverse good-prime diamond on the analytic Tate module. -/
def analyticInverseDiamondTate (γ : Gamma0 N) : Module.End ℤ_[p] (TateModule p Jₓ) :=
  TateModule.rep p Jₓ (AddMonoid.End Jₓ)
    (analyticBiholomorphPicZero (analyticDiamond N Δ γ).symm)

/-- Arithmetic Frobenius on the image of the analytic Tate module comparison. The
Hecke and diamond operators are the actual compact analytic operators from Paper 60. -/
theorem analyticHeckeTate_frobenius_of_representative (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hne : ℓ ≠ p) (γ : Gamma0 N) (hγ : gamma0UnitMap N γ = primeDiamond hg)
    (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ ℓ) (x : TateModule p Jₐ) :
    analyticHeckeTate N Δ ℓ p hg (analyticArithmeticTate N Δ p ι x₀ x) =
      analyticArithmeticTate N Δ p ι x₀ (JH.tateGaloisRep N Δ p σ x) +
        ℓ • analyticInverseDiamondTate N Δ p γ
          (analyticArithmeticTate N Δ p ι x₀ (JH.tateGaloisRep N Δ p σ⁻¹ x)) := by
  let c := analyticArithmeticPicard N Δ ι x₀
  let y := JH.tateGaloisRep N Δ p σ x
  let z := JH.tateGaloisRep N Δ p σ⁻¹ x
  let d := primeDiamond hg
  have h := tate_inverseDiamondHecke_of_frobenius Δ hg p hne A hA σ hσ x
  apply Subtype.ext
  funext n
  have he := congrArg (fun w : TateModule p Jₐ => c ((w : ℕ → Jₐ) n)) h
  change c (inverseDiamondHecke Δ hg ((x : ℕ → Jₐ) n)) =
    c ((y : ℕ → Jₐ) n + ℓ • diamondHBar N Δ d⁻¹ ((z : ℕ → Jₐ) n)) at he
  rw [map_add, map_nsmul] at he
  change picardAction N ℓ Δ hg (c ((x : ℕ → Jₐ) n)) =
    c ((y : ℕ → Jₐ) n) + ℓ • analyticBiholomorphPicZero
      (analyticDiamond N Δ γ).symm (c ((z : ℕ → Jₐ) n))
  rw [analyticHecke_on_arithmetic N Δ ℓ hg hs, analyticInverseDiamond_on_arithmetic N Δ ℓ hg γ hγ]
  exact he

/-- The good-prime Frobenius law with a chosen matrix representing the diamond. -/
theorem analyticHeckeTate_frobenius (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ p)
    (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ ℓ) (x : TateModule p Jₐ) :
    analyticHeckeTate N Δ ℓ p hg (analyticArithmeticTate N Δ p ι x₀ x) =
      analyticArithmeticTate N Δ p ι x₀ (JH.tateGaloisRep N Δ p σ x) +
        ℓ • analyticInverseDiamondTate N Δ p (goodPrimeDiamondRepresentative N ℓ hg)
          (analyticArithmeticTate N Δ p ι x₀ (JH.tateGaloisRep N Δ p σ⁻¹ x)) :=
  analyticHeckeTate_frobenius_of_representative N Δ ℓ p hg hs hne
    (goodPrimeDiamondRepresentative N ℓ hg) (goodPrimeDiamondRepresentative_label N ℓ hg)
    ι x₀ A hA σ hσ x

/-- The Eichler–Shimura Frobenius law on the whole Tate module of the actual
compact analytic curve, with the inverse diamond in the FLT convention. -/
theorem analyticHeckeTate_eq_frobenius_add_inverse_of_representative (hg : ¬ ℓ ∣ N)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ p)
    (γ : Gamma0 N) (hγ : gamma0UnitMap N γ = primeDiamond hg) (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ ℓ) :
    analyticHeckeTate N Δ ℓ p hg =
      analyticTateGaloisRep N Δ p ι x₀ σ +
        ℓ • (analyticInverseDiamondTate N Δ p γ *
          analyticTateGaloisRep N Δ p ι x₀ σ⁻¹) := by
  let e := analyticArithmeticTateEquiv N Δ p ι x₀
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  have h (τ : ℚbar ≃ₐ[ℚ] ℚbar) :
      analyticTateGaloisRep N Δ p ι x₀ τ (e x) = e (JH.tateGaloisRep N Δ p τ x) := by
    change e (JH.tateGaloisRep N Δ p τ (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  change analyticHeckeTate N Δ ℓ p hg (e x) =
    analyticTateGaloisRep N Δ p ι x₀ σ (e x) +
      ℓ • analyticInverseDiamondTate N Δ p γ
        (analyticTateGaloisRep N Δ p ι x₀ σ⁻¹ (e x))
  rw [h σ, h σ⁻¹]
  exact analyticHeckeTate_frobenius_of_representative N Δ ℓ p hg hs hne γ hγ ι x₀ A hA σ hσ x

/-- The good-prime Eichler–Shimura law with a chosen diamond representative. -/
theorem analyticHeckeTate_eq_frobenius_add_inverse (hg : ¬ ℓ ∣ N)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hne : ℓ ≠ p) (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (σ : ℚbar ≃ₐ[ℚ] ℚbar) (hσ : A.IsFrobeniusAt σ ℓ) :
    analyticHeckeTate N Δ ℓ p hg =
      analyticTateGaloisRep N Δ p ι x₀ σ +
        ℓ • (analyticInverseDiamondTate N Δ p (goodPrimeDiamondRepresentative N ℓ hg) *
          analyticTateGaloisRep N Δ p ι x₀ σ⁻¹) :=
  analyticHeckeTate_eq_frobenius_add_inverse_of_representative N Δ ℓ p hg hs hne
    (goodPrimeDiamondRepresentative N ℓ hg) (goodPrimeDiamondRepresentative_label N ℓ hg)
    ι x₀ A hA σ hσ

#print axioms analyticArithmeticTate_injective
#print axioms analyticArithmeticTateEquiv
#print axioms analyticHecke_on_arithmetic
#print axioms analyticInverseDiamond_on_arithmetic
#print axioms analyticHeckeTate_frobenius
#print axioms analyticHeckeTate_eq_frobenius_add_inverse

end
end Paper60.OggPort
