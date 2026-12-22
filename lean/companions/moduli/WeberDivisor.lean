import WeberModel

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weber

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic
open NeronModelInfra Paper60.Descent Paper60.Weighted
open OnePoint
open scoped Real OnePoint

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "X" => Analytic.Curve ΓΔ
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open P2MW.S_ModularCurve_exists_gamma1_isIntegralQExp_fourier_and_toricPoint_eq_sum.ToricFourier

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH orb image_orb orb_eq_of_mem nsmul_of_addOrderOf_eq)

variable {V U : WeierstrassCurve Qbar} {s : XH V.toAffine.Point N Δ} {t : XH U.toAffine.Point N Δ}
  {z w : ℍ}

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

section General
variable [V.IsElliptic] [U.IsElliptic]

/-- Every arithmetic coefficient is the number of kernels of marked
rational isogenies to the target, with no division by a stabilizer. -/
theorem hecke_coeff (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {x y : Pt} (hx : Represents R ι x s) (hy : Represents R ι y t) :
    onPoints R ℓ (Finsupp.single x 1) y =
      (Nat.card {C : Lines ℓ V.toAffine.Point // Nonempty (BarIsogeny s C.val t)} : ℤ) := by
  obtain ⟨z,hz,⟨p⟩⟩ := hx
  obtain ⟨w,hw,⟨q⟩⟩ := hy
  rw [onPoints_coeff ι R hg hs x y z w hz hw]
  exact congrArg Nat.cast (Nat.card_congr
    ((p.lines ℓ).subtypeEquiv (fun C => (p.isogeny_iff q C).symm)).symm)

omit [U.IsElliptic] in
/-- Each kernel gives a unique point, characterized against all arithmetic
presentations of all targets. -/
theorem hecke_sum (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {x : Pt} (hx : Represents R ι x s) :
    ∃ y : Lines ℓ V.toAffine.Point → Pt,
      (∀ C, ∃ (a : Qbar) (r : Marking N Δ a), R.HasJ (y C) a ∧
        Represents R ι (y C) r ∧ Nonempty (BarIsogeny s C.val r)) ∧
      (∀ C (u : Pt) (A : WeierstrassCurve Qbar) [A.IsElliptic] (r : XH A.toAffine.Point N Δ),
        Represents R ι u r → (y C = u ↔ Nonempty (BarIsogeny s C.val r))) ∧
      onPoints R ℓ (Finsupp.single x 1) = ∑ᶠ C, Finsupp.single (y C) 1 := by
  obtain ⟨z,hz,⟨p⟩⟩ := hx
  obtain ⟨v,hv,hd⟩ := onPoints_sum ι R hg hs x z hz
  let y := v ∘ p.lines ℓ
  refine ⟨y, ?_, ?_, ?_⟩
  · intro C
    obtain ⟨w, _, hf⟩ := secondPoint_spec (Δ := Δ) hg z (p.lines ℓ C)
    have hw : realize ι R (y C) = qG w := (hv _ _).mpr hf
    obtain ⟨a,r,ha,⟨q⟩⟩ := model_at R ι (y C) hw
    exact ⟨a,r,ha,⟨w,hw,⟨q⟩⟩,(p.isogeny_iff q C).mp hf⟩
  · intro C u A hA r hu
    obtain ⟨w,hw,⟨q⟩⟩ := hu
    rw [← (realize_injective ι R).eq_iff, hw, ← p.isogeny_iff q]
    exact hv _ _
  · rw [hd]
    have := cyclic_finite ℓ z
    let := Fintype.ofFinite (Cyclic ℓ z)
    let := Fintype.ofEquiv _ (p.lines ℓ).symm
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact (Fintype.sum_equiv (p.lines ℓ) _ _ (fun _ => rfl)).symm

end General

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

/-- Paper 60, conventions. This is the native arithmetic operator on the
geometric points of a smooth proper model over ℚ. It includes elliptic
points, levels 1 and 2, and all good primes, including 2 and 3. -/
theorem noncuspidal_hecke (ι : Qbar →ₐ[ℚ] ℂ)
    {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (x : Pt) (hx : ¬R.OverInfinity J x) :
    ∃ (a : Qbar) (r : Marking N Δ a) (y : Lines ℓ (fibre a).toAffine.Point → Pt),
      R.HasJ x a ∧ Represents R ι x r ∧
      (∀ C, ∃ (b : Qbar) (u : Marking N Δ b), R.HasJ (y C) b ∧
        Represents R ι (y C) u ∧ Nonempty (BarIsogeny r C.val u)) ∧
      onPoints R ℓ (Finsupp.single x 1) = ∑ᶠ C, Finsupp.single (y C) 1 := by
  obtain ⟨a,r,ha,hr⟩ := exists_model R ι J x hx
  obtain ⟨y,hy,-,hd⟩ := hecke_sum R hg hs hr
  exact ⟨a,r,y,ha,hr,hy,hd⟩

/-- Ordinary fibres can be labelled entirely over the algebraic closure,
using the coefficients of the twisted invariant field and no analytic choices. -/
theorem ordinary_hecke (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hN : 2 ≤ N)
    {a b : Qbar} (ha : a ≠ 0) (ha' : a ≠ 1728) (hb : b ≠ 0) (hb' : b ≠ 1728)
    (x : {x : Pt // R.HasJ x a}) (y : {y : Pt // R.HasJ y b}) :
    onPoints R ℓ (Finsupp.single x.val 1) y.val =
      (Nat.card {C : Lines ℓ (fibre a).toAffine.Point //
        Nonempty (BarIsogeny (R.ordinary hN ha ha' x) C.val (R.ordinary hN hb hb' y))} : ℤ) := by
  obtain ⟨ι, h⟩ := exists_compatible κ
  exact hecke_coeff R hg hs (represents_ordinary R h hN ha ha' x)
    (represents_ordinary R h hN hb hb' y)

end Paper60.Weber
