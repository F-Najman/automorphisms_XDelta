import WeberHecke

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

open CategoryTheory

variable (R : RationalCurve N Δ κ)

variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
attribute [local instance high] RatFunc.instAlgebraOfPolynomial
variable {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Presentation
variable [V.IsElliptic] (p : Presentation ι V s z)

include p in
/-- A complex rational homomorphism is determined by its values on the
arithmetic points. Indeed its kernel cannot contain all n-torsion unless it vanishes. -/
theorem faithful {a b : EC z →+ EC w}
    (ha : Rational (z := z) (w := w) a) (hb : Rational (z := z) (w := w) b)
    (h : ∀ P, a (p.embed P) = b (p.embed P)) : a = b := by
  by_contra hn
  have hr : Rational (z := z) (w := w) (a-b) := by
    obtain ⟨u,hu⟩ := scalar_of_rational ha
    obtain ⟨v,hv⟩ := scalar_of_rational hb
    apply rational_of_scalar _ (u-v)
    intro x
    rw [AddMonoidHom.sub_apply, hu, hv, sub_mul]
    exact (map_sub (pointMap w) _ _).symm
  have hf := finite_kernel (A := curve z) (B := curve w) hr (sub_ne_zero.mpr hn)
  let n := Nat.card (a-b).ker + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let f : Torsion n (EC z) → (a-b).ker := fun P =>
    ⟨P.val, by
      obtain ⟨Q,hQ⟩ := p.torsion n P.val P.property
      rw [AddMonoidHom.mem_ker, ← hQ, AddMonoidHom.sub_apply, h, sub_self]⟩
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun y : (a-b).ker => y.val) e)
  have he := Nat.card_le_card_of_injective f hi
  rw [torsion_card] at he
  unfold n at he
  nlinarith

include p hs in
theorem aut_card : Nat.card (BarIso s s) = 2 * Nat.card (stabilizer G z) := by
  rw [← aut_card_projective hs]
  choose f hf using p.descend_iso_exact p
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · intro a b hab
    have hh := p.faithful a.rational b.rational (fun P =>
      (hf a P).trans (hab ▸ (hf b P).symm))
    have he : a.equiv = b.equiv := by ext x; exact DFunLike.congr_fun hh x
    obtain ⟨a,ha,ma⟩ := a
    obtain ⟨b,hb,mb⟩ := b
    change a = b at he
    subst b
    rfl
  · intro a
    obtain ⟨b,hb⟩ := p.extend_iso_exact p a
    refine ⟨b,?_⟩
    have he : (f b).e = a.e := by
      ext P
      exact p.injective ((hf b P).symm.trans (hb P))
    exact (show ∀ x y : BarIso s s, x.e = y.e → x = y by
      rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h; cases h; rfl) _ _ he

theorem maps_iff (C B : Lines ℓ V.toAffine.Point) (e : BarIso s s) (a : Aut Δ z)
    (h : ∀ P, a.equiv (p.embed P) = p.embed (e.e P)) :
    mapLines a.equiv ℓ (p.lines ℓ C) = p.lines ℓ B ↔
      e.e '' (C.val : Set V.toAffine.Point) = (B.val : Set V.toAffine.Point) := by
  rw [Subtype.ext_iff]
  change ((p.lines ℓ C).val.map a.equiv.toLinearMap = (p.lines ℓ B).val) ↔ _
  rw [lines_val, lines_val, ← SetLike.coe_set_eq, Submodule.map_coe, Submodule.map_coe,
    Submodule.map_coe]
  change a.equiv '' (p.embed '' (C.val : Set V.toAffine.Point)) = p.embed '' (B.val : Set _) ↔ _
  rw [Set.image_image, show (fun x => a.equiv (p.embed x)) = (fun x => p.embed (e.e x)) from funext h,
    ← Set.image_image]
  exact (Set.image_injective.mpr p.injective).eq_iff

theorem orbits (C B : Lines ℓ V.toAffine.Point) :
    (∃ e : BarIso s s, e.e '' (C.val : Set V.toAffine.Point) = (B.val : Set V.toAffine.Point)) ↔
      ∃ a : Aut Δ z, mapLines a.equiv ℓ (p.lines ℓ C) = p.lines ℓ B := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨a,h⟩ := p.extend_iso_exact p e
    exact ⟨a,(p.maps_iff C B e a h).mpr he⟩
  · rintro ⟨a, ha⟩
    obtain ⟨e,h⟩ := p.descend_iso_exact p a
    exact ⟨e,(p.maps_iff C B e a h).mp ha⟩

/-- The local analytic weight at a triple is exactly the number of kernels
in the orbit under the arithmetic marked automorphisms. -/
theorem local_weight (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (C : Lines ℓ V.toAffine.Point) :
    localMultiplicity (firstProjection N ℓ Δ) (firstPoint Δ hg z (p.lines ℓ C)) =
      Nat.card {B : Lines ℓ V.toAffine.Point //
        ∃ e : BarIso s s, e.e '' (C.val : Set V.toAffine.Point) = (B.val : Set V.toAffine.Point)} := by
  rw [orbit_multiplicity hg hs]
  exact Nat.card_congr ((p.lines ℓ).subtypeEquiv (p.orbits C)).symm

end Presentation
end Paper60.Weber
