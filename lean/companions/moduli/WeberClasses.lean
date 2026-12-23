import WeberIsomorphism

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
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
attribute [local instance high] RatFunc.instAlgebraOfPolynomial
variable {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)

/-- The arithmetic pairs before passage to isomorphism classes. -/
structure Pair (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) where
  E : WeierstrassCurve Qbar
  elliptic : E.IsElliptic
  mark : XH E.toAffine.Point N Δ

attribute [instance] Pair.elliptic

def Pair.galois (r : Gal) (a : Pair N Δ) : Pair N Δ :=
  ⟨a.E.map (r : Qbar →+* Qbar), inferInstance, conjugate r a.mark⟩

def pairSetoid (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) : Setoid (Pair N Δ) where
  r a b := Nonempty (BarIso a.mark b.mark)
  iseqv := by
    constructor
    · intro a
      exact ⟨AddEquiv.refl _, id_mem_rationalHomSet Qbar a.E, id_mem_rationalHomSet Qbar a.E,
        Set.image_id _⟩
    · rintro a b ⟨f⟩
      exact ⟨f.e.symm, f.backward, f.forward, by rw [← f.marked, Set.image_image]; simp⟩
    · rintro a b c ⟨f⟩ ⟨g⟩
      exact ⟨f.e.trans g.e, comp_mem_rationalHomSet Qbar a.E b.E c.E f.forward g.forward,
        comp_mem_rationalHomSet Qbar c.E b.E a.E g.backward f.backward, by
          rw [← g.marked, ← f.marked, Set.image_image]; rfl⟩

abbrev Classes (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) := Quotient (pairSetoid N Δ)

def Pair.cls (a : Pair N Δ) : Classes N Δ := Quotient.mk _ a

theorem cls_eq (a b : Pair N Δ) : a.cls = b.cls ↔ Nonempty (BarIso a.mark b.mark) :=
  Quotient.eq

def pairPoint (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : Qbar →ₐ[ℚ] ℂ) (a : Pair N Δ) : Pt :=
  (represents_unique R hs ι a.mark).exists.choose

theorem pairPoint_spec (ι : Qbar →ₐ[ℚ] ℂ) (a : Pair N Δ) :
    Represents R ι (pairPoint R hs ι a) a.mark :=
  (represents_unique R hs ι a.mark).exists.choose_spec

theorem pairPoint_eq (ι : Qbar →ₐ[ℚ] ℂ) (a b : Pair N Δ) :
    pairPoint R hs ι a = pairPoint R hs ι b ↔ a.cls = b.cls := by
  rw [cls_eq]
  exact eq_iff_iso R hs (pairPoint_spec R hs ι a) (pairPoint_spec R hs ι b)

theorem pairPoint_j (ι : Qbar →ₐ[ℚ] ℂ) (a : Pair N Δ) :
    R.HasJ (pairPoint R hs ι a) a.E.j := by
  obtain ⟨u,hu,⟨p⟩⟩ := pairPoint_spec R hs ι a
  obtain ⟨b,hb⟩ := isOver_of_point (R.points.symm (pairPoint R hs ι a)) hu
  have he := ι.injective ((change_j p.iso).symm.trans (on_j hb hu))
  have hj := (R.hasJ_iff_isOver _ _).mpr hb
  rwa [R.points.apply_symm_apply, ← he] at hj

theorem pairPoint_finite (ι : Qbar →ₐ[ℚ] ℂ) (a : Pair N Δ) :
    ¬ R.OverInfinity J (pairPoint R hs ι a) := by
  obtain ⟨z,hz,-⟩ := pairPoint_spec R hs ι a
  exact (finite_iff ι R J _).mpr ⟨z,hz⟩

/-- Bijection of arithmetic isomorphism classes with exactly the geometric
points off the cusp fibre of the rational curve. -/
def moduli (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (J : JMap N Δ κ R.model L)
    (ι : Qbar →ₐ[ℚ] ℂ) : Classes N Δ ≃ {x : Pt // ¬R.OverInfinity J x} := by
  let f : Pair N Δ → {x : Pt // ¬R.OverInfinity J x} :=
    fun a => ⟨pairPoint R hs ι a,pairPoint_finite R hs J ι a⟩
  let g : Classes N Δ → {x : Pt // ¬R.OverInfinity J x} :=
    Quotient.lift f (fun a b h => Subtype.ext ((pairPoint_eq R hs ι a b).mpr (Quotient.sound h)))
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b (fun u v huv => ?_)
    exact (pairPoint_eq R hs ι u v).mp (congrArg Subtype.val huv)
  · rintro ⟨x,hx⟩
    obtain ⟨a,r,-,hr⟩ := exists_model R ι J x hx
    let u : Pair N Δ := ⟨fibre a,inferInstance,r⟩
    exact ⟨u.cls, Subtype.ext ((represents_unique R hs ι u.mark).unique
      (pairPoint_spec R hs ι u) hr)⟩

theorem moduli_apply (ι : Qbar →ₐ[ℚ] ℂ) (a : Pair N Δ) :
    (moduli R hs J ι a.cls).val = pairPoint R hs ι a := rfl

theorem moduli_galois (h : Compatible ι κ) (r : Gal) (a : Pair N Δ) :
    (moduli R hs J ι (a.galois r).cls).val.val =
      specAut r ≫ (moduli R hs J ι a.cls).val.val := by
  let x := pairPoint R hs ι a
  let y : Pt := ⟨specAut r ≫ x.val, by rw [Category.assoc, x.property, specAut_base]⟩
  have he : pairPoint R hs ι (a.galois r) = y :=
    (represents_unique R hs ι (a.galois r).mark).unique
      (pairPoint_spec R hs ι _) (represents_galois R h r rfl (pairPoint_spec R hs ι a))
  exact congrArg Subtype.val he

end Paper60.Weber
