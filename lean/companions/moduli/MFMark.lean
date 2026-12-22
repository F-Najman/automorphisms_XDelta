import MarkedAgreement
import WeberPull
import WeberClasses
import FibreIsoForget

set_option quotPrecheck false
/-! The Fourier forgetful inclusion on cusps and marked pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.OggPort Paper60.Arithmetic NeronModelInfra
open Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}
  (h : Δ ≤ Δ') (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ)

local notation "Pt" C:max => SchemeHomOver base (RationalCurve.model C).toBase
local notation "Fa" D:max => xHFunctionFieldBar N D
local notation "Pa" D:max => Place Qbar (Fa D)
local notation "ιℂ" => Qbar →ₐ[ℚ] ℂ

/-- The map on geometric points induced by restriction of Fourier places. -/
def pointMap (hi : (fourierForget N h).toRingHom.IsIntegral) (x : Pt R) : Pt S :=
  S.points ((R.points.symm x).restrictAlong (fourierForget N h) hi)

namespace Mark

open Subgroup TauCeti.RiemannSurface Paper60.Weber Paper60.Weighted
open Paper60.Descent
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH orb image_orb orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq)
open scoped Manifold

local notation "G" D:max => Analytic.projectiveGroup (gammaDelta N D)
local notation "q" D:max z:max => ofQuotient (Γ := G D) (Quotient.mk'' z)

omit [NeZero N] in
/-- The inclusion of the projective congruence subgroups for the forgetful map. -/
theorem projective_le (h : Δ ≤ Δ') : G Δ ≤ G Δ' := by
  apply Subgroup.map_mono
  rw [← gammaH_eq_gammaDelta, ← gammaH_eq_gammaDelta]
  exact GammaH_mono h

theorem fourierMeromorphic_forget (ι : ιℂ) (f : Fa Δ') :
    fourierMeromorphic N Δ ι (fourierForget N h f) =
      compactifiedQuotientComap (projective_le h) (fourierMeromorphic N Δ' ι f) := by
  apply (show Function.Injective (analyticQExpansion N Δ) from (analyticQExpansion N Δ).injective)
  rw [fourierMeromorphic_qExpansion, fourierForget_coe,
    ← fourierMeromorphic_qExpansion N Δ' ι f, analyticQExpansion_apply, analyticQExpansion_apply]
  rfl

/-- A place lies over another precisely when their realizations lie over one another. -/
theorem over_iff (ι : ιℂ) (P : Pa Δ) (Q : Pa Δ') :
    (∀ f : Fa Δ', fourierForget N h f ∈ P.toValuationSubring ↔ f ∈ Q.toValuationSubring) ↔
      arithmeticPoint N Δ' ι Q =
        compactifiedQuotientMap (projective_le h) (arithmeticPoint N Δ ι P) := by
  rw [arithmeticPoint_iff]
  apply forall_congr'
  intro f
  rw [(arithmeticPoint_iff N Δ ι P _).mp rfl, fourierMeromorphic_forget h,
    compactifiedQuotientComap_apply]
  exact iff_comm

theorem arithmeticPoint_restrictAlong (hi : (fourierForget N h).toRingHom.IsIntegral)
    (ι : ιℂ) (P : Pa Δ) :
    arithmeticPoint N Δ' ι (P.restrictAlong (fourierForget N h) hi) =
      compactifiedQuotientMap (projective_le h) (arithmeticPoint N Δ ι P) :=
  (over_iff h ι _ _).mp fun _ => Iff.rfl

theorem realize_pointMap (hi : (fourierForget N h).toRingHom.IsIntegral)
    (ι : ιℂ) (x : Pt R) :
    realize ι S (pointMap h R S hi x) =
      compactifiedQuotientMap (projective_le h) (realize ι R x) := by
  rw [Weighted.realize, Function.comp_apply, Paper60.Forget.pointMap, S.points.symm_apply_apply]
  exact arithmeticPoint_restrictAlong h hi ι _

theorem realize_pointMap_cusp (hi : (fourierForget N h).toRingHom.IsIntegral)
    (ι : ιℂ) (x : Pt R) (c : (G Δ).CuspOrbit) (hc : realize ι R x = ofCusp c) :
    realize ι S (pointMap h R S hi x) = ofCusp (cuspOrbitMap (projective_le h) c) := by
  rw [realize_pointMap, hc, compactifiedQuotientMap_ofCusp]

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

variable {L L' : CurveModel ℚ (RatFunc ℚ)}
  (J : JMap N Δ κ R.model L) (J' : JMap N Δ' κ S.model L')

/-- The inverse image of the cusp fibre is the cusp fibre. -/
theorem overInfinity_pointMap_iff (hi : (fourierForget N h).toRingHom.IsIntegral)
    (x : Pt R) : S.OverInfinity J' (pointMap h R S hi x) ↔ R.OverInfinity J x := by
  let ι : ιℂ := IsAlgClosed.lift
  obtain ⟨P, rfl⟩ := R.points.surjective x
  rw [pointMap, R.points.symm_apply_apply, S.overInfinity_iff, R.overInfinity_iff,
    isArithmeticCusp_iff N Δ' ι, isArithmeticCusp_iff N Δ ι, arithmeticPoint_restrictAlong]
  cases arithmeticPoint N Δ ι P with
  | ofQuotient p =>
    obtain ⟨z, rfl⟩ := Quotient.exists_rep p
    rw [compactifiedQuotientMap_ofQuotient]
    simp
  | ofCusp c =>
    rw [compactifiedQuotientMap_ofCusp]
    exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩

section Orbit

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem orbitMap_image (h : Δ ≤ Δ') (m : A →+ B) (s : XH A N Δ) (t : XH B N Δ)
    (ht : m '' s.val = t.val) : m '' (forgetMarking N (H' := Δ') s).val = (forgetMarking N (H' := Δ') t).val := by
  set P := s.property.choose
  set Q := t.property.choose
  have hp := s.property.choose_spec.1
  have hq : addOrderOf Q = N := t.property.choose_spec.1
  have hs : s.val = orb Δ P := s.property.choose_spec.2
  have ht' : t.val = orb Δ Q := t.property.choose_spec.2
  rw [hs, ht', image_orb] at ht
  change m '' orb Δ' P = orb Δ' Q
  rw [image_orb]
  apply orb_eq_of_mem Δ' (nsmul_of_addOrderOf_eq hq)
  have he : m P ∈ orb Δ Q := by
    rw [← ht]
    exact mem_orb_self Δ (by rw [← map_nsmul, nsmul_of_addOrderOf_eq hp, map_zero])
  obtain ⟨u, hu, he⟩ := he
  exact ⟨u, sup_le_sup_right h _ hu, he⟩

end Orbit

/-- Preserve the elliptic curve and enlarge its signed orbit of primitive markings. -/
def pairMap (_h : Δ ≤ Δ') (a : Pair N Δ) : Pair N Δ' :=
  ⟨a.E, a.elliptic, forgetMarking N a.mark⟩

/-- The pair map respects isomorphism classes. -/
def classesMap : Classes N Δ → Classes N Δ' :=
  Quotient.lift (fun a => (pairMap h a).cls) (by
    rintro a b ⟨e⟩
    exact (cls_eq _ _).mpr ⟨e.e, e.forward, e.backward,
      orbitMap_image h e.e.toAddMonoidHom _ _ e.marked⟩)

theorem represents_pointMap (hi : (fourierForget N h).toRingHom.IsIntegral)
    (ι : ιℂ) {x : Pt R} {a : Pair N Δ} (hx : Represents R ι x a.mark) :
    Represents S ι (pointMap h R S hi x) (pairMap h a).mark := by
  obtain ⟨z,hz,⟨p⟩⟩ := hx
  refine ⟨z, ?_, ⟨p.iso, ?_⟩⟩
  · rw [realize_pointMap, hz]
    rfl
  · have hm : (forgetMarking N (H' := Δ') (marking Δ z)).val = (marking Δ' z).val :=
      forgetMarking_val N h (marking Δ z) (point_order z N) rfl
    rw [← hm, Set.image_image]
    exact orbitMap_image h (p.iso.e.toAddMonoidHom.comp (scalar ι a.E))
      a.mark (marking Δ z) (by
        change ((⇑p.iso.e) ∘ (⇑(scalar ι a.E))) '' a.mark.val = _
        exact (Set.image_image (f := scalar ι a.E) (g := p.iso.e) a.mark.val).symm.trans p.marked)

theorem pointMap_pairPoint (hi : (fourierForget N h).toRingHom.IsIntegral)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : ιℂ) (a : Pair N Δ) :
    pointMap h R S hi (pairPoint R hs ι a) = pairPoint S (h hs) ι (pairMap h a) :=
  (represents_unique S (h hs) ι (pairMap h a).mark).unique
    (represents_pointMap h R S hi ι (pairPoint_spec R hs ι a))
    (pairPoint_spec S (h hs) ι (pairMap h a))

/-- Off the cusp fibre the geometric map acts by enlarging the marking orbit. -/
theorem pointMap_moduli (hi : (fourierForget N h).toRingHom.IsIntegral)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : ιℂ) (a : Classes N Δ) :
    pointMap h R S hi (moduli R hs J ι a).val =
      (moduli S (h hs) J' ι (classesMap h a)).val := by
  refine Quotient.inductionOn a (fun b => ?_)
  exact pointMap_pairPoint h R S hi hs ι b

#print axioms arithmeticPoint_restrictAlong
#print axioms realize_pointMap_cusp
#print axioms overInfinity_pointMap_iff
#print axioms pointMap_moduli

end Mark
end
end Paper60.Forget
