import WeberAutomorphisms

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weber

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic NeronModelInfra Paper60.Descent Paper60.Weighted
open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH)
attribute [local instance] curve_elliptic
attribute [local instance high] RatFunc.instAlgebraOfPolynomial

local notation "Qbar" => AlgebraicClosure ℚ
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} {ι ι' : Qbar →ₐ[ℚ] ℂ}
    {V : WeierstrassCurve Qbar} {s : XH V.toAffine.Point N Δ}

variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

/-- The marking recognized on a given geometric point is independent of the
choice of compatible embedding into the complex numbers. -/
theorem represents_independent [V.IsElliptic] (h : Compatible ι κ) (h' : Compatible ι' κ)
    {x : Pt} (hx : Represents R ι x s) : Represents R ι' x s := by
  obtain ⟨z,hz,⟨p⟩⟩ := hx
  obtain ⟨u,hu⟩ := point_exists (N := N) (Δ := ⊥) (change_j p.iso)
  have he : arithmeticPoint N Δ ι (R.points.symm x) =
      compactifiedQuotientMap bottom_le (arithmeticPoint N ⊥ ι u) := by
    rw [hu,compactifiedQuotientMap_ofQuotient]
    exact hz
  have hn := point_isOver p u hu
  obtain ⟨w,hw⟩ := interior_of_over ι' hn
  have hj := on_j hn hw
  refine ⟨w,?_,?_⟩
  · have he' := (over_iff ι' _ _).mp ((over_iff ι _ _).mpr he)
    rw [Weighted.realize,Function.comp_apply,he',hw,compactifiedQuotientMap_ofQuotient]
    rfl
  by_cases hN : 2 ≤ N
  · obtain ⟨P,hP,hs,he⟩ := representative p
    refine presentation_of_powers hN Δ hj P hP hs ?_
    intro d hd h₀
    obtain ⟨hm,hv⟩ := power_eval hN h u hu p.iso P he d hd h₀
    have he' := on_value _ _ hw _ hm
    have hw₀ : den d (curve w) ≠ 0 := by
      obtain ⟨e⟩ := Change.exists_of_j (U := V.map ι'.toRingHom) (V := curve w)
        (by rw [map_j, hj]; rfl)
      intro hw'
      have hi := den_map d V ι'.toRingHom
      rw [← e.eq, den_change d hd, hw', mul_zero] at hi
      exact h₀ (ι'.injective (hi.symm.trans (map_zero ι').symm))
    rw [power_value hN h' w d hd hw₀,hv] at he'
    exact (OnePoint.coe_injective he').symm
  · exact level_one (by have := NeZero.pos N; omega) hj

theorem moduli_independent (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)
    (h : Compatible ι κ) (h' : Compatible ι' κ) :
    moduli R hs J ι = moduli R hs J ι' := by
  ext1 a
  refine Quotient.inductionOn a (fun b => Subtype.ext ?_)
  exact (represents_unique R hs ι' b.mark).unique
    (represents_independent R h h' (pairPoint_spec R hs ι b)) (pairPoint_spec R hs ι' b)

end Paper60.Weber
