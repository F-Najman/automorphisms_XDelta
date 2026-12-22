import P56Realization
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

/-! Passage from cusps and marked stabilizers on algebraic points to the
orbifold criterion on all complex points. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Criterion

open Paper60.OggPort Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.Weighted
open Paper60.OneCorrespondence Paper60.SectionThree
open TauCeti.RiemannSurface
open scoped MatrixGroups Manifold Classical

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "X" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open NeronModelInfra
variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver Arithmetic.base R.model.toBase

open Paper60.Weber MulAction Subgroup Subgroup.CompactifiedQuotient
open TauCeti.ModularGroup
open scoped UpperHalfPlane Modular
attribute [local instance high] RatFunc.instAlgebraOfPolynomial

variable (ι : Qbar →ₐ[ℚ] ℂ)
local notation "r" => Weighted.realize ι R
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))
local notation "oz" => (fun τ : ℍ => Nat.card (stabilizer G τ))
local notation "om" => (fun τ : ℍ => (Quotient.mk'' τ : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ))
variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)

theorem points_surjective (u : CurveAut R) : Function.Surjective (points R u) := by
  rw [points_pull]
  intro y
  obtain ⟨P,rfl⟩ := R.points.surjective y
  refine ⟨R.points ((push (pull R u))⁻¹ • P),?_⟩
  rw [action_points,smul_inv_smul]

theorem over_infinity_iff (x : Pt) :
    R.OverInfinity J x ↔ ∃ c, r x = ofCusp c := by
  obtain ⟨P,rfl⟩ := R.points.surjective x
  rw [R.overInfinity_iff, isArithmeticCusp_iff N Δ ι]
  simp only [Weighted.realize, Function.comp_apply, Equiv.symm_apply_apply]

theorem cusp_in_range (c : (G).CuspOrbit) : ofCusp c ∈ Set.range r := by
  refine ⟨R.points (cuspPlace N Δ ι c),?_⟩
  simp only [Weighted.realize, Function.comp_apply, Equiv.symm_apply_apply, arithmeticPoint_cuspPlace]

private theorem j_orbit {z w : ℍ} (h : om z = om w) :
    TauCeti.ModularForm.j z = TauCeti.ModularForm.j w := by
  obtain ⟨g,hg⟩ := orbitRel_apply.mp (Quotient.exact h)
  rw [← hg, TauCeti.ModularForm.j_smul_SL2Z]

theorem algebraic_j_in_range {z : ℍ} {a : Qbar} (hj : TauCeti.ModularForm.j z = ι a) :
    qG z ∈ Set.range r := by
  obtain ⟨P,hP⟩ := point_exists (N := N) (Δ := Δ) ((curve_j z).trans hj)
  refine ⟨R.points P, ?_⟩
  simpa only [Weighted.realize, Function.comp_apply, Equiv.symm_apply_apply] using hP

include hs in
/-- Both elliptic orbits of the full modular group have algebraic j,
so a point outside the geometric image has projective order one. -/
theorem order_of_not_geometric {z : ℍ} (h : qG z ∉ Set.range r) : oz z = 1 := by
  have hi : om z ≠ om UpperHalfPlane.I := by
    intro he
    apply h
    apply algebraic_j_in_range R ι (a := 1728)
    rw [j_orbit he, TauCeti.ModularForm.j_I]
    exact (map_ofNat ι 1728).symm
  have hr : om z ≠ om UpperHalfPlane.ρ := by
    intro he
    apply h
    apply algebraic_j_in_range R ι (a := 0)
    rw [j_orbit he, TauCeti.ModularForm.j_ρ, map_zero]
  have he := aut_card_projective hs z
  rw [Weighted.aut_card hs] at he
  let f : stabilizer ΓΔ z → stabilizer SL(2, ℤ) z := fun a => ⟨a.val.val,a.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (fun t : stabilizer SL(2, ℤ) z => t.val) he))
  have hu := Nat.card_le_card_of_injective f hf
  rw [card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ z hi hr] at hu
  have hl : 0 < Nat.card (stabilizer G z) := Nat.card_pos
  dsimp only
  omega

/-- At every geometric noncusp the marked isomorphism class recovers
the analytic order, for any upper-half-plane representative. -/
theorem marked_order {z : ℍ} {x : Pt} (hz : r x = qG z) :
    ∃ A : Pair N Δ, (moduli R hs J ι A.cls).val = x ∧ A.order = oz z := by
  obtain ⟨a,s,_,⟨p⟩⟩ := model_at R ι x hz
  let A : Pair N Δ := ⟨fibre a,inferInstance,s⟩
  refine ⟨A,?_,order_eq hs A p⟩
  rw [moduli_apply]
  exact (represents_unique R hs ι A.mark).unique
    (pairPoint_spec R hs ι A) ⟨z,hz,⟨p⟩⟩

private theorem range_iff {u : CurveAut R} {v : Analytic.Aut ΓΔ}
    (hv : AnalyticAutDescends N Δ ι v (pull R u)) (x : X) :
    v x ∈ Set.range r ↔ x ∈ Set.range r := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨p,rfl⟩ := points_surjective R u y
    exact ⟨p,v.injective ((points_descend R ι hv p).symm.trans hy)⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,points_descend R ι hv p⟩

/-- The arithmetic form of the lifting implication in Lemma 5.1. -/
theorem modular_of_cusps_orders (u : CurveAut R)
    (hc : ∀ x : Pt, R.OverInfinity J (points R u x) ↔ R.OverInfinity J x)
    (ho : ∀ A B : Pair N Δ,
      points R u (moduli R hs J ι A.cls).val = (moduli R hs J ι B.cls).val → B.order = A.order) :
    Modular R ι u := by
  obtain ⟨v,hv⟩ := exists_analyticAutDescends N Δ ι (pull R u)
  suffices Analytic.IsModular v by
    obtain ⟨g,hg⟩ := this
    exact ⟨g, hg.symm ▸ hv⟩
  apply Paper60.modular_of_preserves_cusps_and_orders N Δ hs v
  · intro x
    by_cases hx : x ∈ Set.range r
    · obtain ⟨p,rfl⟩ := hx
      rw [← points_descend R ι hv, ← over_infinity_iff R ι J, ← over_infinity_iff R ι J, hc]
    · constructor
      · rintro ⟨c,h⟩
        exact (hx ((range_iff R ι hv x).mp (h.symm ▸ cusp_in_range R ι c))).elim
      · rintro ⟨c,rfl⟩
        exact (hx (cusp_in_range R ι c)).elim
  · intro z w hw
    by_cases hz : qG z ∈ Set.range r
    · obtain ⟨p,hp⟩ := hz
      have hq : r (points R u p) = qG w := (points_descend R ι hv p).trans
        ((congrArg v hp).trans hw)
      obtain ⟨A,hA,hz⟩ := marked_order R ι hs J hp
      obtain ⟨B,hB,hw'⟩ := marked_order R ι hs J hq
      exact hz.symm.trans ((ho A B (by rw [hA,hB])).symm.trans hw')
    · have hq : qG w ∉ Set.range r := by
        dsimp only
        rw [← hw,range_iff R ι hv]
        exact hz
      exact (order_of_not_geometric R ι hs hz).trans (order_of_not_geometric R ι hs hq).symm

end
end Paper60.Criterion
