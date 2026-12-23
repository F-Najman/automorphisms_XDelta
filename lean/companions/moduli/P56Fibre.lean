import P56Orbifold

/-! The two ramification indices on a finite j-fibre. The divisor of
j − a has coefficient equal to the full stabilizer order divided by the
marked order. This calculation uses the geometric point itself. -/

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

open Paper60.Descent Matrix.SpecialLinearGroup MeromorphicFunction
open private complexFourierEmbedding_constants complexFourierPlaceLift_ord from CheckPicardCoefficientExtension
local notation "Pa" => Place Qbar Fa
local notation "F₀" => xHFunctionField N Δ
local notation "E" => analyticFourierEquiv N Δ
open private projectiveGroup_le_levelOne from CheckAnalyticFieldComparison
open private stabilizer_card from WeightedBranches
local notation "φ" => compactifiedQuotientMap (projectiveGroup_le_levelOne N Δ)

omit [NeZero N] in
private theorem analyticJ_function :
    ⇑(analyticJ N Δ) = jSphere ∘ φ := by
  funext x
  rw [analyticJ, compactifiedQuotientComap_apply, coe_jMeromorphicFunction]
  rfl

omit [NeZero N] in
theorem j_multiplicity (z : ℍ) :
    localMultiplicity (analyticJ N Δ) (qG z) =
      ellipticRamificationIndex (projectiveGroup_le_levelOne N Δ) z := by
  have h (x : psl2zToPSL2R.range.CompactifiedQuotient) : localMultiplicity jSphere x = 1 := by
    have hu := localMultiplicity_le_degree jFiniteHolomorphicMap x
    have hl := localMultiplicity_pos jFiniteHolomorphicMap x
    rw [coe_jFiniteHolomorphicMap, degree_jSphere] at hu
    rw [coe_jFiniteHolomorphicMap] at hl
    exact Nat.le_antisymm hu hl
  rw [analyticJ_function, localMultiplicity_comp_of_eventually_mdifferentiableAt
    (Filter.Eventually.of_forall mdifferentiable_jSphere)
    (Filter.Eventually.of_forall (mdifferentiable_compactifiedQuotientMap _)), h, one_mul]
  exact localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex _ z

theorem j_valuation {P : Pa} {a : Qbar} (ha : IsOver N Δ a P)
    {z : ℍ} (hz : arithmeticPoint N Δ ι P = qG z) :
    P.ord (jBar N Δ - algebraMap Qbar Fa a) =
      (localMultiplicity (analyticJ N Δ) (qG z) : ℤ) := by
  have hv : analyticJ N Δ (qG z) = (ι a : OnePoint ℂ) := by
    rw [analyticJ_function, Function.comp_apply, compactifiedQuotientMap_ofQuotient,
      jSphere_ofQuotient, ← on_j ha hz, curve_j]
    rfl
  have hn : ∃ x y, analyticJ N Δ x ≠ analyticJ N Δ y := by
    refine ⟨qG z, ofCusp ((gammaDelta N Δ).cuspOrbitOfSL2Z 1),?_⟩
    rw [hv, analyticJ_function, Function.comp_apply, compactifiedQuotientMap_ofCusp, jSphere_ofCusp]
    exact OnePoint.coe_ne_infty _
  have he := complexFourierPlaceLift_ord ι F₀ (intermediateFourierFieldGenerators N Δ) P
    (arithmeticJ N Δ - algebraMap Qbar Fa a)
  rw [← arithmeticPoint_spec N Δ ι P, hz, map_sub, arithmeticJ_complex,
    complexFourierEmbedding_constants, ← AlgEquiv.commutes E, ← map_sub,
    analyticToNativePlaceEquiv_ord, ord_place, order_sub_algebraMap_eq_localMultiplicity hn hv] at he
  rw [RationalCurve.jBar_eq]
  exact he.symm

/-- At the same place as the finite-fibre calculation, the j-map index
times the projective marked stabilizer order is the full stabilizer order. -/
theorem fibre_index {P : Pa} {a : Qbar} (ha : IsOver N Δ a P)
    {z : ℍ} (hz : arithmeticPoint N Δ ι P = qG z) :
    (Nat.card (stabilizer G z) : ℤ) * P.ord (jBar N Δ - algebraMap Qbar Fa a) =
      (Nat.card (stabilizer psl2zToPSL2R.range z) : ℤ) := by
  rw [j_valuation ι ha hz, j_multiplicity, ← Nat.cast_mul, card_stabilizer_mul_ellipticRamificationIndex]

private theorem full_card (z : ℍ) :
    Nat.card (stabilizer SL(2, ℤ) z) = 2 * Nat.card (stabilizer psl2zToPSL2R.range z) := by
  let T := (⊤ : Subgroup SL(2, ℤ))
  let e : stabilizer T z ≃ stabilizer SL(2, ℤ) z :=
    ⟨fun g => ⟨g.val.val, g.property⟩, fun g => ⟨⟨g.val, trivial⟩, g.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr e, stabilizer_card (show (-1 : SL(2, ℤ)) ∈ T from trivial),
    Analytic.projectiveGroup, show T = ⊤ from rfl, ← MonoidHom.range_eq_map,
    TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R]

private theorem orbit_of_j {z w : ℍ} (h : TauCeti.ModularForm.j z = TauCeti.ModularForm.j w) :
    om z = om w := by
  have he : ofQuotient (Γ := psl2zToPSL2R.range) (Quotient.mk'' z) =
      ofQuotient (Quotient.mk'' w) := by
    apply (show Function.Injective (⇑jBiholomorph) from jBiholomorph.injective)
    rw [coe_jBiholomorph, jSphere_ofQuotient, jSphere_ofQuotient]
    exact congrArg (fun x : ℂ => (x : OnePoint ℂ)) h
  have hrel := Quotient.exact (ofQuotient_injective he)
  rw [← TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R, MonoidHom.range_eq_map] at hrel
  obtain ⟨g,_,hg⟩ := (⊤ : Subgroup SL(2, ℤ)).orbitRel_map_sl2zToPSL2R_iff.mp hrel
  exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g,hg⟩))

open private j_orbit from P56Orbifold

/-- Order of the effective stabilizer on the full modular curve. -/
def fullOrder (a : Qbar) : ℕ := if a = 0 then 3 else if a = 1728 then 2 else 1

theorem full_order {z : ℍ} {a : Qbar} (hj : TauCeti.ModularForm.j z = ι a) :
    Nat.card (stabilizer psl2zToPSL2R.range z) = fullOrder a := by
  have hc := full_card z
  have hinj : Function.Injective ι := ι.injective
  have ei : ι 1728 = 1728 := map_ofNat ι 1728
  have hi : om z = om UpperHalfPlane.I ↔ a = 1728 := by
    rw [← hinj.eq_iff, ei, ← hj, ← TauCeti.ModularForm.j_I]
    exact ⟨j_orbit, orbit_of_j⟩
  have hr : om z = om UpperHalfPlane.ρ ↔ a = 0 := by
    rw [← hinj.eq_iff, map_zero, ← hj, ← TauCeti.ModularForm.j_ρ]
    exact ⟨j_orbit, orbit_of_j⟩
  unfold fullOrder
  split_ifs with h0 h1
  · rw [card_stabilizer_of_orbit_eq_ρ (hr.mpr h0)] at hc
    omega
  · rw [card_stabilizer_of_orbit_eq_I (hi.mpr h1)] at hc
    omega
  · rw [card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ z (mt hi.mp h1) (mt hr.mp h0)] at hc
    omega

/-- At the point representing A the product of the two indices only
depends on j. This includes both exceptional fibres and level one. -/
theorem marked_j_index (A : Pair N Δ) :
    let P := R.points.symm (moduli R hs J ι A.cls).val
    (A.order : ℤ) * P.ord (jBar N Δ - algebraMap Qbar Fa A.E.j) = (fullOrder A.E.j : ℤ) := by
  rw [moduli_apply]
  obtain ⟨z,hz,⟨p⟩⟩ := pairPoint_spec R hs ι A
  have ha := (R.hasJ_iff_isOver (R.points.symm (pairPoint R hs ι A)) A.E.j).mp
    (by rw [Equiv.apply_symm_apply]; exact pairPoint_j R hs ι A)
  have he := (curve_j z).symm.trans (on_j ha hz)
  dsimp only
  rw [order_eq hs A p, fibre_index ι ha hz, full_order ι he]

/-- Use a place in Claude's finite-fibre type. The representative,
analytic point, marked stabilizer, and j-index all refer to this place. -/
theorem finite_fibre {a : Qbar} (v : PlaceOver N Δ a) :
    ∃ (A : Pair N Δ) (z : ℍ), (moduli R hs J ι A.cls).val = (R.finiteFibre a v).val ∧
      A.E.j = a ∧ arithmeticPoint N Δ ι v.val = qG z ∧ A.order = oz z ∧
      (A.order : ℤ) * v.val.ord (jBar N Δ - algebraMap Qbar Fa a) = (fullOrder a : ℤ) := by
  obtain ⟨z,hz⟩ := interior_of_over ι v.property
  have hj := on_j v.property hz
  obtain ⟨s,⟨p⟩⟩ := presentation_exists Δ hj
  let A : Pair N Δ := ⟨fibre a,inferInstance,s⟩
  have hr : r (R.points v.val) = qG z := by
    simpa only [Weighted.realize, Function.comp_apply, Equiv.symm_apply_apply] using hz
  refine ⟨A,z,?_,fibre_j a,hz,order_eq hs A p,?_⟩
  · rw [moduli_apply]
    exact (represents_unique R hs ι A.mark).unique
      (pairPoint_spec R hs ι A) (show Represents R ι (R.points v.val) A.mark from ⟨z,hr,⟨p⟩⟩)
  · rw [order_eq hs A p, fibre_index ι v.property hz, full_order ι ((curve_j z).symm.trans hj)]

end
end Paper60.Criterion
