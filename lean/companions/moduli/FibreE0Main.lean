import FibreRadHelpers
import FibreExcCoeff
import FibreForgetFibre
import FibreE0

/-!
# The fibre over `j = 0`

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item E4 of
`queue/HANDOFF.md`.

`fibre_0_core`: let `E^ex_0 : Y² = X³ - 2·1728⁴` (the reduction of the good model at `j = 0`, an
explicit curve with `j = 0`) and `β (x, y) = (q x, y)` its automorphism of order 3 (`q` a primitive
cube root of unity). There is a map `π` from the places of `F_H` over `j = 0` to the markings of
`E^ex_0` inducing a bijection onto the markings modulo `β`.

The proof follows `fibre_1728_core` with `L = ℚbar(X)(E[M], w)`, `w⁶ = X`: the stabilizer `D` of
`W₀` moves `w` to `ζ w` (`ζ⁶ = 1`), acts on reduced points by `(x, y) ↦ (ζ² x, ζ³ y)`, and
`σ ↦ ζ` is a bijection `D ≅ μ₆` since `|D| = ord_{W₀}(X) ≥ 6`. On markings `μ₆` acts through
`⟨β⟩` because `-1` acts trivially.
-/

set_option autoImplicit false
set_option maxHeartbeats 6400000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
  Paper60.OggPort

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq image_orb exists_of_mem_Hpm val_one_nsmul
    mem_Hpm_of_mem neg_one_mem_Hpm val_mul_nsmul val_neg_one_nsmul nsmul_val_nsmul_eq_zero)
open P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD
  (c₄_ne_zero_of_transcendental_j c₆_ne_zero_of_transcendental_j)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

theorem Eex0_baseChange : Eex0.baseChange ℚbar = Eex0 := by
  change Eex0.map (algebraMap ℚbar ℚbar) = _
  rw [Algebra.algebraMap_self, WeierstrassCurve.map_id]

instance : (Eex0.baseChange ℚbar).IsElliptic := by
  rw [Eex0_baseChange]
  exact ⟨isUnit_iff_ne_zero.mpr Eex0_Δ⟩

instance : Eex0.IsElliptic := ⟨isUnit_iff_ne_zero.mpr Eex0_Δ⟩

/-- `±Q` have the same class. -/
theorem orb_neg_eq0 {A : Type*} [AddCommGroup A] {M : ℕ} [NeZero M] (H : Subgroup (ZMod M)ˣ)
    {Q : A} (hQ : M • Q = 0) : orb H (-Q) = orb H Q := by
  apply orb_eq_of_mem H hQ
  refine ⟨-1, neg_one_mem_Hpm H, ?_⟩
  rw [Units.val_neg, Units.val_one, val_neg_one_nsmul hQ]

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
/-- The properties of the fibre map `π` over `j = 0` and of `β` proved in `fibre_0_core`:
coordinates of `β`, the bijection modulo `β`, the weights, the specialization of the exceptional
polynomials (`FibreExcCoeff`), and their specialization along `F_{H'} ⊆ F_H`. -/
abbrev Exc0Data (hM2 : 2 ≤ M)
    (β : (Eex0.baseChange ℚbar).toAffine.Point ≃+ (Eex0.baseChange ℚbar).toAffine.Point)
    (π : PlaceOver M H 0 → XH (Eex0.baseChange ℚbar).toAffine.Point M H) : Prop :=
  (∃ q : ℚbar, q ^ 3 = 1 ∧ q ≠ 1 ∧
    ∀ (x y : ℚbar) (hxy : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
      ∃ h', β (.some x y hxy) = .some (q * x) y h') ∧
  (∀ P, β (β (β P)) = P) ∧
  (∀ v v' : PlaceOver M H 0, (π v' = π v ∨ π v' = markingMap H β (π v) ∨
      π v' = markingMap H β (markingMap H β (π v))) → v = v') ∧
  (∀ s : XH (Eex0.baseChange ℚbar).toAffine.Point M H,
    ∃ v, π v = s ∨ π v = markingMap H β s ∨ π v = markingMap H β (markingMap H β s)) ∧
  (∀ v : PlaceOver M H 0,
    v.1.ord (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) 0) =
      if markingMap H β (π v) = π v then 1 else 3) ∧
  ∀ v : PlaceOver M H 0, ∃ (Q : (Eex0.baseChange ℚbar).toAffine.Point) (hQ : addOrderOf Q = M),
    π v = ⟨orb H Q, Q, hQ, rfl⟩ ∧ v.1.IsRational ∧
    (∀ (e : (ZMod M)ˣ) (n : ℕ), (excPoly0 M H κ hM2 e).coeff n ∈ v.1.toValuationSubring ∧
      v.1.evalAt ((excPoly0 M H κ hM2 e).coeff n) =
        (powMarkPoly M H 3 ((e : ZMod M).val • Q)).coeff n) ∧
    ∀ (H' : Subgroup (ZMod M)ˣ) (h : H ≤ H'),
      IsOver M H' 0 (v.1.restrictAlong (forgetBar M h) (forgetBar_isIntegral M κ hM2 h)) ∧
      ∀ n, (excPoly0 M H' κ hM2 1).coeff n ∈
          (v.1.restrictAlong (forgetBar M h) (forgetBar_isIntegral M κ hM2 h)).toValuationSubring ∧
        (v.1.restrictAlong (forgetBar M h) (forgetBar_isIntegral M κ hM2 h)).evalAt
          ((excPoly0 M H' κ hM2 1).coeff n) = (powMarkPoly M H' 3 Q).coeff n

open scoped Classical in
include κ in
/-- **E4. The fibre over `j = 0`.** -/
theorem fibre_0_core (hM2 : 2 ≤ M) :
    ∃ (β : (Eex0.baseChange ℚbar).toAffine.Point ≃+ (Eex0.baseChange ℚbar).toAffine.Point)
      (π : PlaceOver M H 0 → XH (Eex0.baseChange ℚbar).toAffine.Point M H),
      Exc0Data M H κ hM2 β π := by
  obtain ⟨restr, ψ₁, Φ, hr, hweb, hsep, hres, ha, hj, hfield, hbar⟩ :=
    generic_marked_field_bar M H κ hM2
  haveI : CharZero Ogen := charZero_of_injective_algebraMap (algebraMap ℚbar Ogen).injective
  have hjX : algebraMap BaseJ Ogen genericCurve.j = algebraMap Kgen Ogen RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply BaseJ Kgen Ogen, generic_j]
  have hjtr : Transcendental ℚbar (genericCurve.baseChange Ogen).j := by
    change Transcendental ℚbar (genericCurve.map (algebraMap BaseJ Ogen)).j
    rw [WeierstrassCurve.map_j, hjX]
    exact (transcendental_algebraMap_iff (algebraMap Kgen Ogen).injective).2 RatFunc.transcendental_X
  have hc₆ : (genericCurve.baseChange Ogen).c₆ ≠ 0 := c₆_ne_zero_of_transcendental_j _ hjtr
  obtain ⟨wg, -, hwg, -, -⟩ := exists_twisted_orbit_coeff M H κ hM2
  set c := orbitCoeff M H κ hM2 with hcdef
  have hcoeffΦ : ∀ (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M) n,
      (Φ ⟨orb H P, P, hP, rfl⟩).1 (c n) = (orbitPoly genericCurve M H P).coeff n := by
    intro P hP n
    have hmap : (∏ u : H, (Polynomial.X - Polynomial.C (wg (u : (ZMod M)ˣ)))).map
        ((ψ₁ P : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+* Ogen)) =
        orbitPoly genericCurve M H P := by
      unfold orbitPoly
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      obtain ⟨a', b, h, hPa, hra⟩ := hweb P hP u (wg u) (hwg u)
      rw [hPa, weberValue_some, eq_div_iff hc₆, mul_comm]
      exact hra.symm
    rw [hres P hP (c n) _ (orbitCoeffSeries_eq M H κ wg hwg n), ← hmap, Polynomial.coeff_map]
    rfl
  obtain ⟨-, -, -, hgen⟩ := orbitCoeff_spec M H κ hM2
  have hjBar : ∀ y : xHFunctionFieldBar M H, (y : LaurentSeries ℚbar) = jqModC ℚbar →
      y = jBar M H := fun y hy => Subtype.ext hy
  -- The field `L`.
  set p := p0 with hp
  have horbitR : ∀ P' : (genericCurve.baseChange (MR M p)).toAffine.Point,
      orbitPoly genericCurve M H (Point.map (inclBR M p) P') =
        (orbitPolyW M H (genericCurve.baseChange (MR M p)) P').map
          (inclBR M p : MR M p →+* Ogen) := by
    intro P'
    rw [orbitPoly_eq_orbitPolyW, orbitPolyW_map]
  have hφmemR : ∀ (s : XH (genericCurve.baseChange Ogen).toAffine.Point M H) f,
      (Φ s).1 f ∈ fieldMR M p := by
    intro s f
    obtain ⟨P, hP, hsP⟩ := s.2
    have hseq : s = ⟨orb H P, P, hP, rfl⟩ := Subtype.ext hsP
    have hle : (Φ s).1.fieldRange ≤ (fieldMR M p).restrictScalars ℚbar := by
      rw [AlgHom.fieldRange_eq_map, ← hgen, IntermediateField.adjoin_map,
        IntermediateField.adjoin_le_iff]
      rintro _ ⟨g, hg, rfl⟩
      rcases hg with rfl | ⟨n, rfl⟩
      · show (Φ s).1 (jBar M H) ∈ fieldMR M p
        rw [(Φ s).2 _ rfl, hjX]
        exact (fieldMR M p).algebraMap_mem _
      · show (Φ s).1 (c n) ∈ fieldMR M p
        obtain ⟨P', hP'⟩ := exists_preimage_MR M p P (nsmul_of_addOrderOf_eq hP)
        rw [hseq, hcoeffΦ P hP n, ← hP', horbitR, Polynomial.coeff_map]
        exact SetLike.coe_mem _
    exact hle ⟨f, rfl⟩
  have hclass : ∀ ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p, ψ (jBar M H) = tR M p →
      ∃ (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M),
        (Φ ⟨orb H P, P, hP, rfl⟩).1 = (inclQR M p).comp ψ := by
    intro ψ hψ
    have hcond : ∀ y : xHFunctionFieldBar M H, (y : LaurentSeries ℚbar) = jqModC ℚbar →
        (inclQR M p).comp ψ y = algebraMap BaseJ Ogen genericCurve.j := by
      intro y hy
      rw [hjBar y hy, AlgHom.comp_apply, hψ, hjX]
      rfl
    set s := Φ.symm ⟨(inclQR M p).comp ψ, hcond⟩ with hsdef
    have hs := s.2.choose_spec
    refine ⟨s.2.choose, hs.1, ?_⟩
    have hseq : (⟨orb H s.2.choose, s.2.choose, hs.1, rfl⟩ :
        XH (genericCurve.baseChange Ogen).toAffine.Point M H) = s := Subtype.ext hs.2.symm
    rw [hseq, hsdef, Equiv.apply_symm_apply]
  have hcoeffψ : ∀ (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p)
      (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M),
      (Φ ⟨orb H P, P, hP, rfl⟩).1 = (inclQR M p).comp ψ →
      ∀ P' : (genericCurve.baseChange (MR M p)).toAffine.Point,
        Point.map (inclBR M p) P' = P →
        ∀ n, ψ (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p)) P').coeff n := by
    intro ψ P hP hΦψ P' hP' n
    apply (inclBR M p).injective
    show inclBR M p (ψ (c n)) = inclBR M p _
    have h1 : inclBR M p (ψ (c n)) = (Φ ⟨orb H P, P, hP, rfl⟩).1 (c n) := by
      rw [hΦψ]
      rfl
    rw [h1, hcoeffΦ P hP n, ← hP', horbitR, Polynomial.coeff_map]
    rfl
  have hcoeffΦe : ∀ (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M)
      (e : (ZMod M)ˣ) n, (Φ ⟨orb H P, P, hP, rfl⟩).1 (shiftCoeff M H κ hM2 e n) =
        (orbitPoly genericCurve M H ((e : ZMod M).val • P)).coeff n := by
    intro P hP e n
    have hP0 := nsmul_of_addOrderOf_eq hP
    have hmap : (∏ u : H, (Polynomial.X - Polynomial.C (wg ((u : (ZMod M)ˣ) * e)))).map
        ((ψ₁ P : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+* Ogen)) =
        orbitPoly genericCurve M H ((e : ZMod M).val • P) := by
      unfold orbitPoly
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      obtain ⟨a', b, h, hPa, hra⟩ := hweb P hP ((u : (ZMod M)ˣ) * e) (wg _) (hwg _)
      rw [Units.val_mul, val_mul_nsmul hP0] at hPa
      rw [hPa, weberValue_some, eq_div_iff hc₆, mul_comm]
      exact hra.symm
    rw [hres P hP (shiftCoeff M H κ hM2 e n) _ (shiftCoeffSeries_eq M H κ wg hwg e n), ← hmap,
      Polynomial.coeff_map]
    rfl
  have hcoeffψe : ∀ (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p)
      (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M),
      (Φ ⟨orb H P, P, hP, rfl⟩).1 = (inclQR M p).comp ψ →
      ∀ P' : (genericCurve.baseChange (MR M p)).toAffine.Point,
        Point.map (inclBR M p) P' = P →
        ∀ (e : (ZMod M)ˣ) n, ψ (shiftCoeff M H κ hM2 e n) =
          (orbitPolyW M H (genericCurve.baseChange (MR M p)) ((e : ZMod M).val • P')).coeff n := by
    intro ψ P hP hΦψ P' hP' e n
    apply (inclBR M p).injective
    show inclBR M p (ψ (shiftCoeff M H κ hM2 e n)) = inclBR M p _
    have h1 : inclBR M p (ψ (shiftCoeff M H κ hM2 e n)) =
        (Φ ⟨orb H P, P, hP, rfl⟩).1 (shiftCoeff M H κ hM2 e n) := by
      rw [hΦψ]
      rfl
    rw [h1, hcoeffΦe P hP e n, ← hP', ← map_nsmul, horbitR, Polynomial.coeff_map]
    rfl
  -- Separation and orbit polynomials over `L`.
  haveI : CharZero (MR M p) :=
    charZero_of_injective_algebraMap (algebraMap ℚbar (MR M p)).injective
  have hjtrL : Transcendental ℚbar (genericCurve.baseChange (MR M p)).j := by
    change Transcendental ℚbar (genericCurve.map (algebraMap BaseJ (MR M p))).j
    rw [WeierstrassCurve.map_j]
    have : algebraMap BaseJ (MR M p) genericCurve.j = tR M p := by
      rw [algebraMap_BaseJ_MRG]
      show algebraMap Kgen (MR M p) (algebraMap BaseJ Kgen genericCurve.j) = _
      rw [generic_j]
      rfl
    rw [this]
    intro halg
    apply RatFunc.transcendental_X (K := ℚbar)
    exact (isAlgebraic_algebraMap_iff (algebraMap Kgen (MR M p)).injective).1 halg
  have hc₄L : (genericCurve.baseChange (MR M p)).c₄ ≠ 0 := c₄_ne_zero_of_transcendental_j _ hjtrL
  have hc₆L : (genericCurve.baseChange (MR M p)).c₆ ≠ 0 := c₆_ne_zero_of_transcendental_j _ hjtrL
  have hsepL : ∀ A' B' : (genericCurve.baseChange (MR M p)).toAffine.Point,
      addOrderOf A' = M → addOrderOf B' = M →
      orbitPolyW M H (genericCurve.baseChange (MR M p)) A' =
        orbitPolyW M H (genericCurve.baseChange (MR M p)) B' → B' ∈ orb H A' := by
    intro A' B' hA hB h
    rw [← orbitPoly_eq_orbitPolyW, ← orbitPoly_eq_orbitPolyW] at h
    exact mem_orb_of_orbitPoly_eq genericCurve M H hM2 hc₄L hc₆L hA hB h
  have hpolyL : ∀ A' B' : (genericCurve.baseChange (MR M p)).toAffine.Point,
      M • A' = 0 → B' ∈ orb H A' →
      orbitPolyW M H (genericCurve.baseChange (MR M p)) B' =
        orbitPolyW M H (genericCurve.baseChange (MR M p)) A' := by
    intro A' B' hA hB
    rw [← orbitPoly_eq_orbitPolyW, ← orbitPoly_eq_orbitPolyW]
    exact orbitPoly_eq_of_mem genericCurve M H hA hB
  -- `w`, the place `W₀`, reduction, and `β`.
  obtain ⟨w, hw⟩ := exists_w0 M
  have hw0 := w0_ne_zero w hw
  obtain ⟨W₀, hW₀⟩ := exists_place_overR M p 0
  have hrat := placeR_isRational M p W₀
  obtain ⟨Red, hRedinj, hRedco⟩ := exists_red0 w hw hw0 W₀ hW₀
  obtain ⟨q, hq3, hq1⟩ := exists_cube_root
  have hq0 : q ≠ 0 := by
    rintro rfl
    norm_num at hq3
  have hqq : q ^ 2 + q + 1 = 0 := by
    have h : (q - 1) * (q ^ 2 + q + 1) = 0 := by linear_combination hq3
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hq1)
  set uq : ℚbarˣ := Units.mk0 q hq0 with huq
  have hu2 : ((uq⁻¹ : ℚbarˣ) : ℚbar) ^ 2 = q := by
    rw [Units.val_inv_eq_inv_val, huq, Units.val_mk0, inv_pow]
    exact inv_eq_of_mul_eq_one_right (by linear_combination hq3)
  have hu3 : ((uq⁻¹ : ℚbarˣ) : ℚbar) ^ 3 = 1 := by
    rw [Units.val_inv_eq_inv_val, huq, Units.val_mk0, inv_pow, hq3, inv_one]
  have hu6 : ((uq⁻¹ : ℚbarˣ) : ℚbar) ^ 6 = 1 := by
    rw [show ((uq⁻¹ : ℚbarˣ) : ℚbar) ^ 6 = (((uq⁻¹ : ℚbarˣ) : ℚbar) ^ 3) ^ 2 by ring, hu3,
      one_pow]
  have hβW : (⟨uq, 0, 0, 0⟩ : VariableChange ℚbar) • Eex0.baseChange ℚbar =
      Eex0.baseChange ℚbar := by
    rw [Eex0_baseChange]
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [variableChange_a₁, Eex0]
    · simp [variableChange_a₂, Eex0]
    · simp [variableChange_a₃, Eex0]
    · simp [variableChange_a₄, Eex0]
    · rw [variableChange_a₆]
      simp only [Eex0, zero_mul, mul_zero, sub_zero, add_zero]
      rw [hu6]
      ring
  obtain ⟨β, hβ⟩ := exists_scaleAut _ uq hβW
  have hβc : ∀ (x y : ℚbar) (hxy : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
      ∃ h', β (.some x y hxy) = .some (q * x) y h' := by
    intro x y hxy
    obtain ⟨h', hh'⟩ := hβ x y hxy
    have h'' := h'
    rw [hu2, hu3, one_mul] at h''
    refine ⟨h'', ?_⟩
    rw [hh']
    congr 1
    · rw [hu2]
    · rw [hu3, one_mul]
  have hnegEex : ∀ (x y : ℚbar) (hxy : (Eex0.baseChange ℚbar).toAffine.Nonsingular x y),
      ∃ h', -(Point.some x y hxy : (Eex0.baseChange ℚbar).toAffine.Point) = .some x (-y) h' := by
    intro x y hxy
    rw [Point.neg_some]
    refine ⟨?_, ?_⟩
    · have := (Affine.nonsingular_neg (W' := (Eex0.baseChange ℚbar).toAffine) x y).mpr hxy
      have hny : (Eex0.baseChange ℚbar).toAffine.negY x y = -y := by
        rw [Eex0_baseChange]
        simp [Affine.negY, Eex0]
      rwa [hny] at this
    · congr 1
      rw [Eex0_baseChange]
      simp [Affine.negY, Eex0]
  have hβββ : ∀ P, β (β (β P)) = P := by
    intro P
    cases P with
    | zero => show β (β (β 0)) = 0; simp
    | some x y hxy =>
      obtain ⟨h1, hh1⟩ := hβc x y hxy
      rw [hh1]
      obtain ⟨h2, hh2⟩ := hβc _ _ h1
      rw [hh2]
      obtain ⟨h3, hh3⟩ := hβc _ _ h2
      rw [hh3]
      congr 1
      linear_combination x * hq3
  have himg : ∀ R, β '' orb H R = orb H (β R) := fun R => image_orb H β.toAddMonoidHom R
  -- FLT's description of the places over `0`.
  obtain ⟨hfin, hgal⟩ := tR_finiteDimensional_isGalois M p
  obtain ⟨P₀, hP₀⟩ := exists_addOrderOf_generic M κ hM2
  let s₀ : XH (genericCurve.baseChange Ogen).toAffine.Point M H := ⟨orb H P₀, P₀, hP₀, rfl⟩
  have hjt : ∀ s : XH (genericCurve.baseChange Ogen).toAffine.Point M H,
      mkψR M H p (Φ s).1 (hφmemR s) (jBar M H) = tR M p := by
    intro s
    apply Subtype.ext
    show (Φ s).1 (jBar M H) = algebraMap Kgen Ogen RatFunc.X
    rw [(Φ s).2 _ rfl, hjX]
  obtain ⟨hcard, hover, hall, hiff, hord5⟩ := Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois ℚbar
    (jBar M H) (tR M p) 0 (mkψR M H p (Φ s₀).1 (hφmemR s₀)) (hjt s₀) hfin hgal
    (embedding_isIntegralR M H p) W₀ hW₀
  -- The action of the stabilizer on reduced points.
  -- The action of the stabilizer on reduced points.
  have hRedσ : ∀ (σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p),
      SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar) • W₀ = W₀ →
      ∀ (ζ : ℚbar), σ w = algebraMap ℚbar (MR M p) ζ * w →
      ∀ (x y : MR M p) (h : (genericCurve.baseChange (MR M p)).toAffine.Nonsingular x y),
        M • (Point.some x y h : (genericCurve.baseChange (MR M p)).toAffine.Point) = 0 →
        ∃ (X Y : ℚbar) (hXY : (Eex0.baseChange ℚbar).toAffine.Nonsingular X Y)
          (h' : (Eex0.baseChange ℚbar).toAffine.Nonsingular (ζ ^ 2 * X) (ζ ^ 3 * Y)),
          Red (.some x y h) = .some X Y hXY ∧
          Red (Point.map (sigmaBG σ) (.some x y h)) = .some (ζ ^ 2 * X) (ζ ^ 3 * Y) h' := by
    intro σ hσ ζ hσw x y h htors
    obtain ⟨hx, hy, h1, e1⟩ := hRedco x y h htors
    obtain ⟨h₂, hmap⟩ : ∃ h₂, Point.map (sigmaBG σ) (Point.some x y h) =
        Point.some (σ x) (σ y) h₂ := ⟨_, Point.map_some _ h⟩
    have htors' : M • (Point.some (σ x) (σ y) h₂ :
        (genericCurve.baseChange (MR M p)).toAffine.Point) = 0 := by
      rw [← hmap, ← map_nsmul, htors, map_zero]
    obtain ⟨hx', hy', h3, e3⟩ := hRedco (σ x) (σ y) h₂ htors'
    have hvx : W₀.evalAt (vcXInv (vc0 w hw0) (σ x)) =
        ζ ^ 2 * W₀.evalAt (vcXInv (vc0 w hw0) x) := by
      rw [vcXInv_sigma0 w hw hw0 σ hσw x]
      have hσmem := evalAt_sigmaG W₀ hrat σ hσ hx
      rw [Place.evalAt_mul_of_mem W₀ hrat (W₀.algebraMap_mem' _) hσmem.1,
        Place.evalAt_algebraMap_eq, hσmem.2]
    have hvy : W₀.evalAt (vcYInv (vc0 w hw0) (σ x) (σ y)) =
        ζ ^ 3 * W₀.evalAt (vcYInv (vc0 w hw0) x y) := by
      rw [vcYInv_sigma0 w hw hw0 σ hσw x y]
      have hσmem := evalAt_sigmaG W₀ hrat σ hσ hy
      rw [Place.evalAt_mul_of_mem W₀ hrat (W₀.algebraMap_mem' _) hσmem.1,
        Place.evalAt_algebraMap_eq, hσmem.2]
    refine ⟨_, _, h1, by rw [← hvx, ← hvy]; exact h3, e1, ?_⟩
    rw [hmap, e3]
    congr 1
  have hcube : ∀ η : ℚbar, η ^ 3 = 1 → η = 1 ∨ η = q ∨ η = q ^ 2 := by
    intro η hη
    have h0 : (η - 1) * (η - q) * (η - q ^ 2) = 0 := by
      linear_combination hη + (η - η ^ 2) * hqq + (η - 1) * hq3
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exact Or.inl (sub_eq_zero.1 h0)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h0))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h0))
  have hζcases : ∀ ζ : ℚbar, ζ ^ 6 = 1 →
      ζ = 1 ∨ ζ = q ∨ ζ = q ^ 2 ∨ ζ = -1 ∨ ζ = -q ∨ ζ = -q ^ 2 := by
    intro ζ hζ
    have h0 : (ζ ^ 3 - 1) * (ζ ^ 3 + 1) = 0 := by linear_combination hζ
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases hcube ζ (sub_eq_zero.1 h0) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · have : (-ζ) ^ 3 = 1 := by linear_combination -h0
      rcases hcube (-ζ) this with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination -h)))))
  have hRσorb : ∀ (σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p),
      SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar) • W₀ = W₀ →
      ∀ P' : (genericCurve.baseChange (MR M p)).toAffine.Point, addOrderOf P' = M →
        orb H (Red (Point.map (sigmaBG σ) P')) = orb H (Red P') ∨
          orb H (Red (Point.map (sigmaBG σ) P')) = orb H (β (Red P')) ∨
          orb H (Red (Point.map (sigmaBG σ) P')) = orb H (β (β (Red P'))) := by
    intro σ hσ P' hP'
    obtain ⟨ζ, hζ6, hσw⟩ := exists_zeta0 w hw hw0 σ
    obtain ⟨x, y, h, rfl⟩ := exists_eq_some_of_addOrderOf genericCurve M hM2 hP'
    obtain ⟨X, Y, hXY, h', e1, e2⟩ := hRedσ σ hσ ζ hσw x y h (nsmul_of_addOrderOf_eq hP')
    have hRtors : M • Red (Point.some x y h) = 0 := by
      rw [← map_nsmul, nsmul_of_addOrderOf_eq hP', map_zero]
    rw [e2, e1]
    rw [e1] at hRtors
    obtain ⟨hb1, hbe1⟩ := hβc X Y hXY
    obtain ⟨hb2, hbe2⟩ := hβc _ _ hb1
    have hb1tors : M • (Point.some (q * X) Y hb1 : (Eex0.baseChange ℚbar).toAffine.Point) = 0 := by
      rw [← hbe1, ← map_nsmul, hRtors, map_zero]
    have hb2tors : M • (Point.some (q * (q * X)) Y hb2 :
        (Eex0.baseChange ℚbar).toAffine.Point) = 0 := by
      rw [← hbe2, ← hbe1, ← map_nsmul, ← map_nsmul, hRtors, map_zero, map_zero]
    rcases hζcases ζ hζ6 with rfl | rfl | rfl | rfl | rfl | rfl
    · left
      congr 2 <;> ring
    · right; right
      rw [hbe1, hbe2]
      congr 2
      · ring
      · rw [hq3, one_mul]
    · right; left
      rw [hbe1]
      congr 2
      · linear_combination (q * X) * hq3
      · linear_combination ((q ^ 3 + 1) * Y) * hq3
    · left
      obtain ⟨hn, hneg⟩ := hnegEex X Y hXY
      have : (Point.some ((-1 : ℚbar) ^ 2 * X) ((-1) ^ 3 * Y) h' :
          (Eex0.baseChange ℚbar).toAffine.Point) = .some X (-Y) hn := by
        congr 1 <;> ring
      rw [this, ← hneg, orb_neg_eq0 H hRtors]
    · right; right
      obtain ⟨hn, hneg⟩ := hnegEex _ _ hb2
      have : (Point.some ((-q) ^ 2 * X) ((-q) ^ 3 * Y) h' :
          (Eex0.baseChange ℚbar).toAffine.Point) = .some (q * (q * X)) (-Y) hn := by
        congr 1
        · ring
        · linear_combination (-Y) * hq3
      rw [this, ← hneg, orb_neg_eq0 H hb2tors, hbe1, hbe2]
    · right; left
      obtain ⟨hn, hneg⟩ := hnegEex _ _ hb1
      have : (Point.some ((-q ^ 2) ^ 2 * X) ((-q ^ 2) ^ 3 * Y) h' :
          (Eex0.baseChange ℚbar).toAffine.Point) = .some (q * X) (-Y) hn := by
        congr 1
        · linear_combination (q * X) * hq3
        · linear_combination (-(q ^ 3 + 1) * Y) * hq3
      rw [this, ← hneg, orb_neg_eq0 H hb1tors, hbe1]
  -- The stabilizer realizes every sixth root of unity.
  have hDη : ∀ η : ℚbar, η ^ 6 = 1 →
      ∃ σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p,
        SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar) • W₀ = W₀ ∧
          σ w = algebraMap ℚbar (MR M p) η * w := by
    intro η hη
    let D := {σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p //
      SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar) • W₀ = W₀}
    have hζex : ∀ σ : D, ∃ ζ : ℚbar, ζ ^ 6 = 1 ∧ σ.1 w = algebraMap ℚbar (MR M p) ζ * w :=
      fun σ => exists_zeta0 w hw hw0 σ.1
    choose ζf hζf6 hζfw using hζex
    have hinjζ : Function.Injective ζf := by
      intro σ τ hστ
      apply Subtype.ext
      apply algEquiv_eq_of_genG σ.1 τ.1
      intro z hz
      rcases hz with ⟨x, y, h, hQ, hz⟩ | hz
      · have hx : x ∈ fieldMR M p :=
          IntermediateField.subset_adjoin _ _ (Set.mem_union_left _ ⟨x, y, h, hQ, Or.inl rfl⟩)
        have hy : y ∈ fieldMR M p :=
          IntermediateField.subset_adjoin _ _ (Set.mem_union_left _ ⟨x, y, h, hQ, Or.inr rfl⟩)
        have h' : (genericCurve.baseChange (MR M p)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
          (genericCurve.toAffine.baseChange_nonsingular (inclBR M p).injective (⟨x, hx⟩ : MR M p)
            ⟨y, hy⟩).mp h
        have htorsL : M • (Point.some _ _ h' :
            (genericCurve.baseChange (MR M p)).toAffine.Point) = 0 := by
          apply Point.map_injective (inclBR M p)
          rw [map_nsmul, map_zero]
          exact hQ
        obtain ⟨X, Y, hXY, hσ', eσ1, eσ2⟩ := hRedσ σ.1 σ.2 (ζf σ) (hζfw σ) _ _ h' htorsL
        obtain ⟨X', Y', hXY', hτ', eτ1, eτ2⟩ := hRedσ τ.1 τ.2 (ζf τ) (hζfw τ) _ _ h' htorsL
        have hXX := Point.some.inj (eσ1.symm.trans eτ1)
        have heq : Red (Point.map (sigmaBG σ.1) (Point.some _ _ h')) =
            Red (Point.map (sigmaBG τ.1) (Point.some _ _ h')) := by
          rw [eσ2, eτ2]
          congr 1
          · rw [hστ, hXX.1]
          · rw [hστ, hXX.2]
        have hpts := hRedinj _ _ (by rw [← map_nsmul, htorsL, map_zero])
          (by rw [← map_nsmul, htorsL, map_zero]) heq
        rw [Point.map_some, Point.map_some] at hpts
        have hc := Point.some.inj hpts
        rcases hz with rfl | rfl
        · exact hc.1
        · exact hc.2
      · have hzmem := rootSet_subset_fieldMR M p hz
        rw [Polynomial.mem_rootSet] at hz
        have hz6 : (⟨z, hzmem⟩ : MR M p) ^ 6 = w ^ 6 := by
          rw [hw]
          apply Subtype.ext
          have := hz.2
          simp only [hp, p0, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
            sub_eq_zero] at this
          show z ^ 6 = algebraMap Kgen Ogen RatFunc.X
          exact this
        have hρ : ((⟨z, hzmem⟩ : MR M p) * w⁻¹) ^ 6 = 1 := by
          rw [mul_pow, hz6, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hw0)]
        obtain ⟨ζ', -, hζ'⟩ := exists_const_of_pow_eq_one (by norm_num) hρ
        have hzw : (⟨z, hzmem⟩ : MR M p) = algebraMap ℚbar (MR M p) ζ' * w := by
          rw [hζ', mul_assoc, inv_mul_cancel₀ hw0, mul_one]
        have hfixc : ∀ (ρ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p),
            ρ (algebraMap ℚbar (MR M p) ζ') = algebraMap ℚbar (MR M p) ζ' := by
          intro ρ
          have := sigma_fix_KgenG ρ (algebraMap ℚbar Kgen ζ')
          rwa [← IsScalarTower.algebraMap_apply] at this
        show σ.1 ⟨z, hzmem⟩ = τ.1 ⟨z, hzmem⟩
        rw [hzw, map_mul, map_mul, hfixc, hfixc, hζfw σ, hζfw τ, hστ]
    have hordw : 0 < W₀.ord w := by
      obtain ⟨hwA, hwmax⟩ := w0_mem w hw hW₀
      exact (Place.mem_maximalIdeal_iff_ord_pos W₀ hw0 hwA).1 hwmax
    have hord6 : W₀.ord (tR M p - algebraMap ℚbar (MR M p) 0) = 6 * W₀.ord w := by
      rw [map_zero, sub_zero, ← hw]
      have := Place.ord_zpow W₀ w 6
      simpa using this
    have hcardD : 6 ≤ Nat.card D := by
      have h1 : W₀.ord (tR M p - algebraMap ℚbar (MR M p) 0) = (Nat.card D : ℤ) := hcard
      rw [hord6] at h1
      omega
    set R6 := (Polynomial.nthRoots 6 (1 : ℚbar)).toFinset with hR6def
    have hR6 : R6.card ≤ 6 :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 1)
    have hmemR6 : ∀ ζ : ℚbar, ζ ^ 6 = 1 → ζ ∈ R6 := fun ζ h =>
      Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots (by norm_num)).2 h)
    let f : D → R6 := fun σ => ⟨ζf σ, hmemR6 _ (hζf6 σ)⟩
    have hfinj : Function.Injective f := fun σ τ h => hinjζ (congrArg Subtype.val h)
    have hfbij : Function.Bijective f := by
      rw [Nat.bijective_iff_injective_and_card]
      refine ⟨hfinj, le_antisymm (Nat.card_le_card_of_injective f hfinj) ?_⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      omega
    obtain ⟨σ, hσ⟩ := hfbij.2 ⟨η, hmemR6 η hη⟩
    refine ⟨σ.1, σ.2, ?_⟩
    rw [hζfw σ]
    have := congrArg Subtype.val hσ
    rw [show ζf σ = η from this]
  obtain ⟨σ1, hσ1D, hσ1w⟩ := hDη (q ^ 2) (by linear_combination (q ^ 9 + q ^ 6 + q ^ 3 + 1) * hq3)
  obtain ⟨σ2, hσ2D, hσ2w⟩ := hDη q (by linear_combination (q ^ 3 + 1) * hq3)
  -- `Red` is onto the `M`-torsion of `E^ex`.
  have hRedsurj : ∀ Q : (Eex0.baseChange ℚbar).toAffine.Point, M • Q = 0 →
      ∃ P' : (genericCurve.baseChange (MR M p)).toAffine.Point, M • P' = 0 ∧ Red P' = Q := by
    have hM0 : ((M : ℕ) : Ogen) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    have hMa : ((M : ℕ) : ℚbar) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    let T₁ := {P' : (genericCurve.baseChange (MR M p)).toAffine.Point // M • P' = 0}
    let T₂ := {Q' : (Eex0.baseChange ℚbar).toAffine.Point // M • Q' = 0}
    let T₀ := {P : (genericCurve.baseChange Ogen).toAffine.Point // M • P = 0}
    have hcard₂ : Nat.card T₂ = M ^ 2 := by
      rw [← WeierstrassCurve.card_torsion_of_isAlgClosed (K := ℚbar) Eex0 hMa]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun Q' => by
        rw [Submodule.mem_torsionBy_iff, natCast_zsmul])
    have hcard₀ : Nat.card T₀ = M ^ 2 := by
      rw [← WeierstrassCurve.card_torsion_of_isAlgClosed (K := Ogen) genericCurve hM0]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun Q' => by
        rw [Submodule.mem_torsionBy_iff, natCast_zsmul])
    have hcard₁ : Nat.card T₁ = M ^ 2 := by
      rw [← hcard₀]
      refine Nat.card_eq_of_bijective (fun P' => ⟨Point.map (inclBR M p) P'.1, by
        rw [← map_nsmul, P'.2, map_zero]⟩) ⟨fun P₁ P₂ h => Subtype.ext
          (Point.map_injective _ (congrArg Subtype.val h)), fun P => ?_⟩
      obtain ⟨P', hP'⟩ := exists_preimage_MR M p P.1 P.2
      refine ⟨⟨P', ?_⟩, Subtype.ext hP'⟩
      apply Point.map_injective (inclBR M p)
      rw [map_nsmul, hP', map_zero, P.2]
    haveI : Finite T₂ :=
      Nat.finite_of_card_ne_zero (by rw [hcard₂]; exact pow_ne_zero _ (NeZero.ne M))
    let f : T₁ → T₂ := fun P' => ⟨Red P'.1, by rw [← map_nsmul, P'.2, map_zero]⟩
    have hfbij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).2
      ⟨fun P₁ P₂ h => Subtype.ext (hRedinj _ _ P₁.2 P₂.2 (congrArg Subtype.val h)),
        by rw [hcard₁, hcard₂]⟩
    intro Q hQ
    obtain ⟨⟨P', hP'⟩, hPQ⟩ := hfbij.2 ⟨Q, hQ⟩
    exact ⟨P', hP', congrArg Subtype.val hPQ⟩
  -- Data of the places over `0`.
  have hdata : ∀ v : PlaceOver M H 0, ∃ (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p)
      (hψ : ψ (jBar M H) = tR M p),
      W₀.restrictAlong ψ (embedding_isIntegralR M H p ψ hψ) = v.1 := fun v => hall v.1 v.2
  choose ψv hψv hvψ using hdata
  have hdata2 : ∀ v : PlaceOver M H 0,
      ∃ P' : (genericCurve.baseChange (MR M p)).toAffine.Point, addOrderOf P' = M ∧
        (∀ n, ψv v (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p)) P').coeff n) ∧
        (∀ (e : (ZMod M)ˣ) n, ψv v (shiftCoeff M H κ hM2 e n) =
          (orbitPolyW M H (genericCurve.baseChange (MR M p)) ((e : ZMod M).val • P')).coeff n) ∧
        ∀ (H' : Subgroup (ZMod M)ˣ) (h : H ≤ H') (e : (ZMod M)ˣ) n,
          ψv v (forgetBar M h (shiftCoeff M H' κ hM2 e n)) =
            (orbitPolyW M H' (genericCurve.baseChange (MR M p)) ((e : ZMod M).val • P')).coeff n := by
    intro v
    obtain ⟨P, hP, hΦψ⟩ := hclass (ψv v) (hψv v)
    obtain ⟨P', hP'⟩ := exists_preimage_MR M p P (nsmul_of_addOrderOf_eq hP)
    have hfg : ∀ (H' : Subgroup (ZMod M)ˣ) (h : H ≤ H') (e : (ZMod M)ˣ) n,
        ψv v (forgetBar M h (shiftCoeff M H' κ hM2 e n)) =
          (orbitPolyW M H' (genericCurve.baseChange (MR M p)) ((e : ZMod M).val • P')).coeff n := by
      intro H' h e n
      obtain ⟨-, -, hsh⟩ := generic_forget M κ hM2 h P hP _ (hj _ _ rfl) (hcoeffΦ P hP)
      apply (inclBR M p).injective
      show inclBR M p (ψv v (forgetBar M h (shiftCoeff M H' κ hM2 e n))) = inclBR M p _
      have h1 : inclBR M p (ψv v (forgetBar M h (shiftCoeff M H' κ hM2 e n))) =
          ((Φ ⟨orb H P, P, hP, rfl⟩).1.comp (forgetBar M h)) (shiftCoeff M H' κ hM2 e n) := by
        rw [AlgHom.comp_apply, hΦψ]
        rfl
      have horb' : orbitPoly genericCurve M H' (Point.map (inclBR M p) ((e : ZMod M).val • P')) =
          (orbitPolyW M H' (genericCurve.baseChange (MR M p)) ((e : ZMod M).val • P')).map
            (inclBR M p : MR M p →+* Ogen) := by
        rw [orbitPoly_eq_orbitPolyW, orbitPolyW_map]
      rw [h1, hsh e n, ← hP', ← map_nsmul, horb', Polynomial.coeff_map]
      rfl
    refine ⟨P', ?_, hcoeffψ _ P hP hΦψ P' hP', hcoeffψe _ P hP hΦψ P' hP', hfg⟩
    rw [← addOrderOf_injective _ (Point.map_injective (inclBR M p)) P', hP', hP]
  choose P'v hP'vord hP'vc hP'vce hP'vf using hdata2
  have hRedord : ∀ v, addOrderOf (Red (P'v v)) = M := fun v => by
    rw [addOrderOf_eq_of_injOn Red hRedinj (nsmul_of_addOrderOf_eq (hP'vord v)), hP'vord v]
  let π : PlaceOver M H 0 → XH (Eex0.baseChange ℚbar).toAffine.Point M H :=
    fun v => ⟨orb H (Red (P'v v)), Red (P'v v), hRedord v, rfl⟩
  -- Equal embeddings from the orbit relation.
  have hemb : ∀ (ψ ψ' : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p)
      (A' B' : (genericCurve.baseChange (MR M p)).toAffine.Point),
      M • A' = 0 →
      (∀ n, ψ (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p)) A').coeff n) →
      (∀ n, ψ' (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p)) B').coeff n) →
      ψ (jBar M H) = tR M p → ψ' (jBar M H) = tR M p →
      ∀ σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p,
        B' ∈ orb H (Point.map (sigmaBG σ) A') →
        ψ' = ((σ : MR M p →ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p).restrictScalars
          ℚbar).comp ψ := by
    intro ψ ψ' A' B' hA hψc hψ'c hψj hψ'j σ hmem
    apply algHom_eq_of_coeff M H κ hM2
    · rw [AlgHom.comp_apply, hψj, hψ'j]
      exact (sigma_fix_KgenG σ RatFunc.X).symm
    · intro n
      rw [AlgHom.comp_apply, hψc, hψ'c]
      have hσA : M • Point.map (sigmaBG σ) A' = 0 := by rw [← map_nsmul, hA, map_zero]
      rw [hpolyL _ _ hσA hmem, ← orbitPolyW_map genericCurve M H (sigmaBG σ) A',
        Polynomial.coeff_map]
      rfl
  have hlift : ∀ A' B' : (genericCurve.baseChange (MR M p)).toAffine.Point, M • A' = 0 →
      addOrderOf B' = M → Red B' ∈ orb H (Red A') → B' ∈ orb H A' := by
    intro A' B' hA hB hmem
    obtain ⟨u, hu, hRu⟩ := hmem
    refine ⟨u, hu, ?_⟩
    apply hRedinj _ _ (nsmul_of_addOrderOf_eq hB) (by rw [smul_comm, hA, smul_zero])
    rw [hRu, map_nsmul]
  -- Ramification weights.
  have hweight : ∀ v : PlaceOver M H 0,
      v.1.ord (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) 0) =
        if markingMap H β (π v) = π v then 1 else 3 := by
    intro v
    have hψj := hψv v
    have hA := nsmul_of_addOrderOf_eq (hP'vord v)
    have hRA : M • Red (P'v v) = 0 := by rw [← map_nsmul, hA, map_zero]
    have hagree : ∀ (ψ₁ ψ₂ : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p)
        (B₁ B₂ : (genericCurve.baseChange (MR M p)).toAffine.Point), M • B₁ = 0 →
        ψ₁ (jBar M H) = tR M p → ψ₂ (jBar M H) = tR M p →
        (∀ n, ψ₁ (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p)) B₁).coeff n) →
        (∀ n, ψ₂ (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p)) B₂).coeff n) →
        B₂ ∈ orb H B₁ → ψ₁ = ψ₂ := by
      intro ψ₁ ψ₂ B₁ B₂ hB₁ h1 h2 hc1 hc2 hmem
      apply algHom_eq_of_coeff M H κ hM2 ψ₁ ψ₂ (by rw [h1, h2])
      intro n
      rw [hc1, hc2, hpolyL _ _ hB₁ hmem]
    have hdisagree : ∀ (ψ₁ ψ₂ : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p)
        (B₁ B₂ : (genericCurve.baseChange (MR M p)).toAffine.Point), addOrderOf B₁ = M →
        addOrderOf B₂ = M →
        (∀ n, ψ₁ (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p)) B₁).coeff n) →
        (∀ n, ψ₂ (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p)) B₂).coeff n) →
        ψ₁ = ψ₂ → B₂ ∈ orb H B₁ := by
      intro ψ₁ ψ₂ B₁ B₂ hB₁ hB₂ hc1 hc2 heq
      apply hsepL _ _ hB₁ hB₂
      ext n
      rw [← hc1, ← hc2, heq]
    have hcσ : ∀ (σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p) n,
        (((σ : MR M p →ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p).restrictScalars ℚbar).comp
          (ψv v)) (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p))
            (Point.map (sigmaBG σ) (P'v v))).coeff n := by
      intro σ n
      rw [AlgHom.comp_apply, hP'vc, ← orbitPolyW_map genericCurve M H (sigmaBG σ) (P'v v),
        Polynomial.coeff_map]
      rfl
    have hσj : ∀ (σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p),
        (((σ : MR M p →ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p).restrictScalars ℚbar).comp
          (ψv v)) (jBar M H) = tR M p := by
      intro σ
      rw [AlgHom.comp_apply, hψj]
      exact sigma_fix_KgenG σ RatFunc.X
    have hσord : ∀ (σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p),
        addOrderOf (Point.map (sigmaBG σ) (P'v v)) = M := fun σ => by
      rw [addOrderOf_injective _ (Point.map_injective _), hP'vord v]
    have hσA : ∀ (σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p),
        M • Point.map (sigmaBG σ) (P'v v) = 0 := fun σ => nsmul_of_addOrderOf_eq (hσord σ)
    have himg' : ∀ R, β '' orb H R = orb H (β R) := fun R => image_orb H β.toAddMonoidHom R
    have hfixgen : ∀ (σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p)
        (γ : ((Eex0.baseChange ℚbar).toAffine.Point) ≃+ (Eex0.baseChange ℚbar).toAffine.Point),
        Red (Point.map (sigmaBG σ) (P'v v)) = γ (Red (P'v v)) →
        (markingMap H γ (π v) = π v ↔ Point.map (sigmaBG σ) (P'v v) ∈ orb H (P'v v)) := by
      intro σ γ hγ
      have himgγ : ∀ R, γ '' orb H R = orb H (γ R) := fun R => image_orb H γ.toAddMonoidHom R
      constructor
      · intro hfix
        have h1 : orb H (γ (Red (P'v v))) = orb H (Red (P'v v)) := by
          have := congrArg Subtype.val hfix
          rw [markingMap_val] at this
          rw [← himgγ]
          exact this
        apply hlift _ _ hA (hσord σ)
        rw [hγ, ← h1]
        exact mem_orb_self H (by rw [← map_nsmul, hRA, map_zero])
      · intro hmem
        apply Subtype.ext
        rw [markingMap_val]
        show γ '' orb H (Red (P'v v)) = orb H (Red (P'v v))
        rw [himgγ, ← hγ]
        apply orb_eq_of_mem H hRA
        obtain ⟨u, hu, hu'⟩ := hmem
        exact ⟨u, hu, by rw [hu', map_nsmul]⟩
    have hcψ' : ∀ (ψ' : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p)
        (σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p),
        ψ' = ((σ : MR M p →ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p).restrictScalars
          ℚbar).comp (ψv v) →
        ∀ n, ψ' (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p))
            (Point.map (sigmaBG σ) (P'v v))).coeff n := by
      intro ψ' σ h n
      rw [h]
      exact hcσ σ n
    obtain ⟨x, y, hxy, hxyeq⟩ := exists_eq_some_of_addOrderOf genericCurve M hM2 (hP'vord v)
    have hβred : Red (Point.map (sigmaBG σ1) (P'v v)) = β (Red (P'v v)) := by
      obtain ⟨X, Y, hXY, h', e1, e2⟩ := hRedσ σ1 hσ1D (q ^ 2) hσ1w x y hxy (hxyeq ▸ hA)
      rw [hxyeq, e1, e2]
      obtain ⟨hb, hbe⟩ := hβc X Y hXY
      rw [hbe]
      congr 1
      · linear_combination (q * X) * hq3
      · linear_combination ((q ^ 3 + 1) * Y) * hq3
    have hββred : Red (Point.map (sigmaBG σ2) (P'v v)) = (β.trans β) (Red (P'v v)) := by
      obtain ⟨X, Y, hXY, h', e1, e2⟩ := hRedσ σ2 hσ2D q hσ2w x y hxy (hxyeq ▸ hA)
      rw [hxyeq, e1, e2, AddEquiv.trans_apply]
      obtain ⟨hb1, hbe1⟩ := hβc X Y hXY
      rw [hbe1]
      obtain ⟨hb2, hbe2⟩ := hβc _ _ hb1
      rw [hbe2]
      congr 1
      · ring
      · rw [hq3, one_mul]
    have hfix1 := hfixgen σ1 β hβred
    have hfix2 := hfixgen σ2 (β.trans β) hββred
    have h2iff : markingMap H (β.trans β) (π v) = π v ↔ markingMap H β (π v) = π v := by
      rw [← markingMap_comp]
      rcases stabilizer_order_three H β hβββ (π v) with h | ⟨h1, h2, -⟩
      · rw [h, h]
      · exact ⟨fun h' => absurd h' h2, fun h' => absurd h' h1⟩
    set σψ1 := ((σ1 : MR M p →ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p).restrictScalars
      ℚbar).comp (ψv v) with hσψ1def
    set σψ2 := ((σ2 : MR M p →ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p).restrictScalars
      ℚbar).comp (ψv v) with hσψ2def
    have hres2 := ((hiff (ψv v) σψ1 hψj (hσj σ1)).2 ⟨σ1, hσ1D, rfl⟩).symm
    have hres3 := ((hiff (ψv v) σψ2 hψj (hσj σ2)).2 ⟨σ2, hσ2D, rfl⟩).symm
    rw [← hvψ v, hord5 (ψv v) hψj]
    rw [natCard_subtype_of_cover3 (fun ψ' : {ψ' : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p //
        ψ' (jBar M H) = tR M p} => W₀.restrictAlong ψ'.1 (embedding_isIntegralR M H p ψ'.1 ψ'.2) =
          W₀.restrictAlong (ψv v) (embedding_isIntegralR M H p (ψv v) hψj))
      ⟨ψv v, hψj⟩ ⟨σψ1, hσj σ1⟩ ⟨σψ2, hσj σ2⟩ rfl hres2 hres3 ?_ (markingMap H β (π v) = π v)
      ?_ ?_ ?_]
    · split_ifs <;> rfl
    · rintro ⟨ψ', hψ'⟩ hres
      obtain ⟨σ, hσD, hψ'eq⟩ := (hiff (ψv v) ψ' hψj hψ').1 hres.symm
      rcases hRσorb σ hσD (P'v v) (hP'vord v) with h | h | h
      · left
        apply Subtype.ext
        show ψ' = ψv v
        symm
        apply hagree (ψv v) ψ' (P'v v) (Point.map (sigmaBG σ) (P'v v)) hA hψj hψ' (hP'vc v)
          (hcψ' ψ' σ hψ'eq)
        apply hlift _ _ hA (hσord σ)
        rw [← h]
        exact mem_orb_self H (by rw [← map_nsmul, hσA σ, map_zero])
      · right; left
        apply Subtype.ext
        show ψ' = σψ1
        symm
        apply hagree σψ1 ψ' (Point.map (sigmaBG σ1) (P'v v)) (Point.map (sigmaBG σ) (P'v v))
          (hσA σ1) (hσj σ1) hψ' (hcσ σ1) (hcψ' ψ' σ hψ'eq)
        apply hlift _ _ (hσA σ1) (hσord σ)
        rw [hβred, ← h]
        exact mem_orb_self H (by rw [← map_nsmul, hσA σ, map_zero])
      · right; right
        apply Subtype.ext
        show ψ' = σψ2
        symm
        apply hagree σψ2 ψ' (Point.map (sigmaBG σ2) (P'v v)) (Point.map (sigmaBG σ) (P'v v))
          (hσA σ2) (hσj σ2) hψ' (hcσ σ2) (hcψ' ψ' σ hψ'eq)
        apply hlift _ _ (hσA σ2) (hσord σ)
        rw [hββred, AddEquiv.trans_apply, ← h]
        exact mem_orb_self H (by rw [← map_nsmul, hσA σ, map_zero])
    · rw [hfix1, Subtype.ext_iff]
      constructor
      · intro heq
        exact hdisagree (ψv v) σψ1 (P'v v) _ (hP'vord v) (hσord σ1) (hP'vc v) (hcσ σ1) heq
      · intro hmem
        exact hagree (ψv v) σψ1 (P'v v) _ hA hψj (hσj σ1) (hP'vc v) (hcσ σ1) hmem
    · rw [← h2iff, hfix2, Subtype.ext_iff]
      constructor
      · intro heq
        exact hdisagree (ψv v) σψ2 (P'v v) _ (hP'vord v) (hσord σ2) (hP'vc v) (hcσ σ2) heq
      · intro hmem
        exact hagree (ψv v) σψ2 (P'v v) _ hA hψj (hσj σ2) (hP'vc v) (hcσ σ2) hmem
    · intro heq
      have hmem := hdisagree σψ1 σψ2 (Point.map (sigmaBG σ1) (P'v v))
        (Point.map (sigmaBG σ2) (P'v v)) (hσord σ1) (hσord σ2) (hcσ σ1) (hcσ σ2)
        (congrArg Subtype.val heq)
      have hR : Red (Point.map (sigmaBG σ2) (P'v v)) ∈ orb H (Red (Point.map (sigmaBG σ1) (P'v v))) := by
        obtain ⟨u, hu, hu'⟩ := hmem
        exact ⟨u, hu, by rw [hu', map_nsmul]⟩
      rw [hβred, hββred, AddEquiv.trans_apply] at hR
      have hβRA : M • β (Red (P'v v)) = 0 := by rw [← map_nsmul, hRA, map_zero]
      have horb := orb_eq_of_mem H hβRA hR
      -- `β² s = β s`, hence `β s = s`.
      have hss : markingMap H β (markingMap H β (π v)) = markingMap H β (π v) := by
        apply Subtype.ext
        rw [markingMap_val, markingMap_val]
        show β '' (β '' orb H (Red (P'v v))) = β '' orb H (Red (P'v v))
        rw [himg', himg', horb]
      rcases stabilizer_order_three H β hβββ (π v) with h | ⟨-, -, h3⟩
      · exact h
      · exact absurd hss h3
  have hspec : ∀ v : PlaceOver M H 0, ∃ (Q : (Eex0.baseChange ℚbar).toAffine.Point)
      (hQ : addOrderOf Q = M), π v = ⟨orb H Q, Q, hQ, rfl⟩ ∧ v.1.IsRational ∧
        (∀ (e : (ZMod M)ˣ) (n : ℕ), (excPoly0 M H κ hM2 e).coeff n ∈ v.1.toValuationSubring ∧
          v.1.evalAt ((excPoly0 M H κ hM2 e).coeff n) =
            (powMarkPoly M H 3 ((e : ZMod M).val • Q)).coeff n) ∧
        ∀ (H' : Subgroup (ZMod M)ˣ) (h : H ≤ H'),
          IsOver M H' 0 (v.1.restrictAlong (forgetBar M h) (forgetBar_isIntegral M κ hM2 h)) ∧
          ∀ n, (excPoly0 M H' κ hM2 1).coeff n ∈
              (v.1.restrictAlong (forgetBar M h) (forgetBar_isIntegral M κ hM2 h)).toValuationSubring ∧
            (v.1.restrictAlong (forgetBar M h) (forgetBar_isIntegral M κ hM2 h)).evalAt
              ((excPoly0 M H' κ hM2 1).coeff n) = (powMarkPoly M H' 3 Q).coeff n := by
    intro v
    refine ⟨Red (P'v v), hRedord v, rfl, ?_, fun e n => ?_, fun H' h => ?_⟩
    · rw [← hvψ v]
      exact isRational_restrictAlong _ _ W₀ hrat
    · have := exc0_spec M H κ hM2 w hw hw0 W₀ hrat Red hRedco (ψv v) (hψv v)
        (embedding_isIntegralR M H p (ψv v) (hψv v)) (P'v v) (hP'vord v) e (hP'vce v e) n
      rw [← hvψ v]
      exact this
    · have hψ' : ((ψv v).comp (forgetBar M h)) (jBar M H') = tR M p := by
        rw [AlgHom.comp_apply, forgetBar_jBar]
        exact hψv v
      have hrestr : v.1.restrictAlong (forgetBar M h) (forgetBar_isIntegral M κ hM2 h) =
          W₀.restrictAlong ((ψv v).comp (forgetBar M h))
            (embedding_isIntegralR M H' p _ hψ') := by
        rw [← Place.restrictAlong_restrictAlong (forgetBar M h) (ψv v)
          (forgetBar_isIntegral M κ hM2 h) (embedding_isIntegralR M H p (ψv v) (hψv v))
          (embedding_isIntegralR M H' p _ hψ') W₀, hvψ v]
      obtain ⟨-, hover', -, -, -⟩ := Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois ℚbar
        (jBar M H') (tR M p) 0 ((ψv v).comp (forgetBar M h)) hψ' hfin hgal
        (embedding_isIntegralR M H' p) W₀ hW₀
      refine ⟨by unfold IsOver; rw [hrestr]; exact hover' _ hψ', fun n => ?_⟩
      have hRA : M • Red (P'v v) = 0 := by
        rw [← map_nsmul, nsmul_of_addOrderOf_eq (hP'vord v), map_zero]
      have := exc0_spec M H' κ hM2 w hw hw0 W₀ hrat Red hRedco ((ψv v).comp (forgetBar M h)) hψ'
        (embedding_isIntegralR M H' p _ hψ') (P'v v) (hP'vord v) 1 (fun n => hP'vf v H' h 1 n) n
      rw [Units.val_one, val_one_nsmul hRA] at this
      rw [hrestr]
      exact this
  refine ⟨β, π, ⟨q, hq3, hq1, hβc⟩, hβββ, ?_, ?_, hweight, hspec⟩
  · -- Injectivity modulo `β`.
    intro v v' hvv
    have hA := nsmul_of_addOrderOf_eq (hP'vord v)
    have hstep : ∀ σ : MR M p ≃ₐ[IntermediateField.adjoin ℚbar {tR M p}] MR M p,
        SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar) • W₀ = W₀ →
        orb H (Red (P'v v')) = orb H (Red (Point.map (sigmaBG σ) (P'v v))) → v = v' := by
      intro σ hσD horb
      have hmem : Red (P'v v') ∈ orb H (Red (Point.map (sigmaBG σ) (P'v v))) :=
        horb ▸ mem_orb_self H (nsmul_of_addOrderOf_eq (hRedord v'))
      have hσA : M • Point.map (sigmaBG σ) (P'v v) = 0 := by rw [← map_nsmul, hA, map_zero]
      have hB := hlift _ _ hσA (hP'vord v') hmem
      have hψψ := hemb (ψv v) (ψv v') (P'v v) (P'v v') hA (hP'vc v) (hP'vc v') (hψv v)
        (hψv v') σ hB
      have hsame := (hiff (ψv v) (ψv v') (hψv v) (hψv v')).2 ⟨σ, hσD, hψψ⟩
      exact Subtype.ext ((hvψ v).symm.trans (hsame.trans (hvψ v')))
    obtain ⟨x, y, hxy, hxyeq⟩ := exists_eq_some_of_addOrderOf genericCurve M hM2 (hP'vord v)
    rcases hvv with h | h | h
    · have horb : orb H (Red (P'v v')) = orb H (Red (P'v v)) := congrArg Subtype.val h
      have hmem : Red (P'v v') ∈ orb H (Red (P'v v)) :=
        horb ▸ mem_orb_self H (nsmul_of_addOrderOf_eq (hRedord v'))
      have hB := hlift _ _ hA (hP'vord v') hmem
      have hψψ : ψv v' = ψv v := by
        apply algHom_eq_of_coeff M H κ hM2
        · rw [hψv, hψv]
        · intro n
          rw [hP'vc, hP'vc, hpolyL _ _ hA hB]
      have hres : ∀ (ψ₁ ψ₂ : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p) (h₁ : ψ₁.toRingHom.IsIntegral)
          (h₂ : ψ₂.toRingHom.IsIntegral), ψ₁ = ψ₂ → W₀.restrictAlong ψ₁ h₁ = W₀.restrictAlong ψ₂ h₂ := by
        rintro ψ₁ ψ₂ h₁ h₂ rfl
        rfl
      exact Subtype.ext ((hvψ v).symm.trans ((hres _ _ _ _ hψψ.symm).trans (hvψ v')))
    · obtain ⟨X, Y, hXY, h', e1, e2⟩ := hRedσ σ1 hσ1D (q ^ 2) hσ1w x y hxy (hxyeq ▸ hA)
      have hβR : β (Red (P'v v)) = Red (Point.map (sigmaBG σ1) (P'v v)) := by
        rw [hxyeq, e1, e2]
        obtain ⟨hb, hbe⟩ := hβc X Y hXY
        rw [hbe]
        congr 1
        · linear_combination (-(q * X)) * hq3
        · linear_combination (-((q ^ 3 + 1) * Y)) * hq3
      apply hstep σ1 hσ1D
      have := congrArg Subtype.val h
      rw [markingMap_val] at this
      rw [← hβR]
      exact this.trans (himg _)
    · obtain ⟨X, Y, hXY, h', e1, e2⟩ := hRedσ σ2 hσ2D q hσ2w x y hxy (hxyeq ▸ hA)
      have hββR : β (β (Red (P'v v))) = Red (Point.map (sigmaBG σ2) (P'v v)) := by
        rw [hxyeq, e1, e2]
        obtain ⟨hb1, hbe1⟩ := hβc X Y hXY
        rw [hbe1]
        obtain ⟨hb2, hbe2⟩ := hβc _ _ hb1
        rw [hbe2]
        congr 1
        · ring
        · rw [hq3, one_mul]
      apply hstep σ2 hσ2D
      have := congrArg Subtype.val h
      rw [markingMap_val, markingMap_val] at this
      rw [← hββR]
      exact this.trans ((congrArg (fun S => β '' S) (himg _)).trans (himg _))
  · -- Surjectivity modulo `β`.
    intro s
    obtain ⟨hQ, hsQ⟩ := s.2.choose_spec
    set Q := s.2.choose with hQdef
    obtain ⟨P', hP'tors, hRP'⟩ := hRedsurj Q (nsmul_of_addOrderOf_eq hQ)
    have hP'ord : addOrderOf P' = M := by
      rw [← addOrderOf_eq_of_injOn Red hRedinj hP'tors, hRP', hQ]
    set P := Point.map (inclBR M p) P' with hPdef
    have hP : addOrderOf P = M := by
      rw [hPdef, addOrderOf_injective _ (Point.map_injective _), hP'ord]
    let sP : XH (genericCurve.baseChange Ogen).toAffine.Point M H := ⟨orb H P, P, hP, rfl⟩
    set ψ := mkψR M H p (Φ sP).1 (hφmemR sP) with hψdef
    have hψ : ψ (jBar M H) = tR M p := hjt sP
    have hψc : ∀ n, ψ (c n) = (orbitPolyW M H (genericCurve.baseChange (MR M p)) P').coeff n :=
      hcoeffψ ψ P hP (inclQR_comp_mkψR M H p _ _).symm P' hPdef.symm
    let v : PlaceOver M H 0 :=
      ⟨W₀.restrictAlong ψ (embedding_isIntegralR M H p ψ hψ), hover ψ hψ⟩
    refine ⟨v, ?_⟩
    obtain ⟨σ, hσD, hσψ⟩ := (hiff ψ (ψv v) hψ (hψv v)).1 (hvψ v).symm
    have hσA : M • Point.map (sigmaBG σ) P' = 0 := by rw [← map_nsmul, hP'tors, map_zero]
    have hσord : addOrderOf (Point.map (sigmaBG σ) P') = M := by
      rw [addOrderOf_injective _ (Point.map_injective _), hP'ord]
    have hpoly : orbitPolyW M H (genericCurve.baseChange (MR M p)) (Point.map (sigmaBG σ) P') =
        orbitPolyW M H (genericCurve.baseChange (MR M p)) (P'v v) := by
      ext n
      rw [← hP'vc v n, hσψ, AlgHom.comp_apply, hψc,
        ← orbitPolyW_map genericCurve M H (sigmaBG σ) P', Polynomial.coeff_map]
      rfl
    have hmem := hsepL _ _ hσord (hP'vord v) hpoly
    have hRmem : Red (P'v v) ∈ orb H (Red (Point.map (sigmaBG σ) P')) := by
      obtain ⟨u, hu, hu'⟩ := hmem
      exact ⟨u, hu, by rw [hu', map_nsmul]⟩
    have hRσtors : M • Red (Point.map (sigmaBG σ) P') = 0 := by
      rw [← map_nsmul, hσA, map_zero]
    have horbv : orb H (Red (P'v v)) = orb H (Red (Point.map (sigmaBG σ) P')) :=
      orb_eq_of_mem H hRσtors hRmem
    rcases hRσorb σ hσD P' hP'ord with h | h | h
    · left
      apply Subtype.ext
      show orb H (Red (P'v v)) = s.1
      rw [horbv, h, hRP', hsQ]
    · right; left
      apply Subtype.ext
      show orb H (Red (P'v v)) = (markingMap H β s).1
      rw [markingMap_val, hsQ, horbv, h, hRP']
      exact (himg Q).symm
    · right; right
      apply Subtype.ext
      show orb H (Red (P'v v)) = (markingMap H β (markingMap H β s)).1
      rw [markingMap_val, markingMap_val, hsQ, horbv, h, hRP']
      exact ((congrArg (fun S => β '' S) (himg Q)).trans (himg _)).symm

end Paper60.Descent

#print axioms Paper60.Descent.fibre_0_core
