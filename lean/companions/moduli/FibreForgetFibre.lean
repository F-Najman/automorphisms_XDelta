import FibreForget

/-!
# Forgetting from `H` to `H'` on the ordinary fibres

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item U2 of
`queue/HANDOFF.md`.

For `H ≤ H'` and `a ≠ 0, 1728`:

* `forgetBar_isIntegral`: `F_H` is integral over `F_{H'}`, so places of `F_H` restrict to `F_{H'}`;
* `forget_fibre`: if the place `v` of `F_H` over `j = a` has marking `±H·Q` (the coefficients
  `c^H_n` specialize to those of `B^H_Q`), then its restriction to `F_{H'}` lies over `a` and has
  marking `±H'·Q`;
* `forget_fibre_map`: in terms of the fibre bijections `π_H`, `π_{H'}` of `finite_fibre_spec`,
  `π_{H'}(v|_{F_{H'}}) = ±H'·Q` whenever `π_H(v) = ±H·Q`. For `H' = ±(ZMod M)ˣ` this is the map to
  `X₀(M)`.

The proof goes through `ℚbar(X)(E[M])`: by FLT every place over `a` is `W₀ ∘ ψ` for an embedding
`ψ`, the restriction of `ψ` to `F_{H'}` is the marked embedding of `±H'·P` (`generic_forget`), and
the reduction map of `exists_red_all` serves all subgroups at once.
-/

set_option autoImplicit false
set_option maxHeartbeats 6400000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
  Paper60.OggPort

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq val_one_nsmul)
open P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD
  (c₆_ne_zero_of_transcendental_j)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

variable (M : ℕ) [NeZero M] (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
include κ in
/-- The embeddings of `F_H` into `ℚbar(X)(E[M])` over `j ↦ t`: each is the marked embedding of
a point `P'` of exact order `M`, and its restriction to every `F_{H₁}`, `H ≤ H₁`, is the marked
embedding of `±H₁·P'`. Also some such embedding exists. -/
theorem markedEmb_MF (hM2 : 2 ≤ M) (H : Subgroup (ZMod M)ˣ) :
    (∃ ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MF M, ψ (jBar M H) = tM M) ∧
    ∀ (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MF M), ψ (jBar M H) = tM M →
      ∃ P' : (genericCurve.baseChange (MF M)).toAffine.Point, addOrderOf P' = M ∧
        (∀ n, ψ (orbitCoeff M H κ hM2 n) =
          (orbitPolyW M H (genericCurve.baseChange (MF M)) P').coeff n) ∧
        ∀ (H₁ : Subgroup (ZMod M)ˣ) (h : H ≤ H₁) n,
          ψ (forgetBar M h (orbitCoeff M H₁ κ hM2 n)) =
            (orbitPolyW M H₁ (genericCurve.baseChange (MF M)) P').coeff n := by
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
  obtain ⟨w, -, hw, -, -⟩ := exists_twisted_orbit_coeff M H κ hM2
  set c := orbitCoeff M H κ hM2 with hcdef
  have hcoeffΦ : ∀ (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M) n,
      (Φ ⟨orb H P, P, hP, rfl⟩).1 (c n) = (orbitPoly genericCurve M H P).coeff n := by
    intro P hP n
    have hmap : (∏ u : H, (Polynomial.X - Polynomial.C (w (u : (ZMod M)ˣ)))).map
        ((ψ₁ P : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+* Ogen)) =
        orbitPoly genericCurve M H P := by
      unfold orbitPoly
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      obtain ⟨a', b, h, hPa, hra⟩ := hweb P hP u (w u) (hw u)
      rw [hPa, weberValue_some, eq_div_iff hc₆, mul_comm]
      exact hra.symm
    rw [hres P hP (c n) _ (orbitCoeffSeries_eq M H κ w hw n), ← hmap, Polynomial.coeff_map]
    rfl
  obtain ⟨-, -, -, hgen⟩ := orbitCoeff_spec M H κ hM2
  have hjBar : ∀ y : xHFunctionFieldBar M H, (y : LaurentSeries ℚbar) = jqModC ℚbar →
      y = jBar M H := fun y hy => Subtype.ext hy
  have horbit : ∀ (H₁ : Subgroup (ZMod M)ˣ) (P' : (genericCurve.baseChange (MF M)).toAffine.Point),
      orbitPoly genericCurve M H₁ (Point.map (inclB M) P') =
        (orbitPolyW M H₁ (genericCurve.baseChange (MF M)) P').map (inclB M : MF M →+* Ogen) := by
    intro H₁ P'
    rw [orbitPoly_eq_orbitPolyW, orbitPolyW_map]
  have hφmem : ∀ (s : XH (genericCurve.baseChange Ogen).toAffine.Point M H) f,
      (Φ s).1 f ∈ fieldM M := by
    intro s f
    obtain ⟨P, hP, hsP⟩ := s.2
    have hseq : s = ⟨orb H P, P, hP, rfl⟩ := Subtype.ext hsP
    have hle : (Φ s).1.fieldRange ≤ (fieldM M).restrictScalars ℚbar := by
      rw [AlgHom.fieldRange_eq_map, ← hgen, IntermediateField.adjoin_map,
        IntermediateField.adjoin_le_iff]
      rintro _ ⟨g, hg, rfl⟩
      rcases hg with rfl | ⟨n, rfl⟩
      · show (Φ s).1 (jBar M H) ∈ fieldM M
        rw [(Φ s).2 _ rfl, hjX]
        exact (fieldM M).algebraMap_mem _
      · show (Φ s).1 (c n) ∈ fieldM M
        obtain ⟨P', hP'⟩ := exists_preimage_MF M P (nsmul_of_addOrderOf_eq hP)
        rw [hseq, hcoeffΦ P hP n, ← hP', horbit, Polynomial.coeff_map]
        exact SetLike.coe_mem _
    exact hle ⟨f, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨P₀, hP₀⟩ := exists_addOrderOf_generic M κ hM2
    let s₀ : XH (genericCurve.baseChange Ogen).toAffine.Point M H := ⟨orb H P₀, P₀, hP₀, rfl⟩
    refine ⟨mkψ M H (Φ s₀).1 (hφmem s₀), ?_⟩
    apply Subtype.ext
    show (Φ s₀).1 (jBar M H) = algebraMap Kgen Ogen RatFunc.X
    rw [(Φ s₀).2 _ rfl, hjX]
  intro ψ hψ
  -- The class of `ψ`.
  have hcond : ∀ y : xHFunctionFieldBar M H, (y : LaurentSeries ℚbar) = jqModC ℚbar →
      (inclQ M).comp ψ y = algebraMap BaseJ Ogen genericCurve.j := by
    intro y hy
    rw [hjBar y hy, AlgHom.comp_apply, hψ, hjX]
    rfl
  set s := Φ.symm ⟨(inclQ M).comp ψ, hcond⟩ with hsdef
  obtain ⟨hP, hsP⟩ := s.2.choose_spec
  set P := s.2.choose with hPdef
  have hseq : (⟨orb H P, P, hP, rfl⟩ : XH (genericCurve.baseChange Ogen).toAffine.Point M H) = s :=
    Subtype.ext hsP.symm
  have hΦψ : (Φ ⟨orb H P, P, hP, rfl⟩).1 = (inclQ M).comp ψ := by
    rw [hseq, hsdef, Equiv.apply_symm_apply]
  obtain ⟨P', hP'⟩ := exists_preimage_MF M P (nsmul_of_addOrderOf_eq hP)
  have hP'ord : addOrderOf P' = M := by
    rw [← addOrderOf_injective _ (Point.map_injective (inclB M)) P', hP', hP]
  -- The restriction to `F_{H₁}`.
  have hφj : (Φ ⟨orb H P, P, hP, rfl⟩).1 (jBar M H) = algebraMap Kgen Ogen RatFunc.X :=
    hj _ _ rfl
  refine ⟨P', hP'ord, fun n => ?_, fun H₁ h n => ?_⟩
  · apply (inclB M).injective
    show inclB M (ψ (c n)) = inclB M _
    have h1 : inclB M (ψ (c n)) = (Φ ⟨orb H P, P, hP, rfl⟩).1 (c n) := by
      rw [hΦψ]
      rfl
    rw [h1, hcoeffΦ P hP n, ← hP', horbit, Polynomial.coeff_map]
    rfl
  · obtain ⟨-, hforget, -⟩ := generic_forget M κ hM2 h P hP _ hφj (hcoeffΦ P hP)
    apply (inclB M).injective
    show inclB M (ψ (forgetBar M h (orbitCoeff M H₁ κ hM2 n))) = inclB M _
    have h1 : inclB M (ψ (forgetBar M h (orbitCoeff M H₁ κ hM2 n))) =
        ((Φ ⟨orb H P, P, hP, rfl⟩).1.comp (forgetBar M h)) (orbitCoeff M H₁ κ hM2 n) := by
      rw [AlgHom.comp_apply, hΦψ]
      rfl
    rw [h1, hforget n, ← hP', horbit, Polynomial.coeff_map]
    rfl

open scoped Classical in
include κ in
/-- `F_H` is integral over `F_{H'}`. -/
theorem forgetBar_isIntegral (hM2 : 2 ≤ M) {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H') :
    (forgetBar M hHH').toRingHom.IsIntegral := by
  obtain ⟨⟨ψ₀, hψ₀⟩, -⟩ := markedEmb_MF M κ hM2 H
  intro x
  have hψ' : (ψ₀.comp (forgetBar M hHH')) (jBar M H') = tM M := by
    rw [AlgHom.comp_apply, forgetBar_jBar]
    exact hψ₀
  obtain ⟨p, hpm, hp⟩ := embedding_isIntegral M H' (ψ₀.comp (forgetBar M hHH')) hψ' (ψ₀ x)
  refine ⟨p, hpm, ?_⟩
  apply ψ₀.toRingHom.injective
  rw [map_zero, Polynomial.hom_eval₂]
  exact hp

open scoped Classical in
include κ in
/-- **U2 (ordinary fibres).** Restriction from `F_H` to `F_{H'}` sends the place with marking
`±H·Q` to the place with marking `±H'·Q`. -/
theorem forget_fibre (hM2 : 2 ≤ M) {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H') {a : ℚbar}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1728) (v : PlaceOver M H a)
    (Q : ((fibreCurve a).baseChange ℚbar).toAffine.Point) (hQ : addOrderOf Q = M)
    (hvQ : Specializes M H (orbitCoeff M H κ hM2) v.1 (⟨orb H Q, Q, hQ, rfl⟩ : Marking M H a)) :
    ∃ hv' : IsOver M H' a (v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH')),
      Specializes M H' (orbitCoeff M H' κ hM2)
        (v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH'))
        (⟨orb H' Q, Q, hQ, rfl⟩ : Marking M H' a) := by
  obtain ⟨⟨ψ₀, hψ₀⟩, hemb⟩ := markedEmb_MF M κ hM2 H
  obtain ⟨W₀, hW₀⟩ := exists_place_over M a
  have hrat := place_isRational M W₀
  obtain ⟨Red, hRedinj, hRedall⟩ := exists_red_all M ha0 ha1 W₀ hW₀
  obtain ⟨hfin, hgal⟩ := tM_finiteDimensional_isGalois M
  obtain ⟨-, -, hall, -, -⟩ := Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois ℚbar
    (jBar M H) (tM M) a ψ₀ hψ₀ hfin hgal (embedding_isIntegral M H) W₀ hW₀
  obtain ⟨ψ, hψ, hv⟩ := hall v.1 v.2
  obtain ⟨P', hP'ord, hP'c, hP'f⟩ := hemb ψ hψ
  have hP'tors := nsmul_of_addOrderOf_eq hP'ord
  -- The marking of `v` is `±H·Red P'`, hence `Red P' ∈ ±H·Q`.
  have hRord : addOrderOf (Red P') = M := by
    rw [addOrderOf_eq_of_injOn Red hRedinj hP'tors, hP'ord]
  have hspecR : Specializes M H (orbitCoeff M H κ hM2) v.1
      (⟨orb H (Red P'), Red P', hRord, rfl⟩ : Marking M H a) := by
    intro n
    obtain ⟨hmem, hval⟩ := hRedall H P' hP'tors n
    rw [← hP'c n] at hmem hval
    obtain ⟨hmem', hval'⟩ := evalAt_restrictAlong ψ (embedding_isIntegral M H ψ hψ) W₀ hrat hmem
    rw [hv] at hmem' hval'
    refine ⟨hmem', ?_⟩
    rw [hval', hval, markingPoly_mk M H (Red P') hRord, orbitPoly_eq_orbitPolyW]
  have hsame := specializes_unique M H κ hM2 ha0 ha1 v.1 _ _ hspecR hvQ
  have horb : orb H (Red P') = orb H Q := congrArg Subtype.val hsame
  have hRmem : Red P' ∈ orb H' Q := by
    have h1 : Red P' ∈ orb H Q := horb ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hRord)
    obtain ⟨u, hu, hu'⟩ := h1
    exact ⟨u, sup_le_sup_right hHH' _ hu, hu'⟩
  -- The restricted place.
  have hψ' : (ψ.comp (forgetBar M hHH')) (jBar M H') = tM M := by
    rw [AlgHom.comp_apply, forgetBar_jBar]
    exact hψ
  have hrestr : v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH') =
      W₀.restrictAlong (ψ.comp (forgetBar M hHH'))
        (embedding_isIntegral M H' (ψ.comp (forgetBar M hHH')) hψ') := by
    rw [← Place.restrictAlong_restrictAlong (forgetBar M hHH') ψ
      (forgetBar_isIntegral M κ hM2 hHH') (embedding_isIntegral M H ψ hψ)
      (embedding_isIntegral M H' (ψ.comp (forgetBar M hHH')) hψ') W₀, hv]
  obtain ⟨-, hover', -, -, -⟩ := Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois ℚbar
    (jBar M H') (tM M) a (ψ.comp (forgetBar M hHH')) hψ' hfin hgal (embedding_isIntegral M H')
    W₀ hW₀
  refine ⟨?_, ?_⟩
  · unfold IsOver
    rw [hrestr]
    exact hover' _ hψ'
  · intro n
    rw [hrestr]
    obtain ⟨hmem, hval⟩ := hRedall H' P' hP'tors n
    rw [← hP'f H' hHH' n] at hmem hval
    obtain ⟨hmem', hval'⟩ := evalAt_restrictAlong (ψ.comp (forgetBar M hHH'))
      (embedding_isIntegral M H' (ψ.comp (forgetBar M hHH')) hψ') W₀ hrat hmem
    refine ⟨hmem', ?_⟩
    rw [hval', AlgHom.comp_apply, hval, markingPoly_mk M H' Q hQ, ← orbitPoly_eq_orbitPolyW,
      orbitPoly_eq_of_mem (fibreCurve a) M H' (nsmul_of_addOrderOf_eq hQ) hRmem]

open scoped Classical in
include κ in
/-- **U2 in terms of the fibre bijections.** -/
theorem forget_fibre_map (hM2 : 2 ≤ M) {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H') {a : ℚbar}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1728) (πH : PlaceOver M H a → Marking M H a)
    (πH' : PlaceOver M H' a → Marking M H' a)
    (hπH : ∀ v, Specializes M H (orbitCoeff M H κ hM2) v.1 (πH v))
    (hπH' : ∀ v, Specializes M H' (orbitCoeff M H' κ hM2) v.1 (πH' v))
    (v : PlaceOver M H a) (Q : ((fibreCurve a).baseChange ℚbar).toAffine.Point)
    (hQ : addOrderOf Q = M) (hvQ : (πH v).1 = orb H Q) :
    ∃ hv' : IsOver M H' a (v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH')),
      (πH' ⟨_, hv'⟩).1 = orb H' Q := by
  have hvQ' : πH v = ⟨orb H Q, Q, hQ, rfl⟩ := Subtype.ext hvQ
  obtain ⟨hv', hspec⟩ := forget_fibre M κ hM2 hHH' ha0 ha1 v Q hQ (hvQ' ▸ hπH v)
  refine ⟨hv', ?_⟩
  have := specializes_unique M H' κ hM2 ha0 ha1 _ _ _ (hπH' ⟨_, hv'⟩) hspec
  rw [this]

end Paper60.Descent

#print axioms Paper60.Descent.markedEmb_MF
#print axioms Paper60.Descent.forgetBar_isIntegral
#print axioms Paper60.Descent.forget_fibre
#print axioms Paper60.Descent.forget_fibre_map
