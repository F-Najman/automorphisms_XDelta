import FibreRed

/-!
# The finite fibres over `j ≠ 0, 1728`

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue items F5–F9 of
`queue/HANDOFF.md`.

`finite_fibre (hM2) (ha0 : a ≠ 0) (ha1 : a ≠ 1728) : FiniteFibreTarget M H κ hM2 a`: the places of
`F_H` over `j = a` correspond bijectively to the markings `±H·Q` of `E_a = ofJ a` (points `Q` of
exact order `M` over `ℚbar`), such that the coefficients `c_n` of the Fourier orbit polynomial
are regular at the place and their values are the coefficients of `∏_{u ∈ H} (T - W(u Q))`.

Proof.
* Every place over `a` is the restriction of one place `W₀` of `ℚbar(X)(E[M])` along an
  embedding `ψ` with `ψ(j) = X` (FLT's `Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois`).
* By the marked bijection, `ψ = Φ_s` for a class `s = ±H·P` of the generic curve, and
  `ψ(c_n)` is the `n`-th coefficient of `B_P`.
* Reduction at `W₀` (`exists_red`) carries `B_P` to the orbit polynomial of `Red P` on `E_a`.
  `Red` is injective on `M`-torsion and, by counting (`card_torsion_of_isAlgClosed`), bijective.
* Injectivity on places: `Red P` determines `P` up to `±H`, hence `s`, `ψ` and the place.
  Surjectivity: lift the marking by `Red`. The marking of a place is unique by
  `markingPoly_injective`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
  Paper60.OggPort

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq exists_of_mem_Hpm val_mul_nsmul
    val_neg_one_nsmul nsmul_val_nsmul_eq_zero)
open P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD
  (c₆_ne_zero_of_transcendental_j)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

/-- An additive map injective on `M`-torsion preserves the order of `M`-torsion points. -/
theorem addOrderOf_eq_of_injOn {A B : Type*} [AddCommGroup A] [AddCommGroup B] {M : ℕ}
    (f : A →+ B) (hf : ∀ P Q, M • P = 0 → M • Q = 0 → f P = f Q → P = Q) {P : A}
    (hP : M • P = 0) : addOrderOf (f P) = addOrderOf P := by
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    refine hf _ 0 (by rw [smul_comm, hP, smul_zero]) (smul_zero _) ?_
    rw [map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

/-- The inclusion `ℚbar(X)(E[M]) → Ω` over `ℚ(X)`. -/
def inclB : MF M →ₐ[BaseJ] Ogen := (fieldM M).val.restrictScalars BaseJ

/-- The inclusion `ℚbar(X)(E[M]) → Ω` over `ℚbar`. -/
def inclQ : MF M →ₐ[ℚbar] Ogen := (fieldM M).val.restrictScalars ℚbar

open scoped Classical in
/-- Every `M`-torsion point of the generic curve over `Ω` is defined over `ℚbar(X)(E[M])`. -/
theorem exists_preimage_MF (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : M • P = 0) :
    ∃ P' : (genericCurve.baseChange (MF M)).toAffine.Point, Point.map (inclB M) P' = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hx : x ∈ fieldM M := IntermediateField.subset_adjoin _ _ ⟨x, y, h, hP, Or.inl rfl⟩
    have hy : y ∈ fieldM M := IntermediateField.subset_adjoin _ _ ⟨x, y, h, hP, Or.inr rfl⟩
    have h' : (genericCurve.baseChange (MF M)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
      (genericCurve.toAffine.baseChange_nonsingular (inclB M).injective (⟨x, hx⟩ : MF M)
        ⟨y, hy⟩).mp h
    exact ⟨Point.some _ _ h', rfl⟩

/-- Build an embedding into `ℚbar(X)(E[M])` from one into `Ω` with values in `ℚbar(X)(E[M])`. -/
def mkψ (φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ogen) (h : ∀ f, φ f ∈ fieldM M) :
    xHFunctionFieldBar M H →ₐ[ℚbar] MF M where
  toFun f := ⟨φ f, h f⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ x y)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ x y)
  commutes' r := Subtype.ext (by
    show φ (algebraMap ℚbar _ r) = algebraMap ℚbar Ogen r
    rw [AlgHom.commutes])

theorem inclQ_comp_mkψ (φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ogen) (h : ∀ f, φ f ∈ fieldM M) :
    (inclQ M).comp (mkψ M H φ h) = φ := AlgHom.ext fun _ => rfl

/-- Embeddings over `t` are integral. -/
theorem embedding_isIntegral (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MF M)
    (hψ : ψ (jBar M H) = tM M) : ψ.toRingHom.IsIntegral := by
  classical
  obtain ⟨hfin, -⟩ := tM_finiteDimensional_isGalois M
  intro m
  letI : Algebra (xHFunctionFieldBar M H) (MF M) := ψ.toRingHom.toAlgebra
  set Kt := IntermediateField.adjoin ℚbar ({tM M} : Set (MF M)) with hKt
  have hKR : Kt ≤ ψ.fieldRange := by
    rw [hKt, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨jBar M H, hψ⟩
  have hs : IsIntegral Kt m := Algebra.IsIntegral.isIntegral m
  have hp0 : minpoly Kt m ≠ 0 := minpoly.ne_zero hs
  have hlift : (minpoly Kt m).map (algebraMap Kt (MF M)) ∈
      Polynomial.lifts (algebraMap (xHFunctionFieldBar M H) (MF M)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨b, hb⟩ := AlgHom.mem_fieldRange.1 (hKR ((minpoly Kt m).coeff n).2)
    exact ⟨b, hb⟩
  obtain ⟨q, hq⟩ := Polynomial.mem_lifts _ |>.1 hlift
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact hp0 ((Polynomial.map_eq_zero_iff (algebraMap Kt (MF M)).injective).1 hq.symm)
  refine IsAlgebraic.isIntegral ⟨q, hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, ← Polynomial.eval₂_eq_eval_map,
    ← Polynomial.aeval_def, minpoly.aeval]

open scoped Classical in
/-- **The finite fibres over `j ≠ 0, 1728`** (F5–F9), with rationality of the places. -/
theorem finite_fibre_spec (hM2 : 2 ≤ M) {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728) :
    ∃ π : PlaceOver M H a ≃ Marking M H a,
      (∀ v : PlaceOver M H a, Specializes M H (orbitCoeff M H κ hM2) v.1 (π v)) ∧
      ∀ v : PlaceOver M H a, v.1.IsRational := by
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
  -- The marked bijection sends `c_n` to the coefficients of `B_P`.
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
  -- Orbit polynomials over `Ω` come from `ℚbar(X)(E[M])`.
  have horbit : ∀ P' : (genericCurve.baseChange (MF M)).toAffine.Point,
      orbitPoly genericCurve M H (Point.map (inclB M) P') =
        (orbitPolyW M H (genericCurve.baseChange (MF M)) P').map (inclB M : MF M →+* Ogen) := by
    intro P'
    rw [orbitPoly_eq_orbitPolyW, orbitPolyW_map]
  -- Every class gives an embedding into `ℚbar(X)(E[M])`.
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
  -- The place `W₀` over `a`, reduction, and FLT's description of the places over `a`.
  obtain ⟨W₀, hW₀⟩ := exists_place_over M a
  obtain ⟨Red, hRedinj, hRedcoeff⟩ := exists_red M H ha0 ha1 W₀ hW₀
  obtain ⟨hfin, hgal⟩ := tM_finiteDimensional_isGalois M
  obtain ⟨P₀, hP₀⟩ := exists_addOrderOf_generic M κ hM2
  let s₀ : XH (genericCurve.baseChange Ogen).toAffine.Point M H := ⟨orb H P₀, P₀, hP₀, rfl⟩
  have hjt : ∀ s : XH (genericCurve.baseChange Ogen).toAffine.Point M H,
      mkψ M H (Φ s).1 (hφmem s) (jBar M H) = tM M := by
    intro s
    apply Subtype.ext
    show (Φ s).1 (jBar M H) = algebraMap Kgen Ogen RatFunc.X
    rw [(Φ s).2 _ rfl, hjX]
  obtain ⟨-, hover, hall, -, -⟩ := Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois ℚbar
    (jBar M H) (tM M) a (mkψ M H (Φ s₀).1 (hφmem s₀)) (hjt s₀) hfin hgal
    (embedding_isIntegral M H) W₀ hW₀
  -- KEY: the coefficient specialization along any embedding.
  have hkey : ∀ (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MF M) (hψ : ψ (jBar M H) = tM M)
      (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M),
      (Φ ⟨orb H P, P, hP, rfl⟩).1 = (inclQ M).comp ψ →
      ∀ P' : (genericCurve.baseChange (MF M)).toAffine.Point, Point.map (inclB M) P' = P →
      ∃ hQ : addOrderOf (Red P') = M, Specializes M H c
        (W₀.restrictAlong ψ (embedding_isIntegral M H ψ hψ))
        (⟨orb H (Red P'), Red P', hQ, rfl⟩ : Marking M H a) := by
    intro ψ hψ P hP hΦψ P' hP'
    have hP'tors : M • P' = 0 := by
      apply Point.map_injective (inclB M)
      rw [map_nsmul, hP', map_zero, nsmul_of_addOrderOf_eq hP]
    have hordP' : addOrderOf P' = M := by
      rw [← addOrderOf_injective _ (Point.map_injective (inclB M)) P', hP', hP]
    have hQ : addOrderOf (Red P') = M := by
      rw [addOrderOf_eq_of_injOn Red hRedinj hP'tors, hordP']
    refine ⟨hQ, fun n => ?_⟩
    have hψc : ψ (c n) = (orbitPolyW M H (genericCurve.baseChange (MF M)) P').coeff n := by
      apply (inclB M).injective
      show inclB M (ψ (c n)) = inclB M _
      have h1 : inclB M (ψ (c n)) = (Φ ⟨orb H P, P, hP, rfl⟩).1 (c n) := by
        rw [hΦψ]
        rfl
      rw [h1, hcoeffΦ P hP n, ← hP', horbit, Polynomial.coeff_map]
      rfl
    obtain ⟨hmem, hval⟩ := hRedcoeff P' hP'tors n
    rw [← hψc] at hmem hval
    obtain ⟨hmem', hval'⟩ := evalAt_restrictAlong ψ (embedding_isIntegral M H ψ hψ) W₀
      (place_isRational M W₀) hmem
    refine ⟨hmem', ?_⟩
    rw [hval', hval, markingPoly_mk M H (Red P') hQ, orbitPoly_eq_orbitPolyW]
  -- The marking attached to a place is unique.
  have huniq : ∀ (v : Place ℚbar (xHFunctionFieldBar M H)) (s s' : Marking M H a),
      Specializes M H c v s → Specializes M H c v s' → s = s' := by
    intro v s s' hs hs'
    apply markingPoly_injective M H hM2 ha0 ha1
    ext n
    rw [← (hs n).2, ← (hs' n).2]
  -- Data for each place over `a`.
  have hdata : ∀ v : PlaceOver M H a, ∃ (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MF M)
      (hψ : ψ (jBar M H) = tM M), W₀.restrictAlong ψ (embedding_isIntegral M H ψ hψ) = v.1 :=
    fun v => hall v.1 v.2
  -- Classes attached to embeddings.
  have hclass : ∀ (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MF M), ψ (jBar M H) = tM M →
      ∃ (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M),
        (Φ ⟨orb H P, P, hP, rfl⟩).1 = (inclQ M).comp ψ := by
    intro ψ hψ
    have hcond : ∀ y : xHFunctionFieldBar M H, (y : LaurentSeries ℚbar) = jqModC ℚbar →
        (inclQ M).comp ψ y = algebraMap BaseJ Ogen genericCurve.j := by
      intro y hy
      rw [hjBar y hy, AlgHom.comp_apply, hψ, hjX]
      rfl
    set s := Φ.symm ⟨(inclQ M).comp ψ, hcond⟩ with hsdef
    have hs := s.2.choose_spec
    refine ⟨s.2.choose, hs.1, ?_⟩
    have hseq : (⟨orb H s.2.choose, s.2.choose, hs.1, rfl⟩ :
        XH (genericCurve.baseChange Ogen).toAffine.Point M H) = s := Subtype.ext hs.2.symm
    rw [hseq, hsdef, Equiv.apply_symm_apply]
  have hexists : ∀ v : PlaceOver M H a, ∃ s : Marking M H a, Specializes M H c v.1 s := by
    intro v
    obtain ⟨ψ, hψ, hv⟩ := hdata v
    obtain ⟨P, hP, hΦψ⟩ := hclass ψ hψ
    obtain ⟨P', hP'⟩ := exists_preimage_MF M P (nsmul_of_addOrderOf_eq hP)
    obtain ⟨hQ, hspec⟩ := hkey ψ hψ P hP hΦψ P' hP'
    rw [hv] at hspec
    exact ⟨_, hspec⟩
  choose π hπ using hexists
  -- Injectivity.
  have hinj : Function.Injective π := by
    intro v v' hvv'
    obtain ⟨ψ, hψ, hv⟩ := hdata v
    obtain ⟨ψ', hψ', hv'⟩ := hdata v'
    obtain ⟨P, hP, hΦψ⟩ := hclass ψ hψ
    obtain ⟨P₂, hP₂, hΦψ'⟩ := hclass ψ' hψ'
    obtain ⟨P', hP'⟩ := exists_preimage_MF M P (nsmul_of_addOrderOf_eq hP)
    obtain ⟨P₂', hP₂'⟩ := exists_preimage_MF M P₂ (nsmul_of_addOrderOf_eq hP₂)
    obtain ⟨hQ, hspec⟩ := hkey ψ hψ P hP hΦψ P' hP'
    obtain ⟨hQ₂, hspec₂⟩ := hkey ψ' hψ' P₂ hP₂ hΦψ' P₂' hP₂'
    rw [hv] at hspec
    rw [hv'] at hspec₂
    have e1 := huniq v.1 _ _ (hπ v) hspec
    have e2 := huniq v'.1 _ _ (hπ v') hspec₂
    have horb : orb H (Red P') = orb H (Red P₂') := by
      have := congrArg Subtype.val (e1.symm.trans (hvv'.trans e2))
      exact this
    have hP'tors : M • P' = 0 := by
      apply Point.map_injective (inclB M)
      rw [map_nsmul, hP', map_zero, nsmul_of_addOrderOf_eq hP]
    have hP₂'tors : M • P₂' = 0 := by
      apply Point.map_injective (inclB M)
      rw [map_nsmul, hP₂', map_zero, nsmul_of_addOrderOf_eq hP₂]
    have hmem : Red P₂' ∈ orb H (Red P') :=
      horb ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hQ₂)
    obtain ⟨u, hu, hRu⟩ := hmem
    have hP₂eq : P₂' = ((u : ZMod M).val) • P' := by
      refine hRedinj _ _ hP₂'tors (by rw [smul_comm, hP'tors, smul_zero]) ?_
      rw [hRu, map_nsmul]
    have horbP : orb H P₂ = orb H P := by
      apply orb_eq_of_mem H (nsmul_of_addOrderOf_eq hP)
      refine ⟨u, hu, ?_⟩
      rw [← hP₂', ← hP', hP₂eq, map_nsmul]
    have hsEq : (⟨orb H P, P, hP, rfl⟩ : XH (genericCurve.baseChange Ogen).toAffine.Point M H) =
        ⟨orb H P₂, P₂, hP₂, rfl⟩ := Subtype.ext horbP.symm
    have hψψ : ψ = ψ' := by
      have h1 : (inclQ M).comp ψ = (inclQ M).comp ψ' := by
        rw [← hΦψ, ← hΦψ', hsEq]
      apply AlgHom.ext
      intro f
      exact (inclQ M).injective (DFunLike.congr_fun h1 f)
    subst hψψ
    exact Subtype.ext (hv.symm.trans hv')
  -- Surjectivity.
  have hsurj : Function.Surjective π := by
    intro sa
    obtain ⟨hQa, hsa⟩ := sa.2.choose_spec
    set Q := sa.2.choose with hQdef
    -- `Red` is onto the `M`-torsion of `E_a`.
    have hM0 : ((M : ℕ) : Ogen) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    have hMa : ((M : ℕ) : ℚbar) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    let T₁ := {P' : (genericCurve.baseChange (MF M)).toAffine.Point // M • P' = 0}
    let T₂ := {Q' : ((fibreCurve a).baseChange ℚbar).toAffine.Point // M • Q' = 0}
    let T₀ := {P : (genericCurve.baseChange Ogen).toAffine.Point // M • P = 0}
    have hcard₂ : Nat.card T₂ = M ^ 2 := by
      rw [← WeierstrassCurve.card_torsion_of_isAlgClosed (K := ℚbar) (fibreCurve a) hMa]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun Q' => by
        rw [Submodule.mem_torsionBy_iff, natCast_zsmul])
    have hcard₀ : Nat.card T₀ = M ^ 2 := by
      rw [← WeierstrassCurve.card_torsion_of_isAlgClosed (K := Ogen) genericCurve hM0]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun Q' => by
        rw [Submodule.mem_torsionBy_iff, natCast_zsmul])
    have hcard₁ : Nat.card T₁ = M ^ 2 := by
      rw [← hcard₀]
      refine Nat.card_eq_of_bijective (fun P' => ⟨Point.map (inclB M) P'.1, by
        rw [← map_nsmul, P'.2, map_zero]⟩) ⟨fun P₁ P₂ h => Subtype.ext
          (Point.map_injective _ (congrArg Subtype.val h)), fun P => ?_⟩
      obtain ⟨P', hP'⟩ := exists_preimage_MF M P.1 P.2
      refine ⟨⟨P', ?_⟩, Subtype.ext hP'⟩
      apply Point.map_injective (inclB M)
      rw [map_nsmul, hP', map_zero, P.2]
    haveI : Finite T₂ := Nat.finite_of_card_ne_zero (by rw [hcard₂]; exact pow_ne_zero _ (NeZero.ne M))
    let f : T₁ → T₂ := fun P' => ⟨Red P'.1, by rw [← map_nsmul, P'.2, map_zero]⟩
    have hfbij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).2
      ⟨fun P₁ P₂ h => Subtype.ext (hRedinj _ _ P₁.2 P₂.2 (congrArg Subtype.val h)),
        by rw [hcard₁, hcard₂]⟩
    obtain ⟨⟨P', hP'tors⟩, hP'Q⟩ := hfbij.2 ⟨Q, by rw [nsmul_of_addOrderOf_eq hQa]⟩
    have hRQ : Red P' = Q := congrArg Subtype.val hP'Q
    have hordP' : addOrderOf P' = M := by
      rw [← addOrderOf_eq_of_injOn Red hRedinj hP'tors, hRQ, hQa]
    set P := Point.map (inclB M) P' with hPdef
    have hP : addOrderOf P = M := by
      rw [hPdef, addOrderOf_injective _ (Point.map_injective _), hordP']
    let s : XH (genericCurve.baseChange Ogen).toAffine.Point M H := ⟨orb H P, P, hP, rfl⟩
    set ψ := mkψ M H (Φ s).1 (hφmem s) with hψdef
    have hψ : ψ (jBar M H) = tM M := hjt s
    have hΦψ : (Φ ⟨orb H P, P, hP, rfl⟩).1 = (inclQ M).comp ψ := (inclQ_comp_mkψ M H _ _).symm
    obtain ⟨hQ', hspec⟩ := hkey ψ hψ P hP hΦψ P' rfl
    let v : PlaceOver M H a := ⟨W₀.restrictAlong ψ (embedding_isIntegral M H ψ hψ), hover ψ hψ⟩
    refine ⟨v, ?_⟩
    have := huniq v.1 _ _ (hπ v) hspec
    rw [this]
    apply Subtype.ext
    show orb H (Red P') = sa.1
    rw [hRQ, hsa]
  have hrat : ∀ v : PlaceOver M H a, v.1.IsRational := by
    intro v
    obtain ⟨ψ, hψ, hv⟩ := hdata v
    rw [← hv]
    exact isRational_restrictAlong ψ _ W₀ (place_isRational M W₀)
  exact ⟨Equiv.ofBijective π ⟨hinj, hsurj⟩, fun v => hπ v, hrat⟩

open scoped Classical in
/-- **The finite fibres over `j ≠ 0, 1728`** (F5–F9). -/
theorem finite_fibre (hM2 : 2 ≤ M) {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728) :
    FiniteFibreTarget M H κ hM2 a := by
  obtain ⟨π, hπ, -⟩ := finite_fibre_spec M H κ hM2 ha0 ha1
  exact ⟨π, hπ⟩

open scoped Classical in
/-- The marking of a place over `a ≠ 0, 1728` is determined by the coefficient values. -/
theorem specializes_unique (hM2 : 2 ≤ M) {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728)
    (v : Place ℚbar (xHFunctionFieldBar M H)) (s s' : Marking M H a)
    (hs : Specializes M H (orbitCoeff M H κ hM2) v s)
    (hs' : Specializes M H (orbitCoeff M H κ hM2) v s') : s = s' := by
  apply markingPoly_injective M H hM2 ha0 ha1
  ext n
  rw [← (hs n).2, ← (hs' n).2]

end Paper60.Descent

#print axioms Paper60.Descent.finite_fibre_spec
#print axioms Paper60.Descent.finite_fibre
#print axioms Paper60.Descent.specializes_unique
