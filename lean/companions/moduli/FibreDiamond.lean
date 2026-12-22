import FibreActions
import Definitions.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial

/-!
# The diamond law on the finite fibres

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue item F10 (diamond part)
of `queue/HANDOFF.md`.

* `shiftCoeff hM2 e n ∈ F_H`: the coefficients of `∏_{u ∈ H} (T - W_{u e})`; `shiftCoeff 1 = c`.
* `diamond_shiftCoeff`: Paper 60's diamond `D_d = diamondAutHBar M H d` (pullback on functions)
  sends `c^{(e)}` to `c^{(e d⁻¹)}`; `diamond_jBar`: it fixes `j`.
* `finite_fibre_shift`: at a place `v` over `a ≠ 0, 1728` with marking `±H·Q`, the value of
  `c^{(e)}_n` is the `n`-th coefficient of the orbit polynomial of `e Q`.
* `finite_fibre_diamond` (F10, diamond law): for the pushforward `D_d • v` of places
  (valuation ring `D_d(O_v)`), `π(D_d • v) = ±H·(d Q)` when `π(v) = ±H·Q`. Equivalently, the
  pullback `D_d` on functions corresponds to the label change `t ↦ t d⁻¹` on Weber functions and
  to `Q ↦ d⁻¹ Q` on markings.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
  Paper60.OggPort
open scoped MatrixGroups

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq val_mul_nsmul val_one_nsmul
    exists_gamma0_diag gamma0Units_eq_of_entry mem_GammaH_of_gamma0Units_mem gamma0Units_mem_of_mem)
open P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD
  (c₆_ne_zero_of_transcendental_j)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

local instance : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
  CyclotomicField.isCyclotomicExtension M ℚ

section Shift

open scoped Classical in
/-- The `n`-th coefficient of `∏_{u ∈ H} (T - W_{u e})` as a Laurent series. -/
def shiftCoeffSeries (e : (ZMod M)ˣ) (n : ℕ) : LaurentSeries ℚbar :=
  (∏ u : H, (Polynomial.X - Polynomial.C
    (weberSeries ℚbar M (κ (levelCyclotomicRoot M)) ((u : (ZMod M)ˣ) * e)))).coeff n

open scoped Classical in
theorem shiftCoeffSeries_eq (w : (ZMod M)ˣ → qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥))
    (hw : ∀ t, (w t : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) t)
    (e : (ZMod M)ˣ) (n : ℕ) :
    shiftCoeffSeries M H κ e n =
      (((∏ u : H, (Polynomial.X - Polynomial.C (w ((u : (ZMod M)ˣ) * e)))).coeff n :
        qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) : LaurentSeries ℚbar) := by
  have hmap : (∏ u : H, (Polynomial.X - Polynomial.C (w ((u : (ZMod M)ˣ) * e)))).map
      (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)).val.toRingHom =
      ∏ u : H, (Polynomial.X - Polynomial.C
        (weberSeries ℚbar M (κ (levelCyclotomicRoot M)) ((u : (ZMod M)ˣ) * e))) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    exact hw _
  rw [shiftCoeffSeries, ← hmap, Polynomial.coeff_map]
  rfl

open scoped Classical in
/-- The Fourier orbit polynomial with shifted labels, its invariance and its diamond law. -/
theorem shift_poly_facts (hM2 : 2 ≤ M) :
    ∃ (ρ : CongruenceSubgroup.Gamma0 M →* (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) ≃ₐ[ℚbar]
        qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)))
      (w : (ZMod M)ˣ → qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
      IsDiamondPullbackModL ℚbar M ⊥ ρ ∧
      (∀ t, (w t : LaurentSeries ℚbar) = weberSeries ℚbar M (κ (levelCyclotomicRoot M)) t) ∧
      (∀ γ t, ρ γ (w t) = w (t * (CohCarrier.gamma0Units M γ)⁻¹)) ∧
      (∀ (H' : Subgroup (ZMod M)ˣ) (y : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)),
        (y : LaurentSeries ℚbar) ∈ qExpFunctionFieldC ℚbar (CohCarrier.GammaH M H') ↔
          ∀ γ : CongruenceSubgroup.Gamma0 M, (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H' →
            ρ γ y = y) := by
  have hM : (M : ℚbar) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hζ : IsPrimitiveRoot (κ (levelCyclotomicRoot M)) M :=
    (IsCyclotomicExtension.zeta_spec M ℚ (CyclotomicField M ℚ)).map_of_injective κ.injective
  obtain ⟨ρ, hρ, hfixH⟩ :=
    ModularCurve.exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff ℚbar M hM
  obtain ⟨w₁, w₂, hw₁, -, hwρ⟩ :=
    ModularCurve.exists_qExpFunctionFieldC_gammaH_bot_coe_eq_toricPoint_pow_and_diamondPullbackModL_apply_eq
      ℚbar M hM2 _ hζ
  exact ⟨ρ, w₁, hρ, hw₁, fun γ t => (hwρ ρ hρ γ t).1, hfixH⟩

open scoped Classical in
theorem shiftCoeffSeries_mem (hM2 : 2 ≤ M) (e : (ZMod M)ˣ) (n : ℕ) :
    shiftCoeffSeries M H κ e n ∈ xHFunctionFieldBar M H := by
  obtain ⟨ρ, w, hρ, hw, hwρ, hfixH⟩ := shift_poly_facts M κ hM2
  let poly : Polynomial (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) :=
    ∏ u : H, (Polynomial.X - Polynomial.C (w ((u : (ZMod M)ˣ) * e)))
  have hfixpoly : ∀ γ : CongruenceSubgroup.Gamma0 M, (γ : SL(2, ℤ)) ∈ CohCarrier.GammaH M H →
      poly.map (ρ γ : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+*
        qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) = poly := by
    intro γ hγ
    have hd : CohCarrier.gamma0Units M γ ∈ H := gamma0Units_mem_of_mem M γ hγ
    simp only [poly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    refine Fintype.prod_equiv
      (Equiv.mulRight (⟨(CohCarrier.gamma0Units M γ)⁻¹, inv_mem hd⟩ : H)) _ _ ?_
    intro u
    rw [Equiv.coe_mulRight, Subgroup.coe_mul]
    congr 2
    show ρ γ (w _) = _
    rw [hwρ]
    exact congrArg w (mul_right_comm _ _ _)
  rw [shiftCoeffSeries_eq M H κ w hw e n, xHFunctionFieldBar_eq]
  refine (hfixH H (poly.coeff n)).2 fun γ hγ => ?_
  have := Polynomial.ext_iff.1 (hfixpoly γ hγ) n
  rw [Polynomial.coeff_map] at this
  exact this

/-- The shifted coefficients `c^{(e)}_n ∈ F_H`. -/
def shiftCoeff (hM2 : 2 ≤ M) (e : (ZMod M)ˣ) (n : ℕ) : xHFunctionFieldBar M H :=
  ⟨shiftCoeffSeries M H κ e n, shiftCoeffSeries_mem M H κ hM2 e n⟩

theorem shiftCoeff_one (hM2 : 2 ≤ M) (n : ℕ) :
    shiftCoeff M H κ hM2 1 n = orbitCoeff M H κ hM2 n := by
  apply Subtype.ext
  show shiftCoeffSeries M H κ 1 n = orbitCoeffSeries M H κ n
  simp only [shiftCoeffSeries, orbitCoeffSeries, mul_one]

open scoped Classical in
/-- **The diamond on the shifted coefficients**: `D_d (c^{(e)}) = c^{(e d⁻¹)}`. -/
theorem diamond_shiftCoeff (hM2 : 2 ≤ M) (d e : (ZMod M)ˣ) (n : ℕ) :
    diamondAutHBar M H d (shiftCoeff M H κ hM2 e n) = shiftCoeff M H κ hM2 (e * d⁻¹) n := by
  obtain ⟨ρ, w, hρ, hw, hwρ, -⟩ := shift_poly_facts M κ hM2
  obtain ⟨γ, -, hγ1⟩ := exists_gamma0_diag M d⁻¹
  have hγu : CohCarrier.gamma0Units M γ = d := by
    have := gamma0Units_eq_of_entry M γ d⁻¹⁻¹ hγ1
    rwa [inv_inv] at this
  let poly : (ZMod M)ˣ → Polynomial (qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) :=
    fun e' => ∏ u : H, (Polynomial.X - Polynomial.C (w ((u : (ZMod M)ˣ) * e')))
  have hincl : ∀ e', inclBar M H (shiftCoeff M H κ hM2 e' n) = (poly e').coeff n := fun e' =>
    Subtype.ext (shiftCoeffSeries_eq M H κ w hw e' n)
  have hmap : (poly e).map (ρ γ : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+*
      qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) = poly (e * d⁻¹) := by
    simp only [poly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_congr rfl fun u _ => ?_
    congr 2
    show ρ γ (w _) = _
    rw [hwρ, hγu, mul_assoc]
  apply RingHom.injective (inclBar M H).toRingHom
  show inclBar M H _ = inclBar M H _
  rw [← hγu, ← rho_inclBar M H ρ hρ γ, hγu, hincl, hincl, ← hmap, Polynomial.coeff_map]
  rfl

include κ in
/-- Paper 60's diamond fixes `j`. -/
theorem diamond_jBar (hM2 : 2 ≤ M) (d : (ZMod M)ˣ) :
    diamondAutHBar M H d (jBar M H) = jBar M H := by
  obtain ⟨ρ, w, hρ, hw, hwρ, hfixH⟩ := shift_poly_facts M κ hM2
  obtain ⟨γ, -, hγ1⟩ := exists_gamma0_diag M d⁻¹
  have hγu : CohCarrier.gamma0Units M γ = d := by
    have := gamma0Units_eq_of_entry M γ d⁻¹⁻¹ hγ1
    rwa [inv_inv] at this
  apply RingHom.injective (inclBar M H).toRingHom
  show inclBar M H _ = inclBar M H _
  rw [← hγu, ← rho_inclBar M H ρ hρ γ]
  have hmem : ((inclBar M H (jBar M H) : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) :
      LaurentSeries ℚbar) ∈ qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊤) :=
    IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
  exact (hfixH ⊤ _).1 hmem γ (mem_GammaH_of_gamma0Units_mem M γ (Subgroup.mem_top _))

end Shift

section Fibre

open scoped Classical in
/-- **Shifted coefficients on a finite fibre.** At a place `v` over `a ≠ 0, 1728` there is a
point `Q` of exact order `M` of `E_a(ℚbar)` such that `v` has marking `±H·Q` and every shifted
coefficient `c^{(e)}_n` is regular at `v` with value the coefficient of the orbit polynomial of
`e Q`. -/
theorem finite_fibre_shift (hM2 : 2 ≤ M) {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728)
    (v : PlaceOver M H a) :
    ∃ (Q : ((fibreCurve a).baseChange ℚbar).toAffine.Point) (hQ : addOrderOf Q = M),
      Specializes M H (orbitCoeff M H κ hM2) v.1 (⟨orb H Q, Q, hQ, rfl⟩ : Marking M H a) ∧
      ∀ (e : (ZMod M)ˣ) (n : ℕ), shiftCoeff M H κ hM2 e n ∈ v.1.toValuationSubring ∧
        v.1.evalAt (shiftCoeff M H κ hM2 e n) =
          (orbitPolyW M H ((fibreCurve a).baseChange ℚbar) ((e : ZMod M).val • Q)).coeff n := by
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
  have hcoeffΦe : ∀ (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M)
      (e : (ZMod M)ˣ) n, (Φ ⟨orb H P, P, hP, rfl⟩).1 (shiftCoeff M H κ hM2 e n) =
        (orbitPoly genericCurve M H ((e : ZMod M).val • P)).coeff n := by
    intro P hP e n
    have hP0 := nsmul_of_addOrderOf_eq hP
    have hmap : (∏ u : H, (Polynomial.X - Polynomial.C (w ((u : (ZMod M)ˣ) * e)))).map
        ((ψ₁ P : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥) →+* Ogen)) =
        orbitPoly genericCurve M H ((e : ZMod M).val • P) := by
      unfold orbitPoly
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      obtain ⟨a', b, h, hPa, hra⟩ := hweb P hP ((u : (ZMod M)ˣ) * e) (w _) (hw _)
      rw [Units.val_mul, val_mul_nsmul hP0] at hPa
      rw [hPa, weberValue_some, eq_div_iff hc₆, mul_comm]
      exact hra.symm
    rw [hres P hP (shiftCoeff M H κ hM2 e n) _ (shiftCoeffSeries_eq M H κ w hw e n), ← hmap,
      Polynomial.coeff_map]
    rfl
  have hcoeffΦ : ∀ (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : addOrderOf P = M) n,
      (Φ ⟨orb H P, P, hP, rfl⟩).1 (c n) = (orbitPoly genericCurve M H P).coeff n := by
    intro P hP n
    rw [hcdef, ← shiftCoeff_one M H κ hM2, hcoeffΦe P hP 1 n, Units.val_one,
      val_one_nsmul (nsmul_of_addOrderOf_eq hP)]
  obtain ⟨-, -, -, hgen⟩ := orbitCoeff_spec M H κ hM2
  have hjBar : ∀ y : xHFunctionFieldBar M H, (y : LaurentSeries ℚbar) = jqModC ℚbar →
      y = jBar M H := fun y hy => Subtype.ext hy
  have horbit : ∀ P' : (genericCurve.baseChange (MF M)).toAffine.Point,
      orbitPoly genericCurve M H (Point.map (inclB M) P') =
        (orbitPolyW M H (genericCurve.baseChange (MF M)) P').map (inclB M : MF M →+* Ogen) := by
    intro P'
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
  obtain ⟨-, -, hall, -, -⟩ := Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois ℚbar
    (jBar M H) (tM M) a (mkψ M H (Φ s₀).1 (hφmem s₀)) (hjt s₀) hfin hgal
    (embedding_isIntegral M H) W₀ hW₀
  obtain ⟨ψ, hψ, hv⟩ := hall v.1 v.2
  have hcond : ∀ y : xHFunctionFieldBar M H, (y : LaurentSeries ℚbar) = jqModC ℚbar →
      (inclQ M).comp ψ y = algebraMap BaseJ Ogen genericCurve.j := by
    intro y hy
    rw [hjBar y hy, AlgHom.comp_apply, hψ, hjX]
    rfl
  set s := Φ.symm ⟨(inclQ M).comp ψ, hcond⟩ with hsdef
  obtain ⟨hP, hsP⟩ := s.2.choose_spec
  set P := s.2.choose with hPdef
  have hΦψ : (Φ ⟨orb H P, P, hP, rfl⟩).1 = (inclQ M).comp ψ := by
    have hseq : (⟨orb H P, P, hP, rfl⟩ :
        XH (genericCurve.baseChange Ogen).toAffine.Point M H) = s := Subtype.ext hsP.symm
    rw [hseq, hsdef, Equiv.apply_symm_apply]
  obtain ⟨P', hP'⟩ := exists_preimage_MF M P (nsmul_of_addOrderOf_eq hP)
  have hP'tors : M • P' = 0 := by
    apply Point.map_injective (inclB M)
    rw [map_nsmul, hP', map_zero, nsmul_of_addOrderOf_eq hP]
  have hordP' : addOrderOf P' = M := by
    rw [← addOrderOf_injective _ (Point.map_injective (inclB M)) P', hP', hP]
  have hQ : addOrderOf (Red P') = M := by
    rw [addOrderOf_eq_of_injOn Red hRedinj hP'tors, hordP']
  have hshift : ∀ (e : (ZMod M)ˣ) (n : ℕ), shiftCoeff M H κ hM2 e n ∈ v.1.toValuationSubring ∧
      v.1.evalAt (shiftCoeff M H κ hM2 e n) =
        (orbitPolyW M H ((fibreCurve a).baseChange ℚbar) ((e : ZMod M).val • Red P')).coeff n := by
    intro e n
    have heP : Point.map (inclB M) ((e : ZMod M).val • P') = (e : ZMod M).val • P := by
      rw [map_nsmul, hP']
    have hψc : ψ (shiftCoeff M H κ hM2 e n) =
        (orbitPolyW M H (genericCurve.baseChange (MF M)) ((e : ZMod M).val • P')).coeff n := by
      apply (inclB M).injective
      show inclB M (ψ (shiftCoeff M H κ hM2 e n)) = inclB M _
      have h1 : inclB M (ψ (shiftCoeff M H κ hM2 e n)) =
          (Φ ⟨orb H P, P, hP, rfl⟩).1 (shiftCoeff M H κ hM2 e n) := by
        rw [hΦψ]
        rfl
      rw [h1, hcoeffΦe P hP e n, ← heP, horbit, Polynomial.coeff_map]
      rfl
    obtain ⟨hmem, hval⟩ := hRedcoeff ((e : ZMod M).val • P')
      (by rw [smul_comm, hP'tors, smul_zero]) n
    rw [← hψc] at hmem hval
    obtain ⟨hmem', hval'⟩ := evalAt_restrictAlong ψ (embedding_isIntegral M H ψ hψ) W₀
      (place_isRational M W₀) hmem
    rw [hv] at hmem' hval'
    refine ⟨hmem', ?_⟩
    rw [hval', hval, map_nsmul]
  refine ⟨Red P', hQ, fun n => ?_, hshift⟩
  obtain ⟨hmem, hval⟩ := hshift 1 n
  rw [shiftCoeff_one] at hmem hval
  refine ⟨hmem, ?_⟩
  rw [hval, markingPoly_mk M H (Red P') hQ, orbitPoly_eq_orbitPolyW, Units.val_one,
    val_one_nsmul (nsmul_of_addOrderOf_eq hQ)]

include κ in
/-- The diamond carries places over `a` to places over `a`. -/
theorem diamond_isOver (hM2 : 2 ≤ M) (d : (ZMod M)ˣ) {a : ℚbar}
    {v : Place ℚbar (xHFunctionFieldBar M H)} (hv : IsOver M H a v) :
    IsOver M H a (diamondAutHBar M H d • v) := by
  unfold IsOver at hv ⊢
  have h := Place.ord_smul (diamondAutHBar M H d) v
    (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) a)
  rw [map_sub, diamond_jBar M H κ hM2 d, AlgEquiv.commutes] at h
  rw [h]
  exact hv

open scoped Classical in
/-- **F10, diamond law.** If `v` over `a ≠ 0, 1728` has marking `±H·Q`, then the pushforward
`D_d • v` (valuation ring `D_d(O_v)`, where `D_d = diamondAutHBar M H d` is Paper 60's diamond
pulling back functions) has marking `±H·(d Q)`. -/
theorem finite_fibre_diamond (hM2 : 2 ≤ M) {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728)
    (d : (ZMod M)ˣ) (v : PlaceOver M H a) (Q : ((fibreCurve a).baseChange ℚbar).toAffine.Point)
    (hQ : addOrderOf Q = M)
    (hv : Specializes M H (orbitCoeff M H κ hM2) v.1 (⟨orb H Q, Q, hQ, rfl⟩ : Marking M H a)) :
    ∃ hdQ : addOrderOf ((d : ZMod M).val • Q) = M,
      Specializes M H (orbitCoeff M H κ hM2) (diamondAutHBar M H d • v.1)
        (⟨orb H ((d : ZMod M).val • Q), (d : ZMod M).val • Q, hdQ, rfl⟩ : Marking M H a) := by
  have hdQ : addOrderOf ((d : ZMod M).val • Q) = M := by
    rw [Nat.Coprime.addOrderOf_nsmul (by rw [hQ]; exact (ZMod.val_coe_unit_coprime d).symm), hQ]
  refine ⟨hdQ, ?_⟩
  obtain ⟨Q', hQ', hspec, hshift⟩ := finite_fibre_shift M H κ hM2 ha0 ha1 v
  have hsame := specializes_unique M H κ hM2 ha0 ha1 v.1 _ _ hspec hv
  have horbQ : orb H Q' = orb H Q := congrArg Subtype.val hsame
  obtain ⟨-, -, hrat⟩ := finite_fibre_spec M H κ hM2 ha0 ha1
  have hvrat : v.1.IsRational := hrat v
  intro n
  have hcn : orbitCoeff M H κ hM2 n =
      diamondAutHBar M H d (shiftCoeff M H κ hM2 d n) := by
    rw [diamond_shiftCoeff, mul_inv_cancel, shiftCoeff_one]
  obtain ⟨hmem, hval⟩ := hshift d n
  have hmem' := (Place.mem_smul_toValuationSubring_iff (diamondAutHBar M H d) v.1 _).2 hmem
  rw [← hcn] at hmem'
  refine ⟨hmem', ?_⟩
  rw [hcn, Place.evalAt_smul (diamondAutHBar M H d) v.1 hvrat hmem, hval,
    markingPoly_mk M H _ hdQ]
  have hQ'mem : Q' ∈ orb H Q := horbQ ▸ mem_orb_self H (nsmul_of_addOrderOf_eq hQ')
  obtain ⟨u, hu, hQ'u⟩ := hQ'mem
  have hdQ' : addOrderOf ((d : ZMod M).val • Q') = M := by
    rw [Nat.Coprime.addOrderOf_nsmul (by rw [hQ']; exact (ZMod.val_coe_unit_coprime d).symm), hQ']
  have hdorb : orb H ((d : ZMod M).val • Q') = orb H ((d : ZMod M).val • Q) :=
    orb_eq_of_mem H (nsmul_of_addOrderOf_eq hdQ) ⟨u, hu, by rw [hQ'u, smul_comm]⟩
  rw [← orbitPoly_eq_orbitPolyW, orbitPoly_eq_of_orb_eq (fibreCurve a) M H hdQ' hdQ hdorb]

end Fibre

end Paper60.Descent

#print axioms Paper60.Descent.diamond_shiftCoeff
#print axioms Paper60.Descent.finite_fibre_shift
#print axioms Paper60.Descent.finite_fibre_diamond
