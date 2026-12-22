import FibreForgetFibre
import FibreExcCoeff

/-!
# The ordinary fibres are unramified

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026); an addition to queue items
E5/U1 (the weights at the ordinary fibres).

`finite_fibre_unramified`: for `a ≠ 0, 1728` and every place `v` of `F_H` over `j = a`,
`ord_v(j - a) = 1`. By FLT, `ord_v(j - a)` is the number of embeddings `ψ'` over `j ↦ t` with
`W₀ ∘ ψ' = v`, and these are `σ ∘ ψ` with `σ` in the stabilizer `D` of `W₀`. An element of `D`
fixes the values at `W₀`, so it fixes the Weber values of the reductions of the `M`-torsion
points; on `E_a` (`c₄ c₆ ≠ 0`) the Weber value determines a point up to sign, and the reduction is
injective on torsion, so `σ P' = ±P'` and `σ ∘ ψ = ψ`.
-/

set_option autoImplicit false
set_option maxHeartbeats 6400000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
  Paper60.OggPort

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq val_one_nsmul neg_mem_orb)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

section Stabilizer

variable (M : ℕ) [NeZero M]

theorem sigma_fix_KgenM (σ : MF M ≃ₐ[IntermediateField.adjoin ℚbar {tM M}] MF M) (r : Kgen) :
    σ (algebraMap Kgen (MF M) r) = algebraMap Kgen (MF M) r := by
  have hmem : algebraMap Kgen (MF M) r ∈
      (IntermediateField.adjoin ℚbar {tM M} : IntermediateField ℚbar (MF M)) := by
    rw [adjoin_tM_eq]
    exact ⟨r, rfl⟩
  exact σ.commutes ⟨_, hmem⟩

theorem algebraMap_BaseJ_MF (b : BaseJ) :
    algebraMap BaseJ (MF M) b = algebraMap Kgen (MF M) (b : Kgen) := rfl

/-- `σ` as a `BaseJ`-algebra map. -/
def sigmaBF (σ : MF M ≃ₐ[IntermediateField.adjoin ℚbar {tM M}] MF M) : MF M →ₐ[BaseJ] MF M :=
  { σ.toRingEquiv.toRingHom with
    commutes' := fun b => by
      show σ (algebraMap BaseJ _ b) = algebraMap BaseJ _ b
      rw [algebraMap_BaseJ_MF]
      exact sigma_fix_KgenM M σ _ }

theorem evalAt_sigmaF (W₀ : Place ℚbar (MF M)) (hrat : W₀.IsRational)
    (σ : MF M ≃ₐ[IntermediateField.adjoin ℚbar {tM M}] MF M)
    (hσ : SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar) • W₀ = W₀) {z : MF M}
    (hz : z ∈ W₀.toValuationSubring) :
    σ z ∈ W₀.toValuationSubring ∧ W₀.evalAt (σ z) = W₀.evalAt z := by
  obtain ⟨hmem, hval⟩ := evalAt_semilinear_smul (SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar))
    W₀ hrat hz
  rw [hσ] at hmem hval
  rw [SemilinearAut.baseAut_ofAlgAut] at hval
  exact ⟨hmem, hval⟩

open scoped Classical in
theorem orbitPolyW_bot {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (Q : W.toAffine.Point) (hQ : M • Q = 0) :
    orbitPolyW M ⊥ W Q = Polynomial.X - Polynomial.C (wv W Q) := by
  unfold orbitPolyW
  have hsub : ∀ u : (⊥ : Subgroup (ZMod M)ˣ), u = 1 := fun u =>
    Subtype.ext (Subgroup.mem_bot.1 u.2)
  refine (Finset.prod_eq_single (1 : (⊥ : Subgroup (ZMod M)ˣ))
    (fun u _ hu => absurd (hsub u) hu)
    (fun h => absurd (by convert Finset.mem_univ (1 : (⊥ : Subgroup (ZMod M)ˣ))) h)).trans ?_
  rw [OneMemClass.coe_one, Units.val_one, val_one_nsmul hQ]

theorem xc_eq_of_wv_eq {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {W : WeierstrassCurve F} (hc₄ : W.c₄ ≠ 0) (hc₆ : W.c₆ ≠ 0) {R R' : W.toAffine.Point}
    (hR : R ≠ 0) (hR' : R' ≠ 0) (h : wv W R = wv W R') : xc R = xc R' := by
  cases R with
  | zero => exact (hR rfl).elim
  | some x y hxy =>
    cases R' with
    | zero => exact (hR' rfl).elim
    | some x' y' hxy' =>
      rw [wv_some, wv_some, div_left_inj' hc₆] at h
      have h1 := mul_left_cancel₀ hc₄ h
      have h12 : (12 : F) * x = 12 * x' := by linear_combination h1
      rw [xc_some, xc_some]
      exact mul_left_cancel₀ (by norm_num) h12

end Stabilizer

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
include κ in
/-- **The ordinary fibres are unramified**: `ord_v(j - a) = 1` for `a ≠ 0, 1728`. -/
theorem finite_fibre_unramified (hM2 : 2 ≤ M) {a : ℚbar} (ha0 : a ≠ 0) (ha1 : a ≠ 1728)
    (v : PlaceOver M H a) :
    v.1.ord (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) a) = 1 := by
  obtain ⟨⟨ψ₀, hψ₀⟩, hemb⟩ := markedEmb_MF M κ hM2 H
  obtain ⟨W₀, hW₀⟩ := exists_place_over M a
  have hrat := place_isRational M W₀
  obtain ⟨Red, hRedinj, hRedall⟩ := exists_red_all M ha0 ha1 W₀ hW₀
  obtain ⟨hfin, hgal⟩ := tM_finiteDimensional_isGalois M
  obtain ⟨-, -, hall, hiff, hord5⟩ := Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois ℚbar
    (jBar M H) (tM M) a ψ₀ hψ₀ hfin hgal (embedding_isIntegral M H) W₀ hW₀
  obtain ⟨ψ, hψ, hv⟩ := hall v.1 v.2
  obtain ⟨P', hP'ord, hP'c, -⟩ := hemb ψ hψ
  have hP'tors := nsmul_of_addOrderOf_eq hP'ord
  obtain ⟨hc₄, hc₆⟩ := fibreCurve_c₄_c₆_ne_zero ha0 ha1
  -- Weber values commute with reduction.
  have hwvRed : ∀ Q, M • Q = 0 →
      -wv (genericCurve.baseChange (MF M)) Q ∈ W₀.toValuationSubring ∧
      W₀.evalAt (-wv (genericCurve.baseChange (MF M)) Q) =
        -wv ((fibreCurve a).baseChange ℚbar) (Red Q) := by
    intro Q hQ
    obtain ⟨hmem, hval⟩ := hRedall ⊥ Q hQ 0
    rw [orbitPolyW_bot M _ Q hQ] at hmem hval
    rw [orbitPolyW_bot M _ (Red Q) (by rw [← map_nsmul, hQ, map_zero])] at hval
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
      zero_sub] at hmem hval
    exact ⟨hmem, hval⟩
  have hne : ∀ {R : ((fibreCurve a).baseChange ℚbar).toAffine.Point}, addOrderOf R = M → R ≠ 0 := by
    intro R hR h0
    rw [h0, addOrderOf_zero] at hR
    omega
  -- The stabilizer of `W₀` fixes `ψ`.
  have hfix : ∀ σ : MF M ≃ₐ[IntermediateField.adjoin ℚbar {tM M}] MF M,
      SemilinearAut.ofAlgAut (σ.restrictScalars ℚbar) • W₀ = W₀ →
      ((σ : MF M →ₐ[IntermediateField.adjoin ℚbar {tM M}] MF M).restrictScalars ℚbar).comp ψ =
        ψ := by
    intro σ hσ
    have hσtors : M • Point.map (sigmaBF M σ) P' = 0 := by
      rw [← map_nsmul, hP'tors, map_zero]
    have hwv : wv ((fibreCurve a).baseChange ℚbar) (Red P') =
        wv ((fibreCurve a).baseChange ℚbar) (Red (Point.map (sigmaBF M σ) P')) := by
      obtain ⟨-, h1⟩ := hwvRed _ hσtors
      obtain ⟨hm2, h2⟩ := hwvRed P' hP'tors
      have hσwv : -wv (genericCurve.baseChange (MF M)) (Point.map (sigmaBF M σ) P') =
          σ (-wv (genericCurve.baseChange (MF M)) P') := by
        rw [wv_map genericCurve (sigmaBF M σ) P', map_neg]
        rfl
      rw [hσwv, (evalAt_sigmaF M W₀ hrat σ hσ hm2).2, h2] at h1
      exact neg_injective h1
    have hRord : addOrderOf (Red P') = M := by
      rw [addOrderOf_eq_of_injOn Red hRedinj hP'tors, hP'ord]
    have hRσord : addOrderOf (Red (Point.map (sigmaBF M σ) P')) = M := by
      rw [addOrderOf_eq_of_injOn Red hRedinj hσtors,
        addOrderOf_injective _ (Point.map_injective _), hP'ord]
    have hxc := xc_eq_of_wv_eq hc₄ hc₆ (hne hRord) (hne hRσord) hwv
    have hmem : Point.map (sigmaBF M σ) P' ∈ orb H P' := by
      rcases eq_or_eq_neg_of_xc_eq (hne hRord) (hne hRσord) hxc with h | h
      · rw [hRedinj _ _ hσtors hP'tors h]
        exact mem_orb_self H hP'tors
      · have h' : Red (Point.map (sigmaBF M σ) P') = Red (-P') := by rw [h, map_neg]
        rw [hRedinj _ _ hσtors (by rw [smul_neg, hP'tors, neg_zero]) h']
        exact neg_mem_orb H hP'tors (mem_orb_self H hP'tors)
    apply algHom_eq_of_coeff M H κ hM2
    · rw [AlgHom.comp_apply, hψ]
      exact sigma_fix_KgenM M σ RatFunc.X
    · intro n
      rw [AlgHom.comp_apply, hP'c]
      have hmap := orbitPolyW_map genericCurve M H (sigmaBF M σ) P'
      have := Polynomial.ext_iff.1 hmap n
      rw [Polynomial.coeff_map] at this
      have hσc : ((σ : MF M →ₐ[IntermediateField.adjoin ℚbar {tM M}] MF M).restrictScalars ℚbar)
          ((orbitPolyW M H (genericCurve.baseChange (MF M)) P').coeff n) =
          (orbitPolyW M H (genericCurve.baseChange (MF M)) (Point.map (sigmaBF M σ) P')).coeff n :=
        this
      rw [hσc, ← orbitPoly_eq_orbitPolyW, ← orbitPoly_eq_orbitPolyW,
        orbitPoly_eq_of_mem genericCurve M H hP'tors hmem]
  -- Count the embeddings restricting to `v`.
  rw [← hv, hord5 ψ hψ]
  rw [natCard_subtype_of_cover2 (fun ψ' : {ψ' : xHFunctionFieldBar M H →ₐ[ℚbar] MF M //
      ψ' (jBar M H) = tM M} => W₀.restrictAlong ψ'.1 (embedding_isIntegral M H ψ'.1 ψ'.2) =
        W₀.restrictAlong ψ (embedding_isIntegral M H ψ hψ))
    ⟨ψ, hψ⟩ ⟨ψ, hψ⟩ rfl rfl ?_ True (iff_of_true rfl trivial)]
  · simp
  · rintro ⟨ψ', hψ'⟩ hres
    obtain ⟨σ, hσD, hψ'eq⟩ := (hiff ψ ψ' hψ hψ').1 hres.symm
    left
    apply Subtype.ext
    show ψ' = ψ
    rw [hψ'eq, hfix σ hσD]

end Paper60.Descent

#print axioms Paper60.Descent.finite_fibre_unramified
