import Mathlib
import Definitions.Def_ModularCurve_XH
import Definitions.Def_ModularCurve_JqCoeff
import Definitions.Def_ModularCurve_TateSlots
import Definitions.Def_ModularCurve_XHDiamondModL
import Definitions.Def_WeierstrassCurve_VariableChangePointEquiv
import P2M.Sol.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j

/-!
# The value of the tautological embedding on the Weber generators

Scratch work for the arithmetic descent of Paper 60, §2 (Claude Opus 5.5, 21 December 2026).

`value_main` restates FLT's
`ModularCurve.exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j`
and adds three conclusions that its proof already establishes but that its statement does not
export: every embedding over `j` lies in the geometric Galois orbit of `ψ₀`, and `ψ₀` sends the
normalized Weber function `c₄ (1 + 12 X(ζ ^ t)) / c₆` of the Tate curve to
`c₄ (12 x(t • P₀) + b₂) / c₆` on `E`. The proof is the FLT proof (P2M solution file, lines
533–1037 of FLT `6e837e75`), copied without change up to its last step.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped MatrixGroups ModularForm

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD

universe u v

section Main

attribute [local instance] embAction clsAction

variable (K : Type u) [Field K] [IsAlgClosed K] (M : ℕ) [NeZero M] (hM : (M : K) ≠ 0)

local notation "Fb" => qExpFunctionFieldC K (CohCarrier.GammaH M ⊥)

variable
    (x : qExpFunctionFieldC K (CohCarrier.GammaH M ⊥))
    (hx : (x : LaurentSeries K) = jqModC K)
    (k Ω : Type v) [Field k] [Field Ω] [DecidableEq Ω] [Algebra K k] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower K k Ω] [IsAlgClosure k Ω] (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : Transcendental K E.j) (hgen : IntermediateField.adjoin K ({E.j} : Set k) = ⊤)


attribute [local instance] ptAction

include hM hx hE hgen in
theorem value_main (ζ : K) (hζ : IsPrimitiveRoot ζ M) (hM2' : 2 ≤ M) (v₁ : (ZMod M)ˣ → Fb)
    (hv₁ : ∀ t : (ZMod M)ˣ, (v₁ t : LaurentSeries K) =
      (tateLaurent K).c₄ * (1 + 12 * (toricPoint K 1 (ζ ^ (t : ZMod M).val)).1) /
        (tateLaurent K).c₆) :
    ∃ (P₀ : (E.baseChange Ω).toAffine.Point) (ψ₀ : Fb →ₐ[K] Ω),
      addOrderOf P₀ = M ∧ ψ₀ x = algebraMap k Ω E.j ∧
      (∀ σ : Ω ≃ₐ[k] Ω,
        (WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω) P₀ = P₀ ∨
            WeierstrassCurve.Affine.Point.map (σ : Ω →ₐ[k] Ω) P₀ = -P₀) ↔
          ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀ = ψ₀) ∧
      (∀ φ : Fb →ₐ[K] Ω, φ x = algebraMap k Ω E.j →
        ∃ σ : Ω ≃ₐ[k] Ω, φ = ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀) ∧
      (∀ t : (ZMod M)ˣ, ∃ (x' y' : Ω) (h' : (E.baseChange Ω).toAffine.Nonsingular x' y'),
        (t : ZMod M).val • P₀ = .some x' y' h' ∧
        (E.baseChange Ω).c₄ * (12 * x' + (E.baseChange Ω).b₂) =
          (E.baseChange Ω).c₆ * ψ₀ (v₁ t)) := by
  classical

  let F : Type u := LaurentSeries K
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  haveI : Algebra.IsAlgebraic k Ω := IsAlgClosure.isAlgebraic
  have hMΩ : (M : Ω) ≠ 0 := fun h =>
    hM ((algebraMap K Ω).injective (by rw [map_natCast, map_zero]; exact h))
  have hyt : Transcendental K (jqModC K) := transcendental_jqModC K
  obtain ⟨ι, hιj⟩ := exists_algHom_apply_eq E.j hE hgen (jqModC K : F) hyt
  let L := AlgebraicClosure F
  let ιL : k →+* L := (algebraMap F L).comp (ι : k →+* F)
  letI : Algebra k L := ιL.toAlgebra
  have hιL : ∀ z : k, algebraMap k L z = algebraMap F L (ι z) := fun z => rfl
  haveI : IsScalarTower K k L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hιL, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hML : (M : L) ≠ 0 := fun h =>
    hM ((algebraMap K L).injective (by rw [map_natCast, map_zero]; exact h))
  let ιΩ : Ω →ₐ[k] L := IsAlgClosed.lift
  let ιΩK : Ω →ₐ[K] L := ιΩ.restrictScalars K
  have hιΩK : ∀ z, ιΩK z = ιΩ z := fun z => rfl
  have hιΩKinj : Function.Injective ιΩK := ιΩ.toRingHom.injective

  let θ : Fb →ₐ[K] L := (IsScalarTower.toAlgHom K F L).comp (IntermediateField.val Fb)
  have hθ : ∀ g : Fb, θ g = algebraMap F L (g : F) := fun g => rfl
  have hθx : θ x = ιΩK (algebraMap k Ω E.j) := by
    rw [hθ, hx, hιΩK, AlgHom.commutes, hιL, hιj]

  set Kx := IntermediateField.adjoin K ({x} : Set Fb) with hKx
  haveI : (CohCarrier.GammaH M ⊥).FiniteIndex := by
    rw [ModularCurve.GammaH_bot]; infer_instance
  obtain ⟨hfinU, hdegU⟩ :=
    ModularCurve.finiteDimensional_and_finrank_adjoin_jqModC_qExpFunctionFieldC_le_index K
      (CohCarrier.GammaH M ⊥) (ModularCurve.translation_mem_GammaH M ⊥)
      (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)) le_sup_left
      (fun γ hγ => mem_or_neg_mem_of_mem_sup (CohCarrier.GammaH M ⊥) γ hγ) x hx
  haveI := hfinU
  have hrangeθ : ∀ f : Fb, θ f ∈ ιΩK.range := by
    intro f
    have hint : IsIntegral Kx f := Algebra.IsIntegral.isIntegral f
    let φ : Kx →+* L := θ.toRingHom.comp (algebraMap Kx Fb)
    have hφroot : ((minpoly Kx f).map φ).eval (θ f) = 0 := by
      rw [Polynomial.eval_map]
      change Polynomial.eval₂ (θ.toRingHom.comp (algebraMap Kx Fb)) (θ.toRingHom f) (minpoly Kx f) = 0
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    have hφΩ : ∀ z : Kx, φ z ∈ Set.range ιΩK := by
      let T : IntermediateField K Fb := IntermediateField.comap θ ιΩK.fieldRange
      have hle : Kx ≤ T := by
        rw [hKx, IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        change θ x ∈ ιΩK.fieldRange
        rw [hθx]
        exact ⟨_, rfl⟩
      intro z
      have hz : (z : Fb) ∈ T := hle z.2
      change θ z ∈ ιΩK.fieldRange at hz
      obtain ⟨w, hw⟩ := AlgHom.mem_fieldRange.1 hz
      exact ⟨w, hw⟩
    have hlift : (minpoly Kx f).map φ ∈ Polynomial.lifts (ιΩK : Ω →+* L) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact hφΩ _
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hlift
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hq
      exact (Polynomial.map_ne_zero (minpoly.ne_zero hint)) hq.symm
    have hqroot : q.eval₂ (ιΩK : Ω →+* L) (θ f) = 0 := by
      rw [← Polynomial.eval_map, hq]; exact hφroot
    obtain ⟨z, hz⟩ := mem_range_of_eval₂_eq_zero (ιΩK : Ω →+* L) q hq0 (θ f) hqroot
    exact ⟨z, hz⟩

  let eΩ : Ω ≃ₐ[K] ιΩK.range := AlgEquiv.ofInjective ιΩK hιΩKinj
  have heΩ : ∀ z : ιΩK.range, ιΩK (eΩ.symm z) = (z : L) := fun z => by
    rw [← AlgEquiv.ofInjective_apply ιΩK hιΩKinj]; simp [eΩ]
  let ψ₀ : Fb →ₐ[K] Ω := (eΩ.symm : ιΩK.range →ₐ[K] Ω).comp (θ.codRestrict ιΩK.range hrangeθ)
  have hψ₀ : ∀ f : Fb, ιΩK (ψ₀ f) = θ f := by
    intro f
    change ιΩK (eΩ.symm _) = _
    rw [heΩ]
    rfl
  have hψ₀x : ψ₀ x = algebraMap k Ω E.j := by
    apply hιΩKinj
    rw [hψ₀, hθx]

  have hstabψ : ∀ σ : Ω ≃ₐ[k] Ω,
      σ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀ ↔ ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀ = ψ₀ :=
    fun σ => Iff.rfl
  set NEset : Set (Fb →ₐ[K] Ω) := {ψ : Fb →ₐ[K] Ω | ψ x = algebraMap k Ω E.j} with hNEset
  have horb_sub : MulAction.orbit (Ω ≃ₐ[k] Ω) ψ₀ ⊆ NEset := by
    rintro ψ ⟨σ, rfl⟩
    show (σ • ψ₀) x = algebraMap k Ω E.j
    rw [emb_smul_apply, hψ₀x, AlgEquiv.commutes]
  obtain ⟨hfinNE, hcardNE⟩ := finite_and_natCard_normalised_le (K := K) (Ω := Ω) x (algebraMap k Ω E.j)
  have hNEfin : NEset.Finite := Set.finite_coe_iff.1 hfinNE
  have horbfin : (MulAction.orbit (Ω ≃ₐ[k] Ω) ψ₀).Finite := hNEfin.subset horb_sub
  have hNEcard_le : NEset.ncard ≤ (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)).index := by
    calc NEset.ncard = Nat.card {ψ : Fb →ₐ[K] Ω // ψ x = algebraMap k Ω E.j} := by
          rw [← Nat.card_coe_set_eq]; rfl
      _ ≤ _ := hcardNE.trans hdegU
  have hidxψ_le : (MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀).index ≤
      (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)).index := by
    rw [MulAction.index_stabilizer]
    exact (Set.ncard_le_ncard horb_sub hNEfin).trans hNEcard_le
  have horb_pos : 0 < (MulAction.orbit (Ω ≃ₐ[k] Ω) ψ₀).ncard :=
    (Set.ncard_pos horbfin).2 ⟨ψ₀, MulAction.mem_orbit_self ψ₀⟩
  have hidxψ_ne : (MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀).index ≠ 0 := by
    rw [MulAction.index_stabilizer]
    exact horb_pos.ne'

  have hnorm : ∀ (ρ : CongruenceSubgroup.Gamma0 M →* (Fb ≃ₐ[K] Fb)),
      IsDiamondPullbackModL K M ⊥ ρ → ∀ γ : CongruenceSubgroup.Gamma0 M,
        ψ₀.comp (ρ γ : Fb →ₐ[K] Fb) ∈ NEset := by
    intro ρ hρ γ
    show ψ₀ (ρ γ x) = algebraMap k Ω E.j
    rw [rho_apply_eq_of_coe_eq_jqModC hρ x hx γ, hψ₀x]

  have horbit_of_le : (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)).index ≤
      (MulAction.orbit (Ω ≃ₐ[k] Ω) ψ₀).ncard →
      ∀ φ : Fb →ₐ[K] Ω, φ ∈ NEset → ∃ σ : Ω ≃ₐ[k] Ω, φ = σ • ψ₀ := by
    intro hle φ hφ
    have heq : MulAction.orbit (Ω ≃ₐ[k] Ω) ψ₀ = NEset :=
      Set.eq_of_subset_of_ncard_le horb_sub (hNEcard_le.trans hle) hNEfin
    have hmem : φ ∈ MulAction.orbit (Ω ≃ₐ[k] Ω) ψ₀ := by rw [heq]; exact hφ
    obtain ⟨σ, hσ⟩ := hmem
    exact ⟨σ, hσ.symm⟩

  have hM1 : ¬ M = 1 := by omega
  have hM2 : 2 ≤ M := by
    have := NeZero.ne M
    omega
  haveI : NeZero (M : K) := ⟨hM⟩
  let T : WeierstrassCurve F := tateLaurent K
  let TL : WeierstrassCurve L := T.baseChange L
  let EL : WeierstrassCurve L := E.baseChange L
  haveI : TL.IsElliptic := show (T.map _).IsElliptic from inferInstance
  haveI : EL.IsElliptic := show (E.map _).IsElliptic from inferInstance
  have hTLj : TL.j = algebraMap F L (jqModC K) := by
    change (T.map (algebraMap F L)).j = _
    rw [WeierstrassCurve.map_j, ModularCurve.j_tateLaurent]
  have hELj : EL.j = algebraMap F L (jqModC K) := by
    change (E.map (algebraMap k L)).j = _
    rw [WeierstrassCurve.map_j, hιL, hιj]
  have hTLtr : Transcendental K TL.j := by
    rw [hTLj]
    exact (transcendental_algebraMap_iff (algebraMap F L).injective).2 hyt
  have hELtr : Transcendental K EL.j := by
    rw [hELj]
    exact (transcendental_algebraMap_iff (algebraMap F L).injective).2 hyt
  have hTc₄ : TL.c₄ ≠ 0 := c₄_ne_zero_of_transcendental_j TL hTLtr
  have hTc₆ : TL.c₆ ≠ 0 := c₆_ne_zero_of_transcendental_j TL hTLtr
  have hEc₄ : EL.c₄ ≠ 0 := c₄_ne_zero_of_transcendental_j EL hELtr
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (E := TL) (E' := EL)
    (hTLj.trans hELj.symm)
  obtain ⟨e, he⟩ := exists_pointEquiv_of_smul_eq C TL EL hC

  obtain ⟨PT, hPTord, hPTlaw⟩ :=
    ModularCurve.exists_point_tateLaurent_nsmul_eq_toricPoint_of_isPrimitiveRoot K M hM2 ζ hζ L
  have hPT0 : M • PT = 0 := (hPTord M).2 (dvd_refl M)
  have hPTM : addOrderOf PT = M := by
    refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.2 hPT0) ?_
    exact (hPTord _).1 (addOrderOf_nsmul_eq_zero PT)

  set PE : EL.toAffine.Point := e.symm PT with hPE
  have hPEM : addOrderOf PE = M := by rw [hPE, AddEquiv.addOrderOf_eq, hPTM]
  have hePE : e PE = PT := by rw [hPE, AddEquiv.apply_symm_apply]
  have hPE0 : M • PE = 0 := nsmul_of_addOrderOf_eq M hPEM

  have hcoord : ∀ t : (ZMod M)ˣ, ∃ (xt yt : L) (hxy : EL.toAffine.Nonsingular xt yt),
      (t : ZMod M).val • PE = .some xt yt hxy ∧
      (C.u : L) ^ 2 * xt + C.r = algebraMap F L (toricPoint K 1 (ζ ^ (t : ZMod M).val)).1 := by
    intro t
    obtain ⟨hns, hPTt⟩ := hPTlaw _ (not_dvd_val_of_unit hM2 t)
    have hne : (t : ZMod M).val • PE ≠ 0 := by
      intro h0
      have : (t : ZMod M).val • PT = 0 := by rw [← hePE, ← map_nsmul, h0, map_zero]
      rw [hPTt] at this
      exact Point.some_ne_zero _ this
    obtain ⟨xt, yt, hxy, hPt⟩ := exists_eq_some_of_ne_zero _ hne
    refine ⟨xt, yt, hxy, hPt, ?_⟩
    obtain ⟨h', he'⟩ := he xt yt hxy
    have h1 : e ((t : ZMod M).val • PE) = .some _ _ hns := by rw [map_nsmul, hePE, hPTt]
    rw [hPt, he'] at h1
    exact (Point.some.inj h1).1

  have hTa₁ : TL.a₁ = 1 := by
    change (T.map (algebraMap F L)).a₁ = 1
    rw [WeierstrassCurve.map_a₁]; change algebraMap F L (tateLaurent K).a₁ = 1
    rw [tateLaurent_a₁, map_one]
  have hTa₂ : TL.a₂ = 0 := by
    change (T.map (algebraMap F L)).a₂ = 0
    rw [WeierstrassCurve.map_a₂]; change algebraMap F L (tateLaurent K).a₂ = 0
    rw [tateLaurent_a₂, map_zero]
  have hTa₃ : TL.a₃ = 0 := by
    change (T.map (algebraMap F L)).a₃ = 0
    rw [WeierstrassCurve.map_a₃]; change algebraMap F L (tateLaurent K).a₃ = 0
    rw [tateLaurent_a₃, map_zero]
  have hTb₂ : TL.b₂ = 1 := by
    simp only [WeierstrassCurve.b₂, hTa₁, hTa₂]; ring
  have hTb₄ : TL.b₄ = 2 * TL.a₄ := by
    simp only [WeierstrassCurve.b₄, hTa₁, hTa₃]; ring
  have hTa₄ : TL.a₄ = algebraMap F L T.a₄ := by
    change (T.map (algebraMap F L)).a₄ = _
    rw [WeierstrassCurve.map_a₄]
  have hTc₄' : TL.c₄ = algebraMap F L T.c₄ := by
    change (T.map (algebraMap F L)).c₄ = _
    rw [WeierstrassCurve.map_c₄]
  have hTc₆' : TL.c₆ = algebraMap F L T.c₆ := by
    change (T.map (algebraMap F L)).c₆ = _
    rw [WeierstrassCurve.map_c₆]

  set uu : L := (C.u : L) with huu
  set vv : L := ((C.u⁻¹ : Lˣ) : L) with hvv
  have hvu : vv * uu = 1 := by
    rw [hvv, huu, Units.val_inv_eq_inv_val]; exact inv_mul_cancel₀ C.u.ne_zero
  have hEb₂ : EL.b₂ = vv ^ 2 * (1 + 12 * C.r) := by
    rw [← hC, variableChange_b₂, hTb₂]
  have hEb₄ : EL.b₄ = vv ^ 4 * (2 * TL.a₄ + C.r + 6 * C.r ^ 2) := by
    rw [← hC, variableChange_b₄, hTb₂, hTb₄]; ring
  have hEc₄' : EL.c₄ = vv ^ 4 * TL.c₄ := by rw [← hC, variableChange_c₄]
  have hEc₆' : EL.c₆ = vv ^ 6 * TL.c₆ := by rw [← hC, variableChange_c₆]
  have hvv0 : vv ≠ 0 := by rw [hvv]; exact (C.u⁻¹).ne_zero
  have hv2 : vv ^ 2 = EL.c₆ * TL.c₄ / (EL.c₄ * TL.c₆) := by
    rw [hEc₄', hEc₆', eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hvv0) hTc₄) hTc₆)]
    ring

  obtain ⟨w₁, w₂, hw₁, hw₂, hwρ⟩ :=
    ModularCurve.exists_qExpFunctionFieldC_gammaH_bot_coe_eq_toricPoint_pow_and_diamondPullbackModL_apply_eq
      K M hM2 ζ hζ
  have hweber : ∀ t : (ZMod M)ˣ, ∃ (xt yt : L) (hxy : EL.toAffine.Nonsingular xt yt),
      (t : ZMod M).val • PE = .some xt yt hxy ∧
      12 * xt + EL.b₂ = EL.c₆ / EL.c₄ * θ (w₁ t) ∧
      6 * xt ^ 2 + EL.b₂ * xt + EL.b₄ = EL.c₄ * θ (w₂ t) := by
    intro t
    obtain ⟨xt, yt, hxy, hPt, hXrel⟩ := hcoord t
    obtain ⟨XL, hXL⟩ : ∃ XL : L, XL = algebraMap F L (toricPoint K 1 (ζ ^ (t : ZMod M).val)).1 :=
      ⟨_, rfl⟩
    rw [← hXL] at hXrel
    refine ⟨xt, yt, hxy, hPt, ?_, ?_⟩
    ·
      have hI1 : 12 * xt + EL.b₂ = vv ^ 2 * (1 + 12 * XL) := by
        rw [hEb₂, ← hXrel]
        linear_combination (-(12 * xt * (vv * uu + 1))) * hvu
      have hθg₁ : θ (w₁ t) = TL.c₄ * (1 + 12 * XL) / TL.c₆ := by
        rw [hθ, hw₁ t, hTc₄', hTc₆', hXL]
        simp only [map_div₀, map_mul, map_add, map_one, map_ofNat]
        rfl
      rw [hI1, hv2, hθg₁, div_mul_eq_mul_div, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hEc₄ hTc₆) (mul_ne_zero hEc₄ hTc₆)]
      ring
    ·
      have hI2 : 6 * xt ^ 2 + EL.b₂ * xt + EL.b₄ = vv ^ 4 * (XL + 6 * XL ^ 2 + 2 * TL.a₄) := by
        rw [hEb₂, hEb₄, ← hXrel]
        have hvu2 : vv ^ 2 * uu ^ 2 = 1 := by
          calc vv ^ 2 * uu ^ 2 = (vv * uu) ^ 2 := by ring
            _ = 1 := by rw [hvu, one_pow]
        have hvu4 : vv ^ 4 * uu ^ 4 = 1 := by
          calc vv ^ 4 * uu ^ 4 = (vv * uu) ^ 4 := by ring
            _ = 1 := by rw [hvu, one_pow]
        linear_combination (-(6 * xt ^ 2)) * hvu4 + (-(vv ^ 2 * xt) - 12 * vv ^ 2 * C.r * xt) * hvu2
      have hθg₂ : θ (w₂ t) = (XL + 6 * XL ^ 2 + 2 * TL.a₄) / TL.c₄ := by
        rw [hθ, hw₂ t, hTc₄', hTa₄, hXL]
        simp only [map_div₀, map_mul, map_add, map_pow, map_ofNat]
        rfl
      rw [hI2, hθg₂, hEc₄', ← mul_div_assoc, eq_div_iff hTc₄]
      ring

  have hKxθ : ∀ z : k, ∃ c : Fb, c ∈ Kx ∧ θ c = algebraMap k L z := by
    intro z
    let ιKL : k →ₐ[K] L := (IsScalarTower.toAlgHom K F L).comp ι
    have hιKL : ∀ z, ιKL z = algebraMap k L z := fun z => rfl
    have hz : z ∈ (⊤ : IntermediateField K k) := IntermediateField.mem_top
    rw [← hgen] at hz
    have hmap : (IntermediateField.adjoin K ({E.j} : Set k)).map ιKL ≤ Kx.map θ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy, hιKL, hιL, hιj]
      have : θ x = algebraMap F L (jqModC K) := by rw [hθ, hx]
      rw [← this]
      exact ⟨x, IntermediateField.mem_adjoin_simple_self K x, rfl⟩
    have hmem : ιKL z ∈ Kx.map θ := hmap ⟨z, hz, rfl⟩
    rw [IntermediateField.mem_map] at hmem
    obtain ⟨c, hc, hcz⟩ := hmem
    exact ⟨c, hc, hcz⟩
  obtain ⟨cb2, hcb2, hθb2⟩ := hKxθ E.b₂
  obtain ⟨cb4, hcb4, hθb4⟩ := hKxθ E.b₄
  obtain ⟨cc4, hcc4, hθc4⟩ := hKxθ E.c₄
  obtain ⟨cc6, hcc6, hθc6⟩ := hKxθ E.c₆
  have hELb₂ : EL.b₂ = θ cb2 := by
    rw [hθb2]; change (E.map (algebraMap k L)).b₂ = _; rw [WeierstrassCurve.map_b₂]
  have hELb₄ : EL.b₄ = θ cb4 := by
    rw [hθb4]; change (E.map (algebraMap k L)).b₄ = _; rw [WeierstrassCurve.map_b₄]
  have hELc₄ : EL.c₄ = θ cc4 := by
    rw [hθc4]; change (E.map (algebraMap k L)).c₄ = _; rw [WeierstrassCurve.map_c₄]
  have hELc₆ : EL.c₆ = θ cc6 := by
    rw [hθc6]; change (E.map (algebraMap k L)).c₆ = _; rw [WeierstrassCurve.map_c₆]

  let Wf : (ZMod M)ˣ → Fb := fun t =>
    if (6 : K) = 0 then (cc4 * w₂ t - cb4) * cb2⁻¹ else (cc6 / cc4 * w₁ t - cb2) * (12 : Fb)⁻¹

  have hWx : ∀ t : (ZMod M)ˣ, ∃ (xt yt : L) (hxy : EL.toAffine.Nonsingular xt yt),
      (t : ZMod M).val • PE = .some xt yt hxy ∧ θ (Wf t) = xt := by
    intro t
    obtain ⟨xt, yt, hxy, hPt, hJ1, hJ2⟩ := hweber t
    refine ⟨xt, yt, hxy, hPt, ?_⟩
    by_cases h6 : (6 : K) = 0
    ·
      have h6L : (6 : L) = 0 := by
        have := congrArg (algebraMap K L) h6
        rwa [map_ofNat, map_zero] at this
      have h24L : (24 : L) = 0 := by
        have : (24 : L) = 4 * 6 := by norm_num
        rw [this, h6L, mul_zero]
      have hc₄b : EL.c₄ = EL.b₂ ^ 2 := by
        have : EL.c₄ = EL.b₂ ^ 2 - 24 * EL.b₄ := rfl
        rw [this, h24L, zero_mul, sub_zero]
      have hb₂0 : EL.b₂ ≠ 0 := by
        intro h0
        apply hEc₄
        rw [hc₄b, h0, zero_pow two_ne_zero]
      have hlin : EL.b₂ * xt = EL.c₄ * θ (w₂ t) - EL.b₄ := by
        have := hJ2
        rw [show (6 : L) * xt ^ 2 = 0 by rw [h6L, zero_mul], zero_add] at this
        linear_combination this
      have hxeq : xt = (EL.c₄ * θ (w₂ t) - EL.b₄) * EL.b₂⁻¹ := by
        rw [← hlin, mul_comm EL.b₂ xt, mul_assoc, mul_inv_cancel₀ hb₂0, mul_one]
      rw [hxeq, hELc₄, hELb₄, hELb₂]
      simp only [Wf, if_pos h6, map_mul, map_sub, map_inv₀]
    ·
      have h2 : (2 : K) ≠ 0 := by
        intro h2
        apply h6
        rw [show (6 : K) = 2 * 3 by norm_num, h2, zero_mul]
      have h12 : (12 : K) ≠ 0 := by
        rw [show (12 : K) = 2 * 6 by norm_num]
        exact mul_ne_zero h2 h6
      have h12L : (12 : L) ≠ 0 := by
        intro h0
        apply h12
        apply (algebraMap K L).injective
        rw [map_ofNat, map_zero, h0]
      have hxeq : xt = (EL.c₆ / EL.c₄ * θ (w₁ t) - EL.b₂) * (12 : L)⁻¹ := by
        rw [← hJ1, add_sub_cancel_right, mul_comm (12 : L) xt, mul_assoc, mul_inv_cancel₀ h12L,
          mul_one]
      rw [hxeq, hELc₄, hELc₆, hELb₂]
      simp only [Wf, if_neg h6, map_mul, map_sub, map_div₀, map_inv₀, map_ofNat]

  have hρW : ∀ (ρ : CongruenceSubgroup.Gamma0 M →* (Fb ≃ₐ[K] Fb)), IsDiamondPullbackModL K M ⊥ ρ →
      ∀ (γ : CongruenceSubgroup.Gamma0 M) (t : (ZMod M)ˣ),
        ρ γ (Wf t) = Wf (t * (CohCarrier.gamma0Units M γ)⁻¹) := by
    intro ρ hρ γ t
    have hfix : ∀ c : Fb, c ∈ Kx → ρ γ c = c := by
      intro c hc
      have hxx : (ρ γ : Fb →ₐ[K] Fb) x = (AlgHom.id K Fb) x := by
        change ρ γ x = x
        exact rho_apply_eq_of_coe_eq_jqModC hρ x hx γ
      exact apply_eq_of_mem_adjoin (ψ := (ρ γ : Fb →ₐ[K] Fb)) (ψ₀ := AlgHom.id K Fb) hxx hc
    obtain ⟨h1, h2⟩ := hwρ ρ hρ γ t
    by_cases h6 : (6 : K) = 0
    · simp only [Wf, if_pos h6, map_mul, map_sub, map_inv₀, h2, hfix cc4 hcc4, hfix cb4 hcb4,
        hfix cb2 hcb2]
    · simp only [Wf, if_neg h6, map_mul, map_sub, map_div₀, map_inv₀, h1, hfix cc4 hcc4,
        hfix cc6 hcc6, hfix cb2 hcb2, map_ofNat]

  let ιp : (E.baseChange Ω).toAffine.Point →+ EL.toAffine.Point := Point.map ιΩ
  have hιp : Function.Injective ιp := Point.map_injective ιΩ
  have htorΩ : Nat.card {Q : (E.baseChange Ω).toAffine.Point // M • Q = 0} = M ^ 2 :=
    natCard_torsion_of_isAlgClosed (Ω := Ω) E M hMΩ
  have htorL : Nat.card {Q : EL.toAffine.Point // M • Q = 0} = M ^ 2 :=
    natCard_torsion_of_isAlgClosed (Ω := L) E M hML
  obtain ⟨P₀, -, hP₀⟩ := exists_eq_of_nsmul_eq_zero ιp hιp M htorΩ htorL PE hPE0
  have hP₀M : addOrderOf P₀ = M := by
    have := addOrderOf_injective ιp hιp P₀
    rw [hP₀, hPEM] at this
    exact this.symm
  have hP₀0 : M • P₀ = 0 := nsmul_of_addOrderOf_eq M hP₀M
  have hψW : ∀ t : (ZMod M)ˣ, ∃ (x' y' : Ω) (h' : (E.baseChange Ω).toAffine.Nonsingular x' y'),
      (t : ZMod M).val • P₀ = .some x' y' h' ∧ ψ₀ (Wf t) = x' := by
    intro t
    obtain ⟨xt, yt, hxy, hPt, hθt⟩ := hWx t
    have hne : (t : ZMod M).val • P₀ ≠ 0 := by
      intro h0
      have : (t : ZMod M).val • PE = 0 := by rw [← hP₀, ← map_nsmul, h0, map_zero]
      rw [hPt] at this
      exact Point.some_ne_zero _ this
    obtain ⟨x', y', h', hP'⟩ := exists_eq_some_of_ne_zero _ hne
    refine ⟨x', y', h', hP', ?_⟩
    have hx' : ιΩ x' = xt := by
      have h1 : ιp ((t : ZMod M).val • P₀) = .some xt yt hxy := by rw [map_nsmul, hP₀, hPt]
      rw [hP'] at h1
      change Point.map ιΩ (.some x' y' h') = _ at h1
      rw [Point.map_some] at h1
      exact (Point.some.inj h1).1
    apply hιΩKinj
    rw [hψ₀, hθt, hιΩK, hx']

  let s₀ : Cls (E.baseChange Ω).toAffine.Point M := ⟨orbb M P₀, P₀, hP₀M, rfl⟩
  have hstab_s₀ : ∀ σ : Ω ≃ₐ[k] Ω, σ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) s₀ ↔
      Point.map (σ : Ω →ₐ[k] Ω) P₀ = P₀ ∨ Point.map (σ : Ω →ₐ[k] Ω) P₀ = -P₀ := by
    intro σ
    rw [MulAction.mem_stabilizer_iff]
    exact smul_cls_eq_iff M σ s₀ hP₀M rfl
  have htrans : ∀ P P' : (E.baseChange Ω).toAffine.Point, addOrderOf P = M → addOrderOf P' = M →
      ∃ σ : Ω ≃ₐ[k] Ω, P' = σ • P := fun P P' hP hP' =>
    WeierstrassCurve.exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j K M hM k Ω E hE hgen
      P P' hP hP'
  obtain ⟨eM⟩ := E.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed (K := Ω) hMΩ
  have hcls : Nat.card (Cls (E.baseChange Ω).toAffine.Point M) =
      (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)).index :=
    AddCommGroup.natCard_torsionOrbit_gammaH_eq_index M ⊥ eM
  have hidxH : (MulAction.stabilizer (Ω ≃ₐ[k] Ω) s₀).index =
      (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)).index := by
    rw [index_stabilizer_cls M htrans s₀, hcls]

  obtain ⟨x₁, y₁, hxy₁, hP₁, hψ₁⟩ := hψW 1
  have hP₀xy : P₀ = .some x₁ y₁ hxy₁ := by
    rw [← hP₁, Units.val_one, val_one_nsmul M hP₀0]

  have hle : MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀ ≤ MulAction.stabilizer (Ω ≃ₐ[k] Ω) s₀ := by
    intro σ hσ
    rw [hstab_s₀]
    have hσψ : ((σ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀ = ψ₀ := (hstabψ σ).1 hσ
    have hσx₁ : σ x₁ = x₁ := by
      have := congrArg (fun φ : Fb →ₐ[K] Ω => φ (Wf 1)) hσψ
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
      rw [hψ₁] at this
      exact this
    rw [hP₀xy, Point.map_some]
    exact (Point.X_eq_iff (h₁ := _) (h₂ := hxy₁)).1 hσx₁

  have hge : MulAction.stabilizer (Ω ≃ₐ[k] Ω) s₀ ≤ MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀ :=
    le_of_index_le hle (by rw [hidxH]; exact hidxψ_le) hidxψ_ne
  have hstab_eq : MulAction.stabilizer (Ω ≃ₐ[k] Ω) ψ₀ = MulAction.stabilizer (Ω ≃ₐ[k] Ω) s₀ :=
    le_antisymm hle hge
  have horb_card : (MulAction.orbit (Ω ≃ₐ[k] Ω) ψ₀).ncard =
      (CohCarrier.GammaH M ⊥ ⊔ Subgroup.zpowers (-1)).index := by
    rw [← MulAction.index_stabilizer, hstab_eq, hidxH]

  have hψV : ∀ t : (ZMod M)ˣ, ∃ (x' y' : Ω) (h' : (E.baseChange Ω).toAffine.Nonsingular x' y'),
      (t : ZMod M).val • P₀ = .some x' y' h' ∧
      (E.baseChange Ω).c₄ * (12 * x' + (E.baseChange Ω).b₂) =
        (E.baseChange Ω).c₆ * ψ₀ (v₁ t) := by
    intro t
    obtain ⟨xt, yt, hxy, hPt, hJ1, -⟩ := hweber t
    have hne : (t : ZMod M).val • P₀ ≠ 0 := by
      intro h0
      have : (t : ZMod M).val • PE = 0 := by rw [← hP₀, ← map_nsmul, h0, map_zero]
      rw [hPt] at this
      exact Point.some_ne_zero _ this
    obtain ⟨x', y', h', hP'⟩ := exists_eq_some_of_ne_zero _ hne
    refine ⟨x', y', h', hP', ?_⟩
    have hx' : ιΩ x' = xt := by
      have h1 : ιp ((t : ZMod M).val • P₀) = .some xt yt hxy := by rw [map_nsmul, hP₀, hPt]
      rw [hP'] at h1
      change Point.map ιΩ (.some x' y' h') = _ at h1
      rw [Point.map_some] at h1
      exact (Point.some.inj h1).1
    have hvw : v₁ t = w₁ t := Subtype.ext ((hv₁ t).trans (hw₁ t).symm)
    have hΩ2 : (E.baseChange Ω).b₂ = algebraMap k Ω E.b₂ := by
      change (E.map (algebraMap k Ω)).b₂ = _; rw [WeierstrassCurve.map_b₂]
    have hΩ4 : (E.baseChange Ω).c₄ = algebraMap k Ω E.c₄ := by
      change (E.map (algebraMap k Ω)).c₄ = _; rw [WeierstrassCurve.map_c₄]
    have hΩ6 : (E.baseChange Ω).c₆ = algebraMap k Ω E.c₆ := by
      change (E.map (algebraMap k Ω)).c₆ = _; rw [WeierstrassCurve.map_c₆]
    have hL2 : EL.b₂ = algebraMap k L E.b₂ := by
      change (E.map (algebraMap k L)).b₂ = _; rw [WeierstrassCurve.map_b₂]
    have hL4 : EL.c₄ = algebraMap k L E.c₄ := by
      change (E.map (algebraMap k L)).c₄ = _; rw [WeierstrassCurve.map_c₄]
    have hL6 : EL.c₆ = algebraMap k L E.c₆ := by
      change (E.map (algebraMap k L)).c₆ = _; rw [WeierstrassCurve.map_c₆]
    apply hιΩKinj
    rw [hvw, hΩ2, hΩ4, hΩ6, map_mul, map_mul, map_add, map_mul, map_ofNat, hψ₀, hιΩK x', hx',
      hιΩK, hιΩK, hιΩK, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, ← hL2, ← hL4, ← hL6,
      hJ1]
    field_simp

  refine ⟨P₀, ψ₀, hP₀M, hψ₀x, fun σ => ⟨fun h => (hstabψ σ).1 (hge ((hstab_s₀ σ).2 h)),
    fun h => (hstab_s₀ σ).1 (hle ((hstabψ σ).2 h))⟩, fun φ hφ => ?_, hψV⟩
  obtain ⟨σ, hσ⟩ := horbit_of_le horb_card.ge φ hφ
  exact ⟨σ, hσ⟩

end Main

end Paper60.Descent

#print axioms Paper60.Descent.value_main
