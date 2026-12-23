import WeberPrimitive

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weber

open Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic
open NeronModelInfra Paper60.Descent Paper60.Weighted
open OnePoint
open scoped Real OnePoint

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "X" => Analytic.Curve ΓΔ

set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open P2MW.S_ModularCurve_exists_gamma1_isIntegralQExp_fourier_and_toricPoint_eq_sum.ToricFourier

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

attribute [local instance] curve_elliptic

open WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (XH orb image_orb orb_eq_of_mem nsmul_of_addOrderOf_eq)

open ModularForm (E₄ E₆)

variable {z : ℍ}
open P2MW.S_PeriodPair_weierstrassP_torsion_modularForm_slash_tendsto_atImInfty.EIS2K1
  (W_smul)
open scoped ModularForm

variable (γ : SL(2, ℤ)) (τ : ℍ)

def factor : ℂ := (γ 1 0 : ℂ) * τ + γ 1 1

theorem factor_ne : factor γ τ ≠ 0 := by
  have hn := UpperHalfPlane.denom_ne_zero γ τ
  simpa [UpperHalfPlane.denom, factor] using hn

theorem sl_form {n : ℕ} (f : ModularForm 𝒮ℒ (n : ℤ)) :
    f (γ • τ) = factor γ τ ^ n * f τ := by
  have hs : (⇑f : ℍ → ℂ) ∣[(n : ℤ)] γ = f := by
    rw [ModularForm.SL_slash]
    exact SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩
  have he := congrFun hs τ
  have hd : UpperHalfPlane.denom γ τ = factor γ τ := by simp [UpperHalfPlane.denom, factor]
  rw [ModularForm.SL_slash_apply, hd, _root_.zpow_neg, _root_.zpow_natCast, ← div_eq_mul_inv] at he
  exact ((div_eq_iff (pow_ne_zero _ (factor_ne γ τ))).mp he).trans (mul_comm _ _)

theorem den_sl (d : ℕ) (hd : d = 2 ∨ d = 3) :
    den d (curve (γ • τ)) = factor γ τ ^ (2*d) * den d (curve τ) := by
  rcases hd with rfl | rfl
  · change (curve (γ • τ)).c₄ = factor γ τ ^ 4 * (curve τ).c₄
    rw [c4, c4, sl_form γ τ (n := 4) E₄]
    ring
  · change (curve (γ • τ)).c₆ = factor γ τ ^ 6 * (curve τ).c₆
    rw [c6, c6, sl_form γ τ (n := 6) E₆]
    ring

theorem x_point (z : ℍ) (x : ℂ) (hx : point z x ≠ 0) :
    xOf (point z x) = (pair z).weierstrassP x := by
  rw [ne_eq, point_zero] at hx
  rw [point, PeriodPair.toPoint_of_notMem _ _ hx, xOf]

theorem x_sl (hN : 2 ≤ N) (hn : point τ (factor γ τ / N) ≠ 0) :
    xOf (point (γ • τ) (1 / (N : ℂ))) =
      factor γ τ ^ 2 * xOf (point τ (factor γ τ / N)) := by
  have hp : point (γ • τ) (1 / (N : ℂ)) ≠ 0 := by
    intro he
    have := point_order (γ • τ) N
    rw [he, addOrderOf_zero] at this
    omega
  rw [x_point _ _ hp, x_point _ _ hn]
  have h := W_smul (L := PeriodPair.ofTau) (fun _ => ⟨rfl,rfl⟩)
    (![0,1] : Fin 2 → ZMod N) γ τ
  simpa [P2MW.S_PeriodPair_weierstrassP_torsion_modularForm_slash_tendsto_atImInfty.EIS2K1.W,
    ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN, factor, pair] using h

theorem power_sl (hN : 2 ≤ N) (hn : point τ (factor γ τ / N) ≠ 0)
    (d : ℕ) (hd : d = 2 ∨ d = 3) :
    powerVal d (curve (γ • τ)) (point (γ • τ) (1 / (N : ℂ))) =
    powerVal d (curve τ) (point τ (factor γ τ / N)) := by
  rw [short_power _ d hd, short_power _ d hd, x_sl γ τ hN hn, den_sl γ τ d hd,
    mul_left_comm (12 : ℂ), mul_pow, pow_mul,
    mul_div_mul_left _ _ (pow_ne_zero d (pow_ne_zero 2 (factor_ne γ τ)))]

variable {V : WeierstrassCurve Qbar} [V.IsElliptic] (s : XH V.toAffine.Point N Δ)

/-- Every arithmetic marking has a period presentation, including those
above j = 0 and 1728. -/
theorem uniformizes (ι : Qbar →ₐ[ℚ] ℂ) :
    ∃ z : ℍ, Nonempty (Presentation ι V s z) := by
  obtain ⟨u,hu⟩ := TauCeti.ModularForm.j_surjective (ι V.j)
  have hj : (curve u).j = ι V.j := (curve_j u).trans hu
  by_cases hN : 2 ≤ N
  · obtain ⟨e⟩ := Change.exists_of_j (U := V.map ι.toRingHom) (V := curve u)
      (by rw [map_j,hj]; rfl)
    obtain ⟨P,hP,hS⟩ := s.property
    let Q := e.e (scalar ι V P)
    have hQ : addOrderOf Q = N := (e.e.addOrderOf_eq _).trans
      ((addOrderOf_injective _ (ringPointMap_injective _ _) P).trans hP)
    obtain ⟨g,hg⟩ := primitive_row N Q hQ
    change Q = point u (factor g u / N) at hg
    have hj' : (curve (g • u)).j = ι V.j :=
      (curve_j _).trans ((TauCeti.ModularForm.j_smul g u).trans hu)
    refine ⟨g • u, presentation_of_powers hN Δ hj' P hP hS ?_⟩
    intro d hd _
    have hn : point u (factor g u / N) ≠ 0 := by
      intro h₀
      rw [hg, h₀, addOrderOf_zero] at hQ
      omega
    rw [power_sl g u hN hn d hd, ← hg]
    unfold Q
    rw [e.formula, power_change d hd, scalar, power_map]
    rfl
  · exact ⟨u, level_one (by have := NeZero.pos N; omega) hj⟩

theorem represents_surjective (R : RationalCurve N Δ κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∃ x : SchemeHomOver base R.model.toBase, Represents R ι x s := by
  obtain ⟨u,⟨p⟩⟩ := uniformizes s ι
  obtain ⟨P,hP⟩ := point_exists (N := N) (Δ := Δ) (change_j p.iso)
  exact ⟨R.points P,u,by rw [Weighted.realize, Function.comp_apply,
    R.points.symm_apply_apply, hP],⟨p⟩⟩

end Paper60.Weber
