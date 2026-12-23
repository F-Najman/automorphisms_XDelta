import FibreLevelOne
import FibreActions

/-!
# The Galois action at level one

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026); the action part of queue item
R1.

* `jBar_mem_twistedInvariants` (any `M`, no `M ≥ 2`): `j` is fixed by every
  `cyclotomicDiamondGalois M H κ r`. The proof is the `j`-part of `exists_twisted_orbit_coeff`.
* `isOver_galois`: `g_r` carries places over `a` to places over `r a`, for every `M`.
* `levelOne_galois`: at level one, `g_r` carries the unique place over `a` to the unique place
  over `r a`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine Paper60.OggPort
  SemilinearAut
open scoped MatrixGroups

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (exists_gamma0_diag gamma0Units_eq_of_entry mem_GammaH_of_gamma0Units_mem)

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

/-- `j` is a twisted invariant, at every level. -/
theorem jBar_mem_twistedInvariants : jBar M H ∈ twistedInvariants M H κ := by
  have hM : (M : ℚbar) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  obtain ⟨ρ, hρ, hfixH⟩ :=
    ModularCurve.exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff ℚbar M hM
  intro r
  set u := levelCyclotomicCharacter M κ r with hu
  obtain ⟨γ, -, hγ1⟩ := exists_gamma0_diag M u⁻¹
  have hγu : CohCarrier.gamma0Units M γ = u := by
    have := gamma0Units_eq_of_entry M γ u⁻¹⁻¹ hγ1
    rwa [inv_inv] at this
  have hfix : ρ γ (inclBar M H (jBar M H)) = inclBar M H (jBar M H) := by
    have hy' : ((inclBar M H (jBar M H) : qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊥)) :
        LaurentSeries ℚbar) ∈ qExpFunctionFieldC ℚbar (CohCarrier.GammaH M ⊤) :=
      IntermediateField.subset_adjoin ℚbar _ (jqModC_mem_intFormRatiosC ℚbar _)
    exact (hfixH ⊤ _).1 hy' γ (mem_GammaH_of_gamma0Units_mem M γ (Subgroup.mem_top _))
  have hcoeff : arithmeticRingAut (xHFunctionField M H) r (jBar M H) = jBar M H := by
    apply Subtype.ext
    show coeffMap (r : ℚbar →+* ℚbar) (jqModC ℚbar) = jqModC ℚbar
    exact coeffMap_jqModC _
  have key : inclBar M H (diamondAutHBar M H u
      (arithmeticRingAut (xHFunctionField M H) r (jBar M H))) = inclBar M H (jBar M H) := by
    rw [hcoeff, ← hγu, ← rho_inclBar M H ρ hρ γ]
    exact hfix
  show diamondAutHBar M H u (arithmeticRingAut (xHFunctionField M H) r (jBar M H)) = jBar M H
  exact RingHom.injective (inclBar M H).toRingHom key

/-- `g_r` carries places over `a` to places over `r a`, at every level. -/
theorem isOver_galois (r : Gal) {a : ℚbar} {v : Place ℚbar (xHFunctionFieldBar M H)}
    (hv : IsOver M H a v) : IsOver M H (r a) (cyclotomicDiamondGalois M H κ r • v) := by
  unfold IsOver at hv ⊢
  have h := ord_smul (cyclotomicDiamondGalois M H κ r) v
    (jBar M H - algebraMap ℚbar (xHFunctionFieldBar M H) a)
  rw [smul_sub, cdg_smul_of_mem M H κ r (jBar_mem_twistedInvariants M H κ),
    cdg_smul_algebraMap] at h
  rw [h]
  exact hv

/-- **R1, Galois law at level one.** `g_r` carries the unique place over `a` to the unique place
over `r a` (the single marking is fixed). -/
theorem levelOne_galois (H₁ : Subgroup (ZMod 1)ˣ) (κ₁ : CyclotomicField 1 ℚ →ₐ[ℚ] ℚbar) (r : Gal)
    (a : ℚbar) (v : Place ℚbar (xHFunctionFieldBar 1 H₁)) (hv : IsOver 1 H₁ a v) :
    IsOver 1 H₁ (r a) (cyclotomicDiamondGalois 1 H₁ κ₁ r • v) ∧
      ∀ w : Place ℚbar (xHFunctionFieldBar 1 H₁), IsOver 1 H₁ (r a) w →
        w = cyclotomicDiamondGalois 1 H₁ κ₁ r • v := by
  have hg := isOver_galois 1 H₁ κ₁ r hv
  refine ⟨hg, fun w hw => ?_⟩
  obtain ⟨⟨v₀, -, huniq⟩, -⟩ := levelOne_fibre H₁ (r a)
  exact (huniq w hw).trans (huniq _ hg).symm

end Paper60.Descent

#print axioms Paper60.Descent.jBar_mem_twistedInvariants
#print axioms Paper60.Descent.isOver_galois
#print axioms Paper60.Descent.levelOne_galois
