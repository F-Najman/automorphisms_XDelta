import WeberGalois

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

variable {z : ℍ}
open P2MW.S_PeriodPair_weierstrassP_torsion_modularForm_slash_tendsto_atImInfty.EIS2K1
  (W_smul)

/-- The order condition forces the two numerator coordinates of the
torsion point to be primitive modulo the level. -/
theorem primitive_coords (N : ℕ) [NeZero N] (x : ℂ)
    (hx : addOrderOf (point z x) = N) (a b : ℤ)
    (h : (a : ℂ) * z + b = N * x) : IsCoprime (a : ZMod N) (b : ZMod N) := by
  let m := a.gcd b
  let d := m.gcd N
  have hd : d ∣ m := Nat.gcd_dvd_left m N
  have hdN : d ∣ N := Nat.gcd_dvd_right m N
  have ha : (d : ℤ) ∣ a := (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left _ _)
  have hb : (d : ℤ) ∣ b := (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_right _ _)
  have hd1 : d = 1 := by
    obtain ⟨c,hc⟩ := ha
    obtain ⟨e,he⟩ := hb
    obtain ⟨k,hk⟩ := hdN
    rw [hc,he,hk] at h
    push_cast at h
    have hc' : (c : ℂ) * z + e = k * x := by
      have hd' : d ≠ 0 := left_ne_zero_of_mul (hk ▸ NeZero.ne N)
      apply mul_left_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast hd')
      linear_combination h
    have hm : k • point z x = 0 := by
      change k • pointMap z x = _
      rw [← map_nsmul, nsmul_eq_mul]
      exact (point_zero z _).mpr ((lattice_coords z _).mpr ⟨c,e,hc'⟩)
    have hdiv : N ∣ k := hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm
    have hk' : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hk ▸ NeZero.ne N))
    have hle : d * k ≤ 1 * k := by rw [← hk, one_mul]; exact Nat.le_of_dvd hk' hdiv
    exact le_antisymm (Nat.le_of_mul_le_mul_right hle hk')
      (Nat.pos_of_ne_zero (left_ne_zero_of_mul (hk ▸ NeZero.ne N)))
  have hu : IsUnit (m : ZMod N) := (ZMod.isUnit_iff_coprime m N).mpr hd1
  obtain ⟨u,hu⟩ := hu
  have hg : (m : ZMod N) = (a : ZMod N) * a.gcdA b + b * a.gcdB b := by
    simpa [m] using congrArg (Int.castRingHom (ZMod N)) (Int.gcd_eq_gcd_ab a b)
  refine ⟨(↑u⁻¹ : ZMod N) * a.gcdA b, (↑u⁻¹ : ZMod N) * a.gcdB b, ?_⟩
  calc
    _ = (↑u⁻¹ : ZMod N) * ((a : ZMod N) * a.gcdA b + b * a.gcdB b) := by ring
    _ = 1 := by rw [← hg, ← hu, u.inv_mul]

theorem realize_row {N : ℕ} (a b : ℤ) (h : IsCoprime (a : ZMod N) (b : ZMod N)) :
    ∃ γ : SL(2, ℤ), (γ 1 0 : ZMod N) = a ∧ (γ 1 1 : ZMod N) = b := by
  obtain ⟨u,v,he⟩ := h
  let g : SL(2, ZMod N) := ⟨!![v,-u;a,b], by
    rw [Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add, add_comm, he]⟩
  obtain ⟨γ,hγ⟩ := map_intCast_zmod_surjective g
  exact ⟨γ, congrArg (fun m : SL(2, ZMod N) => m 1 0) hγ,
    congrArg (fun m : SL(2, ZMod N) => m 1 1) hγ⟩

/-- All primitive torsion points of a complex torus arise from the
distinguished point at a change of integral basis. -/
theorem primitive_row (N : ℕ) [NeZero N] (P : EC z) (hp : addOrderOf P = N) :
    ∃ γ : SL(2, ℤ), P = point z (((γ 1 0 : ℂ) * z + γ 1 1) / N) := by
  obtain ⟨x, rfl⟩ := point_surj z P
  have hx : (N : ℂ) * x ∈ (pair z).lattice := by
    rw [← point_zero, ← nsmul_eq_mul]
    change pointMap z (N • x) = _
    rw [map_nsmul]
    exact nsmul_of_addOrderOf_eq hp
  obtain ⟨a,b,h⟩ := (lattice_coords z _).mp hx
  obtain ⟨γ,hc,hd⟩ := realize_row a b (primitive_coords N x hp a b h)
  obtain ⟨c,hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp hc.symm
  obtain ⟨d,hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp hd.symm
  refine ⟨γ, ?_⟩
  symm
  apply sub_eq_zero.mp
  change pointMap z _ - pointMap z _ = _
  rw [← map_sub]
  apply (point_zero z _).mpr
  apply (lattice_coords z _).mpr
  refine ⟨c,d,?_⟩
  rw [sub_eq_iff_eq_add.mp hc, sub_eq_iff_eq_add.mp hd]
  push_cast
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
  linear_combination -h

end Paper60.Weber
