import WeberCurve
import WeberEvaluation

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
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "X" => Analytic.Curve ΓΔ
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Pa" => Place Qbar Fa
set_option quotPrecheck false

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open P2MW.S_ModularCurve_exists_gamma1_isIntegralQExp_fourier_and_toricPoint_eq_sum.ToricFourier

variable {ι : Qbar →ₐ[ℚ] ℂ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "Γb" => gammaDelta N ⊥
local notation "Gb" => Analytic.projectiveGroup Γb
local notation "Xb" => Analytic.Curve Γb
local notation "qb" => (fun τ : ℍ => ofQuotient (Γ := Gb) (Quotient.mk'' τ))

attribute [local instance] curve_elliptic

section Polynomial
variable {A : Type} [CommRing A]

/-- A product over the subgroup, including repetitions, in an arbitrary ring. -/
def roots (H : Subgroup (ZMod N)ˣ) (w : (ZMod N)ˣ → A) : Polynomial A :=
  ∏ u : H, (Polynomial.X - Polynomial.C (w u))

theorem roots_map {B : Type} [CommRing B] (H : Subgroup (ZMod N)ˣ)
    (w : (ZMod N)ˣ → A) (f : A →+* B) (n : ℕ) :
    f ((roots H w).coeff n) = (roots H (fun u => f (w u))).coeff n := by
  rw [← Polynomial.coeff_map, roots, Polynomial.map_prod, roots]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
end Polynomial

section Evaluation
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

def ev (y : Y) : (MeromorphicFunction.place y).integers →+* ℂ where
  toFun f := f.val.finitePart y
  map_zero' := by change (0 : MeromorphicFunction Y).finitePart y = _; simp
  map_one' := by change (1 : MeromorphicFunction Y).finitePart y = _; simp
  map_add' f g := MeromorphicFunction.finitePart_of_eq_coe
    (MeromorphicFunction.add_apply_of_eq_coe
      (MeromorphicFunction.coe_finitePart (MeromorphicFunction.mem_integers_place_iff.mp f.2)).symm
      (MeromorphicFunction.coe_finitePart (MeromorphicFunction.mem_integers_place_iff.mp g.2)).symm)
  map_mul' f g := MeromorphicFunction.finitePart_of_eq_coe
    (MeromorphicFunction.mul_apply_of_eq_coe
      (MeromorphicFunction.coe_finitePart (MeromorphicFunction.mem_integers_place_iff.mp f.2)).symm
      (MeromorphicFunction.coe_finitePart (MeromorphicFunction.mem_integers_place_iff.mp g.2)).symm)

theorem roots_eval (H : Subgroup (ZMod N)ˣ) (y : Y) (F : (ZMod N)ˣ → MeromorphicFunction Y)
    (w : (ZMod N)ˣ → ℂ) (h : ∀ t, F t y = (w t : OnePoint ℂ)) (n : ℕ) :
    (roots H F).coeff n y = ((roots H w).coeff n : OnePoint ℂ) := by
  let V := (MeromorphicFunction.place y).integers
  let f : (ZMod N)ˣ → V := fun t => ⟨F t, MeromorphicFunction.mem_integers_place_iff.mpr
    (by rw [h]; exact OnePoint.coe_ne_infty _)⟩
  have he : (fun t => ev y (f t)) = w := funext fun t =>
    MeromorphicFunction.finitePart_of_eq_coe (h t)
  have hc := roots_map H f (ev y) n
  rw [he] at hc
  change (roots H (fun t => V.subtype (f t))).coeff n y = _
  rw [← roots_map, ← hc]
  exact (MeromorphicFunction.coe_finitePart
    (MeromorphicFunction.mem_integers_place_iff.mp ((roots H f).coeff n).property)).symm

end Evaluation

omit [NeZero N] in
theorem bottom_le : Gb ≤ G := by
  apply Subgroup.map_mono
  rw [← gammaH_eq_gammaDelta N ⊥, GammaH_bot]
  exact gamma1_le_gammaDelta N Δ

omit [NeZero N] in
theorem bottom_exp (F : MeromorphicFunction X) :
    analyticQExpansion N ⊥ (compactifiedQuotientComap bottom_le F) =
      analyticQExpansion N Δ F := by
  rw [analyticQExpansion_apply, analyticQExpansion_apply]
  rfl

theorem coeff_pull (h : Compatible ι κ) (hN : 2 ≤ N)
    (F : (ZMod N)ˣ → MeromorphicFunction Xb)
    (hF : ∀ t, analyticQExpansion N ⊥ (F t) = weberSeries ℂ N (μ N) t) (n : ℕ) :
    compactifiedQuotientComap bottom_le
        (fourierMeromorphic N Δ ι (orbitCoeff N Δ κ hN n)) = (roots Δ F).coeff n := by
  apply (show Function.Injective (analyticQExpansion N ⊥) from (analyticQExpansion N ⊥).injective)
  rw [bottom_exp, fourierMeromorphic_qExpansion]
  change coeffMap ι.toRingHom ((roots Δ (weberSeries Qbar N (κ (levelCyclotomicRoot N)))).coeff n) =
    (analyticQExpansion N ⊥).toRingHom ((roots Δ F).coeff n)
  rw [roots_map, roots_map, show (fun u => (analyticQExpansion N ⊥).toRingHom (F u)) =
    (fun u => weberSeries ℂ N (μ N) u) from funext hF]
  simp_rw [embed_series h]

theorem coeff_value (h : Compatible ι κ) (hN : 2 ≤ N) (z : ℍ) (hz : (curve z).j ≠ 1728) (n : ℕ) :
    fourierMeromorphic N Δ ι (orbitCoeff N Δ κ hN n) (qG z) =
      ((orbitPolyW N Δ (curve z) (point z (1 / (N : ℂ)))).coeff n : OnePoint ℂ) := by
  choose F hF hs using fun t => weber_function hN t
  have hc := coeff_pull (Δ := Δ) h hN F hF n
  have he := congrArg (fun f : MeromorphicFunction Xb => f (qb z)) hc
  dsimp only at he
  rw [compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient] at he
  exact he.trans (roots_eval Δ (qb z) F _ (fun t => hs t z hz) n)

/-- Equality of the actual Weber orbit polynomials. The arithmetic marking
and the analytic marking of the point have the same polynomial over ℂ. -/
theorem marking_polynomial (h : Compatible ι κ) (hN : 2 ≤ N) {a : Qbar} (h₁ : a ≠ 1728)
    {P : Pa} (ha : IsOver N Δ a P) {z : ℍ} (hz : arithmeticPoint N Δ ι P = qG z)
    (s : Marking N Δ a) (hs : Specializes N Δ (orbitCoeff N Δ κ hN) P s) :
    (markingPoly N Δ s).map ι.toRingHom =
      orbitPolyW N Δ (curve z) (point z (1 / (N : ℂ))) := by
  have hj : (curve z).j ≠ 1728 := by
    rw [on_j ha hz]
    exact fun e => h₁ (ι.injective (e.trans (map_ofNat ι 1728).symm))
  ext n
  obtain ⟨hf, he⟩ := hs n
  have hv := on_value P _ hz _ hf
  rw [coeff_value h hN z hj, he] at hv
  rw [Polynomial.coeff_map]
  exact (OnePoint.coe_injective hv).symm

end Paper60.Weber
