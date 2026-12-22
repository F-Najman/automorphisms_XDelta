import WeberLabels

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

variable {V U : WeierstrassCurve Qbar} {s : XH V.toAffine.Point N Δ} {t : XH U.toAffine.Point N Δ}
  {z w : ℍ}

open CategoryTheory

variable (R : RationalCurve N Δ κ)

variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
attribute [local instance high] RatFunc.instAlgebraOfPolynomial
variable {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)

variable {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Pair.Kernels (a : Pair N Δ) (ℓ : ℕ) := Lines ℓ a.E.toAffine.Point

/-- An arithmetic quotient pair. This predicate refers only to Weierstrass
curves and maps over the algebraic closure, independently of any modular curve. -/
def QuotientPair (a : Pair N Δ) (C : Submodule ℤ a.E.toAffine.Point) (b : Classes N Δ) : Prop :=
  ∃ u : Pair N Δ, u.cls = b ∧ Nonempty (BarIsogeny a.mark C u.mark)

/-- The coefficient of b in the divisor of a counts the subgroups giving
that marked quotient. The formula applies also when a or b is elliptic. -/
theorem moduli_coeff (ι : Qbar →ₐ[ℚ] ℂ) (hg : ¬ ℓ ∣ N) (a b : Pair N Δ) :
    onPoints R ℓ (Finsupp.single (moduli R hs J ι a.cls).val 1) (moduli R hs J ι b.cls).val =
      (Nat.card {C : a.Kernels ℓ // Nonempty (BarIsogeny a.mark C.val b.mark)} : ℤ) :=
  hecke_coeff R hg hs (pairPoint_spec R hs ι a) (pairPoint_spec R hs ι b)

/-- A unique class for each kernel and the exact sum in the arithmetic
divisor group. No choice of quotient equation affects the result. -/
theorem moduli_hecke (ι : Qbar →ₐ[ℚ] ℂ) (hg : ¬ ℓ ∣ N) (a : Pair N Δ) :
    ∃ b : a.Kernels ℓ → Classes N Δ,
      (∀ C t, QuotientPair a C.val t ↔ b C = t) ∧
      (∀ C (u : Pair N Δ), b C = u.cls ↔ Nonempty (BarIsogeny a.mark C.val u.mark)) ∧
      onPoints R ℓ (Finsupp.single (moduli R hs J ι a.cls).val 1) =
        ∑ᶠ C, Finsupp.single (moduli R hs J ι (b C)).val 1 := by
  obtain ⟨y,hy,hu,hd⟩ := hecke_sum R hg hs (pairPoint_spec R hs ι a)
  have ex (C : a.Kernels ℓ) :
      ∃ u : Pair N Δ, pairPoint R hs ι u = y C ∧ Nonempty (BarIsogeny a.mark C.val u.mark) := by
    obtain ⟨c,r,-,hr,hf⟩ := hy C
    let u : Pair N Δ := ⟨fibre c,inferInstance,r⟩
    exact ⟨u,(represents_unique R hs ι u.mark).unique (pairPoint_spec R hs ι u) hr,hf⟩
  choose v hv hf using ex
  have he (C : a.Kernels ℓ) (u : Pair N Δ) :
      (v C).cls = u.cls ↔ Nonempty (BarIsogeny a.mark C.val u.mark) := by
    rw [← pairPoint_eq R hs ι, hv]
    exact hu C _ u.E u.mark (pairPoint_spec R hs ι u)
  refine ⟨fun C => (v C).cls, ?_, he, ?_⟩
  · intro C t
    exact ⟨fun ⟨u,ht,h⟩ => ((he C u).mpr h).trans ht, fun ht => ⟨v C,ht,hf C⟩⟩
  · simp_rw [moduli_apply, hv]
    exact hd

include R hs J in
theorem quotient_unique (hg : ¬ ℓ ∣ N) (a : Pair N Δ) (C : a.Kernels ℓ) :
    ∃! b, QuotientPair a C.val b := by
  obtain ⟨ι,-⟩ := exists_compatible κ
  obtain ⟨b,hb,-⟩ := moduli_hecke R hs J ι hg a
  exact ⟨b C, (hb C _).mpr rfl, fun _ h => ((hb C _).mp h).symm⟩

end Paper60.Weber
