import P56Fibre
import P56Modular

/-! Explicit forms at marked pairs and on the finite j-fibres. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Criterion

open Paper60.OggPort Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.Weighted
open Paper60.OneCorrespondence Paper60.SectionThree
open TauCeti.RiemannSurface
open scoped MatrixGroups Manifold Classical

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "X" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open NeronModelInfra
variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver Arithmetic.base R.model.toBase

open Paper60.Weber Paper60.Descent
attribute [local instance high] RatFunc.instAlgebraOfPolynomial
variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)
    (ι : Qbar →ₐ[ℚ] ℂ)
local notation "m" => moduli R hs J ι
local notation "Pa" => Place Qbar Fa

theorem points_inj (u : CurveAut R) : Function.Injective (points R u) := by
  rw [points_pull]
  intro x y he
  obtain ⟨P,rfl⟩ := R.points.surjective x
  obtain ⟨Q,rfl⟩ := R.points.surjective y
  rw [action_points, action_points] at he
  have h := congrArg (fun w : Pa => (push (pull R u))⁻¹ • w) (R.points.injective he)
  simp only [inv_smul_smul] at h
  exact congrArg R.points h

/-- Count kernels with a given target class. Distinct kernels leading
to isomorphic targets still contribute separately. -/
def multiplicity (ℓ : ℕ) (A B : Pair N Δ) : ℕ :=
  Nat.card {c : A.Kernels ℓ // Nonempty (BarIsogeny A.mark c.val B.mark)}

variable {ℓ : ℕ} [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

include hs in
/-- The coefficient of the divisor at the image point, including cusps. -/
theorem proposition41_coefficient (h : Tests Δ ℓ) (u : CurveAut R)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg) (x y : Pt) :
    onPoints R ℓ (Finsupp.single (points R u x) 1) (points R (conjugate R σ u) y) =
      onPoints R ℓ (Finsupp.single x 1) y := by
  have he := proposition41 R hg hs h u σ hσ x
  rw [← conjugate_points] at he
  rw [he, Finsupp.mapDomain_apply_of_injective (points_inj R _)]

/-- Proposition 4.1 on isomorphism classes of elliptic curves with a marking. -/
theorem proposition41_kernels (h : Tests Δ ℓ) (u : CurveAut R)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (A B A' B' : Pair N Δ)
    (hA : points R u (m A.cls).val = (m A'.cls).val)
    (hB : points R (conjugate R σ u) (m B.cls).val = (m B'.cls).val) :
    multiplicity ℓ A' B' = multiplicity ℓ A B := by
  have he := proposition41_coefficient R hs hg h u σ hσ (m A.cls).val (m B.cls).val
  rw [hA, hB, moduli_coeff R hs J ι hg, moduli_coeff R hs J ι hg] at he
  exact Int.ofNat_injective he

include hs in
/-- Order preservation in terms of the two j-fibres. There is no
requirement that the source and image have the same j-invariant. -/
theorem theorem56_fibres (h : AdmitsPrime Δ) (u : CurveAut R) {a b : Qbar}
    (v : PlaceOver N Δ a) (w : PlaceOver N Δ b)
    (hw : points R u (R.points v.val) = R.points w.val) :
    (fullOrder a : ℤ) * w.val.ord (jBar N Δ - algebraMap Qbar Fa b) =
      (fullOrder b : ℤ) * v.val.ord (jBar N Δ - algebraMap Qbar Fa a) := by
  obtain ⟨L⟩ := line_nonempty
  obtain ⟨J⟩ := jMap_nonempty N Δ κ R.model L
  let ι : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨p,hp,hgood,ht⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,_,hA,_,_,_,ha⟩ := finite_fibre R ι hs J v
  obtain ⟨B,_,hB,_,_,_,hb⟩ := finite_fibre R ι hs J w
  have he := lemma55 R hgood hs J u.val u.property (proposition41 R hgood hs ht u) ι A B
    ((congrArg (points R u) hA).trans (hw.trans hB.symm))
  rw [← ha, ← hb, he]
  ring

end
end Paper60.Criterion
