import WeightedCusps
import WeberIndependence
import WeberTriples

/-!
Paper 60, the moduli and Hecke conventions of §2 on the same smooth proper
model over ℚ. The normalization of the second projection and the equality
of divisor weights are proved before taking any Picard-group quotient.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge Paper60.OggHecke
open Paper60.Arithmetic Paper60.Weighted
open NeronModelInfra ModularCurve AlgebraicCurve CategoryTheory
open MulAction Subgroup Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface
open scoped UpperHalfPlane Manifold Classical

noncomputable section
namespace Paper60.Weber

attribute [local instance high] RatFunc.instAlgebraOfPolynomial

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

/-- The arithmetic elliptic order is the largest local index at the actual
moduli point, including when several kernels give the same quotient. -/
theorem moduli_ramification (R : RationalCurve N Δ κ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L) (ι : Qbar →ₐ[ℚ] ℂ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (a : Pair N Δ) :
    a.order ∈ ({1,2,3} : Set ℕ) ∧
    IsGreatest (localMultiplicity (firstProjection N ℓ Δ) ''
      {y | firstProjection N ℓ Δ y = realize ι R (moduli R hs J ι a.cls).val}) a.order := by
  obtain ⟨z,hz,⟨p⟩⟩ := pairPoint_spec R hs ι a
  rw [moduli_apply,hz]
  exact ramification_at_pair hg hs a p

/-- A cyclotomic embedding exists at every level, including level one. -/
def cyclotomicEmbedding (N : ℕ) [NeZero N] : CyclotomicField N ℚ →ₐ[ℚ] Qbar :=
  IsAlgClosed.lift

/-- A single rational model and a single bijection, simultaneously for
every arithmetic marking, Galois element, diamond, cusp and good prime.
The two equivalences are given by `R.cusps J ι` and `moduli R hs J ι`. -/
theorem arithmetic_descent (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar) :
    ∃ (R : RationalCurve N Δ κ) (L : CurveModel ℚ (RatFunc ℚ))
      (J : JMap N Δ κ R.model L) (ι : Qbar →ₐ[ℚ] ℂ),
      Compatible ι κ ∧
      (∀ ι', Compatible ι' κ → moduli R hs J ι = moduli R hs J ι') ∧
      (∀ c, (R.cusps J ι c).val = R.points (cuspPlace N Δ ι c)) ∧
      (∀ r x, R.OverInfinity J (act R r x) ↔ R.OverInfinity J x) ∧
      (∀ a : Pair N Δ, R.HasJ (moduli R hs J ι a.cls).val a.E.j) ∧
      (∀ (r : Gal) (a : Pair N Δ), (moduli R hs J ι (a.galois r).cls).val =
        act R r (moduli R hs J ι a.cls).val) ∧
      (∀ d (a : Pair N Δ), (moduli R hs J ι (a.diamond d).cls).val =
        move R d (moduli R hs J ι a.cls).val) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ N →
        (∀ r D, onPoints R ℓ (Finsupp.mapDomain (act R r) D) =
          (onPoints R ℓ D).mapDomain (act R r)) ∧
        (∀ x y, R.OverInfinity J x → y ∈ (onPoints R ℓ (Finsupp.single x 1)).support →
          R.OverInfinity J y) ∧
        (∀ a : Pair N Δ, ∃ b : a.Kernels ℓ → Classes N Δ,
          (∀ C t, QuotientPair a C.val t ↔ b C = t) ∧
          onPoints R ℓ (Finsupp.single (moduli R hs J ι a.cls).val 1) =
            ∑ᶠ C, Finsupp.single (moduli R hs J ι (b C)).val 1) ∧
        (∀ a b : Pair N Δ,
          onPoints R ℓ (Finsupp.single (moduli R hs J ι a.cls).val 1) (moduli R hs J ι b.cls).val =
            (Nat.card {C : a.Kernels ℓ // Nonempty (BarIsogeny a.mark C.val b.mark)} : ℤ)) ∧
        (∀ a : Pair N Δ, a.order ∈ ({1,2,3} : Set ℕ) ∧
          IsGreatest (localMultiplicity (firstProjection N ℓ Δ) ''
            {y | firstProjection N ℓ Δ y = realize ι R (moduli R hs J ι a.cls).val}) a.order) := by
  obtain ⟨R⟩ := rationalCurve_nonempty N Δ κ
  obtain ⟨L⟩ := line_nonempty
  obtain ⟨J⟩ := jMap_nonempty N Δ κ R.model L
  obtain ⟨ι,hi⟩ := exists_compatible κ
  refine ⟨R,L,J,ι,hi,fun _ => moduli_independent R hs J hi,
    R.cusp_apply J ι, R.overInfinity_galois J, pairPoint_j R hs ι,
    fun r a => Subtype.ext (moduli_galois R hs J hi r a), moduli_diamond R hs J ι, ?_⟩
  intro ℓ hp hg
  refine ⟨onPoints_galois R, onPoints_cusp R J hg hs, ?_,
    moduli_coeff R hs J ι hg, moduli_ramification R hs J ι hg⟩
  intro a
  obtain ⟨b,hb,-,he⟩ := moduli_hecke R hs J ι hg a
  exact ⟨b,hb,he⟩

end Paper60.Weber
