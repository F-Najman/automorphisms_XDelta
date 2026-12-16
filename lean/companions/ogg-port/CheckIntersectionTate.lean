import CheckIntersectionFibres
import CheckIntersectionTranspose

/-! # Transport of the two cross traces to the analytic Picard group

The bare Hecke operator on the analytic curve is the inverse-diamond
multiple of the native arithmetic operator. The transpose is the native
operator itself. Both automorphisms act by direct image on divisors.
We work over the integral Tate lattice before extending scalars.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped TensorProduct Manifold

noncomputable section

section Linear
variable {R A V W : Type} [CommRing R] [Field A] [Algebra R A]
  [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]
  [Module.Free R V] [Module.Finite R V]

/-- Comparison of the trace of an integral endomorphism in two realizations. -/
theorem trace_baseChange_of_intertwines (e : V ≃ₗ[R] W)
    (f : Module.End R V) (g : Module.End R W) (h : ∀ x, g (e x) = e (f x)) :
    LinearMap.trace A _ (f.baseChange A) = algebraMap R A (LinearMap.trace R _ g) := by
  have he : e.conj f = g := by
    apply LinearMap.ext
    intro w
    obtain ⟨x, rfl⟩ := e.surjective w
    change e (f (e.symm (e x))) = _
    rw [e.symm_apply_apply, h]
  rw [LinearMap.trace_baseChange, ← he, LinearMap.trace_conj']

end Linear

local notation "ℚbar" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
  (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "Aut" => Analytic.Aut Γ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "Ja" => JH N Δ
local notation "Jx" => AnalyticPicZero X
local notation "W" => k ⊗[ℤ_[p]] TateModule p Ja
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "D" => arithmeticDiamond N Δ
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩
local notation "B" => act (D (primeDiamond hg)) * T
local notation "act₀" => fun a : Ga => JH.tateEnd N Δ p (DistribSMul.toAddMonoidHom Ja a⁻¹)
local notation "T₀" => JH.tateEnd N Δ p (heckeOperatorHAlong ℚbar N Δ ℓ)
local notation "B₀" => JH.tateEnd N Δ p (inverseDiamondHecke Δ hg)

theorem bareHeckeTate_eq_baseChange :
    B = (B₀).baseChange k := by
  have hc : B₀ = act₀ (D (primeDiamond hg)) * T₀ := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext j
    change inverseDiamondHecke Δ hg ((x : ℕ → Ja) j) =
      (D (primeDiamond hg))⁻¹ • (heckeOperatorHAlong ℚbar N Δ ℓ ((x : ℕ → Ja) j))
    rw [← map_inv]
    rfl
  rw [hc, LinearMap.baseChange_mul]
  rfl

omit [NeZero N] in
theorem standardHeckeTate_eq_baseChange : T = (T₀).baseChange k := by
  rfl

variable (ι : ℚbar →ₐ[ℚ] ℂ) (basepoint : Analytic.Curve (gammaDelta N Δ))

theorem bareHeckeTate_intertwines (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x : TateModule p Ja) :
    analyticHeckeTate N Δ ℓ p hg (analyticArithmeticTateEquiv N Δ p ι basepoint x) =
      analyticArithmeticTateEquiv N Δ p ι basepoint (B₀ x) := by
  apply Subtype.ext
  funext n
  exact analyticHecke_on_arithmetic N Δ ℓ hg hs ι basepoint ((x : ℕ → Ja) n)

theorem autTate_intertwines_of_descends {u : Aut} {a : Ga}
    (hu : AnalyticAutDescends N Δ ι u a) (x : TateModule p Ja) :
    analyticAutTate N Δ p u (analyticArithmeticTateEquiv N Δ p ι basepoint x) =
      analyticArithmeticTateEquiv N Δ p ι basepoint (act₀ a x) :=
  analyticAutTate_on_arithmetic N Δ p ι basepoint u a hu x

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- On the analytic side the transpose interchanges the two projections. -/
def analyticHeckeTransposeTate : Module.End ℤ_[p] (TateModule p Jx) :=
  TateModule.rep p Jx (AddMonoid.End Jx) (transposePicardAction N ℓ Δ hg)

local notation "A" => analyticAutTate N Δ p
local notation "H" => analyticHeckeTate N Δ ℓ p hg
local notation "Hᵗ" => analyticHeckeTransposeTate N Δ p ℓ hg
local notation "tr" => LinearMap.trace ℤ_[p] (TateModule p Jx)
local notation "cmp" => analyticArithmeticTateEquiv N Δ p ι basepoint

/-- The two cross traces on integral analytic Tate modules, with no
choice of descent data or coefficient field. -/
def analyticIntersectionTrace (u v : Aut) : ℤ_[p] :=
  tr ((A u.symm * Hᵗ) * (A v * H)) + tr ((Hᵗ * A v.symm) * (H * A u))

theorem transposeHeckeTate_intertwines (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (x : TateModule p Ja) :
    Hᵗ (cmp x) = cmp (T₀ x) := by
  apply Subtype.ext
  funext n
  exact analyticHeckeTranspose_on_arithmetic N Δ ℓ hg hs ι basepoint ((x : ℕ → Ja) n)

theorem mixedHeckeTrace_eq_analytic (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    {u v : Aut} {a b : Ga} (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v b) :
    mixedHeckeTrace B T (act a) (act a⁻¹) (act b) (act b⁻¹) =
      algebraMap ℤ_[p] k (analyticIntersectionTrace N Δ p ℓ hg u v) := by
  let _ := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).1
  let _ := (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).2
  let basepoint : X := Classical.arbitrary X
  have ht := transposeHeckeTate_intertwines N Δ p ℓ hg ι basepoint hs
  have ha := autTate_intertwines_of_descends N Δ p ι basepoint hu
  have ha' := autTate_intertwines_of_descends N Δ p ι basepoint
    (analyticAutDescends_symm N Δ ι hu)
  have hb := autTate_intertwines_of_descends N Δ p ι basepoint hv
  have hb' := autTate_intertwines_of_descends N Δ p ι basepoint
    (analyticAutDescends_symm N Δ ι hv)
  have hh := bareHeckeTate_intertwines N Δ p ℓ hg ι basepoint hs
  rw [bareHeckeTate_eq_baseChange, standardHeckeTate_eq_baseChange]
  unfold mixedHeckeTrace intermediateJacobianAutTate analyticIntersectionTrace
  rw [map_add]
  simp only [← LinearMap.baseChange_mul]
  congr 1
  · apply trace_baseChange_of_intertwines (analyticArithmeticTateEquiv N Δ p ι basepoint)
    intro x
    simp only [mul_apply_eq_comp, hh, hb, ht, ha']
  · apply trace_baseChange_of_intertwines (analyticArithmeticTateEquiv N Δ p ι basepoint)
    intro x
    simp only [mul_apply_eq_comp, ha, hh, hb', ht]

#print axioms transposeHeckeTate_intertwines
#print axioms mixedHeckeTrace_eq_analytic
#print axioms trace_baseChange_of_intertwines
#print axioms bareHeckeTate_eq_baseChange
#print axioms standardHeckeTate_eq_baseChange
#print axioms bareHeckeTate_intertwines
#print axioms autTate_intertwines_of_descends

end
end Paper60.OggPort
