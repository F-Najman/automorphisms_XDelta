import CheckPositivePeriod
import CheckIntersectionProjections

/-! # Transport of a matrix representation along the Picard conorm

The conorm identifies all torsion. Its Tate module isomorphism therefore
transports the whole endomorphism ring, including endomorphisms which
need not themselves come from maps of the Jacobian.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.RiemannSurface
open scoped TensorProduct

noncomputable section

private theorem tateRepTransport {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (c : A →+ B) (hc : Function.Injective c)
    (ht : ∀ y : B, IsOfFinAddOrder y → y ∈ c.range)
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
    (τ : k ≃+* ℂ) {n : ℕ}
    (ρ : Module.End k (k ⊗[ℤ_[p]] TateModule p B) →+* Matrix (Fin n) (Fin n) ℂ)
    (htr : ∀ F, (ρ F).trace = τ (LinearMap.trace k (k ⊗[ℤ_[p]] TateModule p B) F)) :
    ∃ ρ' : Module.End k (k ⊗[ℤ_[p]] TateModule p A) →+* Matrix (Fin n) (Fin n) ℂ,
      (∀ F, (ρ' F).trace = τ (LinearMap.trace k (k ⊗[ℤ_[p]] TateModule p A) F)) ∧
      ∀ (u : AddMonoid.End B) (v : AddMonoid.End A), (∀ x, u (c x) = c (v x)) →
        ρ' ((TateModule.rep p A (AddMonoid.End A) v).baseChange k) =
        ρ ((TateModule.rep p B (AddMonoid.End B) u).baseChange k) := by
  let e := PeriodTate.tateEquivOfInjective (p := p) c hc ht
  let E := LinearEquiv.baseChange ℤ_[p] k _ _ e
  refine ⟨ρ.comp E.conjRingEquiv.toRingHom, ?_, ?_⟩
  · intro F
    change (ρ (E.conj F)).trace = _
    rw [htr, LinearMap.trace_conj']
  · intro u v huv
    let f := TateModule.rep p A (AddMonoid.End A) v
    let g := TateModule.rep p B (AddMonoid.End B) u
    have he (z : TateModule p A) : e (f z) = g (e z) :=
      PeriodTate.tateMap_naturality c v u (fun x => (huv x).symm) z
    have hE (z : k ⊗[ℤ_[p]] TateModule p A) :
        E (f.baseChange k z) = g.baseChange k (E z) := by
      induction z using TensorProduct.inductionOn with
      | tmul a t => simp only [E, LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, he]
      | add x y hx hy => simp only [map_add, hx, hy]
    apply congrArg ρ
    apply LinearMap.ext
    intro z
    change E (f.baseChange k (E.symm z)) = g.baseChange k z
    rw [hE, E.apply_symm_apply]

local notation "ℚbar" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (ι : ℚbar →ₐ[ℚ] ℂ) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]

local notation "K" => xHFunctionField N Δ
local notation "Fc" => laurentBaseChange ℂ K
local notation "Ja" => JH N Δ
local notation "Jc" => Pic0 ℂ Fc
local notation "c" => complexFourierPicardConorm ι K (intermediateFourierFieldGenerators N Δ)
local notation "Va" => k ⊗[ℤ_[p]] TateModule p Ja
local notation "Vc" => k ⊗[ℤ_[p]] TateModule p Jc

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := (intermediateFourierFieldGenerators N Δ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

/-- The arithmetic Tate module has a trace-preserving matrix realization
agreeing with the chosen complex one on every compatible pair of actions. -/
theorem exists_positive_period_rep_arithmetic (τ : k ≃+* ℂ) {n : ℕ}
    (ρ : Module.End k Vc →+* Matrix (Fin n) (Fin n) ℂ)
    (htr : ∀ F, (ρ F).trace = τ (LinearMap.trace k Vc F)) :
    ∃ ρ' : Module.End k Va →+* Matrix (Fin n) (Fin n) ℂ,
      (∀ F, (ρ' F).trace = τ (LinearMap.trace k Va F)) ∧
      ∀ (u : AddMonoid.End Jc) (v : AddMonoid.End Ja), (∀ x, u (c x) = c (v x)) →
        ρ' ((TateModule.rep p Ja (AddMonoid.End Ja) v).baseChange k) =
        ρ ((TateModule.rep p Jc (AddMonoid.End Jc) u).baseChange k) := by
  refine tateRepTransport c
    (complexFourierPicardConorm_injective ι K (intermediateFourierFieldGenerators N Δ))
    ?_ p k τ ρ htr
  intro y hy
  obtain ⟨m, hm, hm'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
  obtain ⟨x, _, hx⟩ := complexFourierPicardConorm_surjectiveOn_torsion ι K
    (intermediateFourierFieldGenerators N Δ) m hm.ne' y hm'
  exact ⟨x, hx⟩

#print axioms exists_positive_period_rep_arithmetic

end
end Paper60.OggPort
