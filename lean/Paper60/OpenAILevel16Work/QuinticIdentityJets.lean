import Paper60.IndependentWork.EulerProductAtCusp
import Mathlib.Algebra.Polynomial.Div

/-! Specialization of the Euler product estimates to the width-one cusp of X₁(16). -/

noncomputable section

namespace Paper60.OpenAILevel16Work.QuinticIdentity

open Paper60.IndependentWork

abbrev leadingFactors {R : Type*} [Ring R] := EulerProductAtCusp.leadingFactors (R := R) 16
abbrev eulerTail := EulerProductAtCusp.eulerTail 16
abbrev eulerFactors := EulerProductAtCusp.eulerFactors 16
abbrev Jet := EulerProductAtCusp.Jet 11

namespace Jet

open Filter
open scoped Topology

variable {f g h k : ℂ → ℂ} {a b : ℂ}

theorem left (u : Jet f g a) : Tendsto f (𝓝 0) (𝓝 a) :=
  EulerProductAtCusp.Jet.left (by decide) u

theorem refl (h : Tendsto f (𝓝 0) (𝓝 a)) : Jet f f a :=
  EulerProductAtCusp.Jet.refl h

theorem trans (u : Jet f g a) (v : Jet g h a) : Jet f h a :=
  EulerProductAtCusp.Jet.trans u v

theorem add (u : Jet f g a) (v : Jet h k b) :
    Jet (fun q ↦ f q + h q) (fun q ↦ g q + k q) (a + b) :=
  EulerProductAtCusp.Jet.add u v

theorem sub (u : Jet f g a) (v : Jet h k b) :
    Jet (fun q ↦ f q - h q) (fun q ↦ g q - k q) (a - b) :=
  EulerProductAtCusp.Jet.sub u v

theorem const (a : ℂ) : Jet (fun _ ↦ a) (fun _ ↦ a) a :=
  EulerProductAtCusp.Jet.const a

theorem mul (u : Jet f g a) (v : Jet h k b) :
    Jet (fun q ↦ f q * h q) (fun q ↦ g q * k q) (a * b) :=
  EulerProductAtCusp.Jet.mul (by decide) u v

theorem pow (u : Jet f g a) (n : ℕ) : Jet (fun q ↦ f q ^ n) (fun q ↦ g q ^ n) (a ^ n) :=
  EulerProductAtCusp.Jet.pow (by decide) u n

theorem inv (u : Jet f g a) (ha : a ≠ 0) :
    Jet (fun q ↦ (f q)⁻¹) (fun q ↦ (g q)⁻¹) a⁻¹ :=
  EulerProductAtCusp.Jet.inv (by decide) u ha

theorem zpow (u : Jet f g a) (ha : a ≠ 0) (n : ℤ) :
    Jet (fun q ↦ f q ^ n) (fun q ↦ g q ^ n) (a ^ n) :=
  EulerProductAtCusp.Jet.zpow (by decide) u ha n

theorem prod {ι : Type*} (s : Finset ι) {f g : ι → ℂ → ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ s, Jet (f i) (g i) (a i)) :
    Jet (fun q ↦ ∏ i ∈ s, f i q) (fun q ↦ ∏ i ∈ s, g i q) (∏ i ∈ s, a i) :=
  EulerProductAtCusp.Jet.prod (by decide) s h

end Jet

theorem eulerFactors_jet (j : ℕ) (hj : 0 < j) (hj' : j < 16) :
    Jet (eulerFactors j) (leadingFactors j) 1 :=
  EulerProductAtCusp.eulerFactors_jet (by decide) (by decide) j hj hj'

end Paper60.OpenAILevel16Work.QuinticIdentity
