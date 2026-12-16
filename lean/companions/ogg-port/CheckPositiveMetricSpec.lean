import CheckPositiveAtlasBasic

/-! # Transfer of densities under a finite map of charted curves -/

set_option autoImplicit false

namespace Paper60.OggPort.Cauchy

/-- Integrate a sum over a fibre by transferring it to the covering curve
with the squared complex Jacobian. The finite set of exceptional fibres
may include all branch values. -/
def AtlasTransfer : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (a : Atlas X) (b : Atlas Y) (jX : X → ℂ → ℂ) (jY : Y → ℂ → ℂ)
    (r : Y → X) (J : Y → ℂ) (B : Finset X) (fib : X → Finset Y),
    Continuous r →
    (∀ x y, y ∈ fib x ↔ r y = x) →
    (∀ i, ∀ z ∈ (chartAt ℂ i).target, jX i z ≠ 0) →
    (∀ i, ∀ z ∈ (chartAt ℂ i).target, jY i z ≠ 0) →
    (∀ y, r y ∉ B → J y ≠ 0) →
    (∀ (y : Y) (x : X) (z : ℂ), z ∈ (chartAt ℂ y).target →
      r ((chartAt ℂ y).symm z) ∈ (chartAt ℂ x).source →
      let w := (chartAt ℂ y).symm z
      HasDerivAt (fun s => chartAt ℂ x (r ((chartAt ℂ y).symm s)))
        (J w * jY y z / jX x (chartAt ℂ x (r w))) z) →
    ∀ (F : X → ℝ) (G A : Y → ℝ), Good jX F → Good jY G →
      (∀ x, x ∉ B → F x = ∑ w ∈ fib x, A w) →
      (∀ w, r w ∉ B → G w = ‖J w‖ ^ 2 * A w) →
      a.integrate jX F = b.integrate jY G

end Paper60.OggPort.Cauchy
