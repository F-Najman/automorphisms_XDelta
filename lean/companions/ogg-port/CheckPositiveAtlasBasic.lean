import CheckPositiveChart

/-! # Integration of a real density in a finite partition by charts -/

set_option autoImplicit false
namespace Paper60.OggPort.Cauchy
open MeasureTheory
noncomputable section

/-- A measurable partition by pieces compactly contained in coordinate
charts. Their interiors together meet every nonempty open set. -/
structure Atlas (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] where
  idx : Finset X
  piece : X → Set X
  measurable : ∀ i ∈ idx, MeasurableSet (piece i)
  sub : ∀ i ∈ idx, closure (piece i) ⊆ (chartAt ℂ i).source
  unique : ∀ x, ∃! i, i ∈ idx ∧ x ∈ piece i
  meets : ∀ s : Set X, IsOpen s → s.Nonempty → ∃ i ∈ idx, (interior (piece i) ∩ s).Nonempty

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

def density (j : X → ℂ → ℂ) (f : X → ℝ) (i : X) (z : ℂ) : ℝ :=
  f ((chartAt ℂ i).symm z) * ‖j i z‖ ^ 2

def Good (j : X → ℂ → ℂ) (f : X → ℝ) : Prop :=
  ∀ i, ContinuousOn (density j f i) (chartAt ℂ i).target

variable [MeasurableSpace X]

def Atlas.coord (a : Atlas X) (i : X) : Set ℂ := (chartAt ℂ i) '' a.piece i

def Atlas.integrate (a : Atlas X) (j : X → ℂ → ℂ) (f : X → ℝ) : ℝ :=
  ∑ i ∈ a.idx, ∫ z in a.coord i, density j f i z

end
end Paper60.OggPort.Cauchy
