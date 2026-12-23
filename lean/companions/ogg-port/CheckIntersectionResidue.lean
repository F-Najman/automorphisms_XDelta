import CheckIntersectionLog
import CheckIntersectionFibres
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Theorem

/-! # The global residue calculation for a proper intersection

The two directions of a Cauchy differential have the poles of the local
incidence logarithm and additional simple poles. Keep these corrections
as a finite formal sum so that even coincident poles are counted correctly.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Paper60.OggPort
open Function Set Filter TauCeti TauCeti.RiemannSurface
open Paper60.GonalityBridge Paper60.Hecke
open scoped Manifold Topology

noncomputable section

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y]

namespace Cauchy

def total {S : Type*} : (S →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun _ => 1)

@[simp] theorem total_single {S : Type*} (x : S) (c : ℂ) :
    total (Finsupp.single x c) = c := by
  simp [total]

/-- Pullback of a pole at x, including its ramification indices. -/
def fibrePoles (a : FiniteHolomorphicMap Y X) (x : X) : Y →₀ ℂ :=
  ∑ z ∈ (a.finite_fiber x).toFinset, Finsupp.single z (localMultiplicity a z : ℂ)

omit [CompactSpace X] in
theorem total_fibrePoles (a : FiniteHolomorphicMap Y X) (x : X) :
    total (fibrePoles a x) = (RiemannSurface.degree a : ℂ) := by
  rw [← fiberMultiplicitySum_eq_degree a.holomorphic a.not_eventuallyConst x,
    fiberMultiplicitySum_eq_sum (a.finite_fiber x)]
  simp [fibrePoles]

private theorem simple_pole {f H : ℂ → ℂ} {z c : ℂ} (hH : AnalyticAt ℂ H z)
    (h : f =ᶠ[𝓝[≠] z] fun t => c * (t - z)⁻¹ + H t) :
    _root_.MeromorphicAt f z ∧ Contour.residue f z = c := by
  have hm : _root_.MeromorphicAt (fun t => c * (t - z)⁻¹) z :=
    (analyticAt_const (v := c)).meromorphicAt.mul ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv)
  refine ⟨(hm.add hH.meromorphicAt).congr h.symm, ?_⟩
  rw [Contour.residue_congr_nhdsNE h]
  change Contour.residue ((fun t => c * (t - z)⁻¹) + H) z = c
  rw [Contour.residue_add hm hH.meromorphicAt,
    Contour.residue_eq_zero_of_analyticAt hH, add_zero]
  simp

/-- In a chart the difference from the incidence logarithm has just
the displayed simple part and a holomorphic remainder. -/
def HasIncidenceExpansion (a b : FiniteHolomorphicMap Y X) (A B : Y → X)
    (ω : OneForm Y) (R : Y →₀ ℂ) : Prop :=
  ∀ z, let w := chartAt ℂ z z
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H w ∧ ω.coeff (chartAt ℂ z) =ᶠ[𝓝[≠] w] fun t =>
      incidenceLog a b A B z t + R z * (t - w)⁻¹ + H t

theorem HasIncidenceExpansion.residue {a b : FiniteHolomorphicMap Y X}
    {A B : Y → X} {ω : OneForm Y} {R : Y →₀ ℂ}
    (h : HasIncidenceExpansion a b A B ω R)
    (hA : MDiff A) (hB : MDiff B) (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) (z : Y) :
    ω.MeromorphicAt z ∧ ω.residue z = (localIntersectionMultiplicity a b A B z : ℂ) + R z := by
  obtain ⟨H, hH, he⟩ := h z
  obtain ⟨G, hG, hf⟩ := incidenceLog_principalPart a b hA hB hfin z
  rw [OneForm.meromorphicAt_def, OneForm.residue_def]
  apply simple_pole (hG.add hH)
  filter_upwards [he, hf] with t ht ht'
  rw [ht, ht']
  change _ = _ + (G t + H t)
  ring

theorem HasIncidenceExpansion.sum {a b : FiniteHolomorphicMap Y X}
    {u v : X → X} {ω : OneForm Y} {R : Y →₀ ℂ}
    (h : HasIncidenceExpansion a b (u ∘ a) (v ∘ b) ω R)
    (hu : MDiff u) (hv : MDiff v)
    (hfin : {t | ∃ y, a y = u (a t) ∧ b y = v (b t)}.Finite) :
    (correspondenceIntersectionNumber a b u v : ℂ) + total R = 0 := by
  classical
  let m := localIntersectionMultiplicity a b (u ∘ a) (v ∘ b)
  have he := h.residue (hu.comp a.holomorphic) (hv.comp b.holomorphic) hfin
  have hm : support m ⊆ ↑hfin.toFinset := by
    intro z hz
    exact hfin.mem_toFinset.mpr ((localIntersectionMultiplicity_pos_iff a b
      (hu.comp a.holomorphic) (hv.comp b.holomorphic) hfin z).mp (Nat.pos_of_ne_zero hz))
  let s := hfin.toFinset ∪ R.support
  have hm' : support m ⊆ ↑s := hm.trans (Finset.coe_subset.mpr Finset.subset_union_left)
  have hr : R.support ⊆ s := Finset.subset_union_right
  have hs : support ω.residue ⊆ ↑s := by
    intro z hz
    by_contra hn
    have hz₁ : m z = 0 := notMem_support.mp (fun h => hn (hm' h))
    have hz₂ : R z = 0 := Finsupp.notMem_support_iff.mp (fun h => hn (hr h))
    exact hz (by rw [(he z).2, show localIntersectionMultiplicity a b (u ∘ a) (v ∘ b) z = 0
      from hz₁, hz₂, Nat.cast_zero, add_zero])
  have hs₀ := OneForm.sum_residue_eq_zero_of_support_subset (fun z => (he z).1) hs
  have ht : total R = ∑ z ∈ s, R z := by
    rw [total, Finsupp.linearCombination_apply, R.sum_of_support_subset hr _ (by simp)]
    simp
  change (↑(∑ᶠ z, m z) : ℂ) + total R = 0
  rw [finsum_eq_sum_of_support_subset m hm', Nat.cast_sum, ht, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun z _ => (he z).2.symm).trans hs₀

#print axioms total_fibrePoles
#print axioms HasIncidenceExpansion.residue
#print axioms HasIncidenceExpansion.sum

end Cauchy
end
end Paper60.OggPort
