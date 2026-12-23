import SectionEight
import CheckIntersectionLevels
import CheckRealTwistCM
import CheckFourierForget
import CheckScanPassing

/-! # Applying the CM estimates to the actual curves in §8

Intersecting the numerical test with a certified uniform CM bound gives
a count of modularity conclusions. We use both branches at level 105.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.Hecke Paper60.GonalityBridge Paper60.Levels Paper60.SectionSeven
open Paper60.SectionEight
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

/-- All automorphisms are modular in both realizations. -/
def both (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) : Prop :=
  (∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u) ∧
  ∀ (ι : ℚbar →ₐ[ℚ] ℂ) (a : xHFunctionFieldBar N Δ ≃ₐ[ℚbar] xHFunctionFieldBar N Δ),
    IsFourierModular N Δ ι a

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

/-- The CM and numerical inputs may have been proved separately. -/
theorem both_of_cm_and_either (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hcm : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ))
    (h : passesEither N Δ) : both N Δ := by
  obtain ⟨ℓ, hp, hg, halt⟩ := h
  let : Fact ℓ.Prime := ⟨hp⟩
  have hf (ι : ℚbar →ₐ[ℚ] ℂ) :=
    modular_of_numerical_alternative Δ hs ι (packetCMUpperBound Δ) hcm ℓ hg halt
      (fun _ => strictTraceIntersection Δ hs ι)
  let i : ℚbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact ⟨(fourier_all_modular_iff N Δ i (by omega)).mp (hf i), hf⟩

theorem small_both (hn : N ∈ smallLevels) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (h : passesEither N Δ) : both N Δ :=
  both_of_cm_and_either Δ hs (cm_small N hn Δ hs) h

/-- Every subgroup counted in the two numerical branches at a selected
level provides a modularity theorem. The injection is the identity on Δ. -/
theorem small_count_le (hn : N ∈ smallLevels) :
    countWith passesEither N ≤ countWith both N := by
  unfold countWith
  refine Nat.card_le_card_of_injective (fun δ => ⟨δ.val, δ.2.1, δ.2.2.1, inferInstance,
    small_both δ.val hn δ.2.1 δ.2.2.2.choose_spec⟩) ?_
  intro _ _ he
  have hval := congrArg Subtype.val he
  exact Subtype.ext hval

/-- At least 673 of the signed subgroups of genus at least two in the
small-level scan have only modular automorphisms. -/
theorem small_modularity_count :
    673 ≤ ∑ N ∈ Finset.Icc 13 200, countWith both N := by
  rw [← small_point_count_with_105]
  apply Finset.sum_le_sum
  intro n hn
  have hpos := (Finset.mem_Icc.mp hn).1
  let : NeZero n := ⟨by omega⟩
  split
  · next he =>
    subst n
    exact level105_either.trans (small_count_le mem_smallLevels_105)
  · split
    · next hm =>
      exact ((pointCount_le_strict n).trans (strict_le_either n)).trans (small_count_le hm)
    · exact Nat.zero_le _

#print axioms both_of_cm_and_either
#print axioms small_both
#print axioms small_count_le
#print axioms small_modularity_count

end
end Paper60.OggPort.Scan
