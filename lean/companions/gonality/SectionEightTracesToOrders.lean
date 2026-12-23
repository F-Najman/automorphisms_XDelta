import SectionEightEisenResults

/-! # The order reduction with a direct proof for the exceptional trace pair

An inert prime can settle the pair at level 144 independently of the
particular sufficient norm bound at 5 in `DifferenceInput`.
-/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open Scan IndependentWork.GenusEnumeration

theorem theorem11_iff_orders_of_traces (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    (ht : ResidualTraces)
    (hd : ∀ hv : validB 144 differencePair.2.1 = true, both 144 (maskSub _ hv)) :
    AnalyticTheorem11 ↔ ExclusionOn remainingOrders ι := by
  have hpending := pendingTraces_iff_basic.mpr (basic_iff_open.mpr (open_iff_residual.mpr ht))
  constructor
  · intro h n m s _ hm
    exact (theorem11_iff_list ι).mp h n m s (List.mem_filter.mp (List.mem_filter.mp hm).1).1
  · intro h
    apply (theorem11_iff_pending ι).mpr
    intro n m s _ hm hv
    obtain ⟨hl,hn⟩ := List.mem_filter.mp hm
    by_cases hj : (n,m,s) ∈ tracePairs
    · obtain ⟨⟨⟨a,b,c⟩,p⟩,hp,he⟩ := List.mem_map.mp hj
      change (a,b,c) = (n,m,s) at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact (both_of_trace_job hp hv (hpending a b c p hp (List.mem_filter.mpr ⟨hp,hn⟩) hv)).2 ι
    by_cases he : (n,m,s) = differencePair
    · simp only [differencePair, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact (hd hv).2 ι
    by_cases hk : knownOrder (n,m,s) = true
    · exact knownOrder_sound ι hl hk hv
    · have ho : (n,m,s) ∈ otherPairs := List.mem_filter.mpr ⟨hl,decide_eq_true ⟨he,hj⟩⟩
      exact h n m s (List.mem_filter.mpr ⟨ho,by simp [hk]⟩) hv

#print axioms theorem11_iff_orders_of_traces
end Paper60.OggPort
