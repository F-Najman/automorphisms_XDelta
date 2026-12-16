import SectionEightTracePlan

/-! # Reuse an individual trace on every smaller subgroup

The norm trace is a sum of nonnegative contributions from the characters
that are trivial on the subgroup. Inclusion of subgroups reverses that of
character sets. The CM condition is checked separately for each row.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.GenusEnumeration
open scoped Classical

variable {n : ℕ} [NeZero n] {p : ℕ}

theorem fullTrace_antitone [Fact p.Prime] (hg : ¬ p ∣ n)
    {H K : Subgroup (ZMod n)ˣ} (hle : H ≤ K) :
    fullTrace K p hg ≤ fullTrace H p hg := by
  let f : deltaCharacters K → deltaCharacters H := fun χ =>
    ⟨χ.val, (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ H χ.val).mpr fun x hx =>
      (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ K χ.val).mp χ.property x (hle hx)⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : deltaCharacters H => z.val) he)
  let t (χ : deltaCharacters H) :=
    (LinearMap.trace ℂ (actualSpace n χ.val)
      ((normOp n p hg).restrict (normOp_preserves_actual n χ.val p hg))).re
  have hs : fullTrace K p hg = ∑ χ ∈ Finset.univ.image f, t χ := by
    rw [Finset.sum_image hi.injOn]
    rfl
  rw [hs]
  change _ ≤ ∑ χ, t χ
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
  intro χ _ _
  unfold t
  rw [trace_actual, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

abbrev Job := PairCode × ℕ

/-- All assignments use the same prime as the row they cover. -/
def covers (x y : Job) : Bool :=
  x.1.1 == y.1.1 && x.2 == y.2 && (x.1.2.1 &&& y.1.2.1) == y.1.2.1

def maximalJobs : List Job :=
  pendingJobs.filter fun y => !(pendingJobs.any fun x => covers x y && x.1.2.1 != y.1.2.1)

theorem maximal_spec :
    maximalJobs.Nodup ∧ maximalJobs.length = 65 ∧
    ([2,3,5,7].map fun q => (maximalJobs.filter fun x => x.2 == q).length) = [29,17,17,2] ∧
    (pendingJobs.all fun y => maximalJobs.any fun x => covers x y) = true := by
  decide +kernel

/-- An inequality for each maximal subgroup in the finite list. -/
def MaximalTraces : Prop :=
  ∀ (n m s p : ℕ) [NeZero n] (h : ((n,m,s),p) ∈ traceJobs),
    ((n,m,s),p) ∈ maximalJobs → ∀ hv : validB n m = true, TraceTest h hv

theorem trace_of_cover (ht : MaximalTraces) {m s : ℕ} (h : ((n,m,s),p) ∈ traceJobs)
    (hj : ((n,m,s),p) ∈ pendingJobs) (hv : validB n m = true) : TraceTest h hv := by
  obtain ⟨⟨⟨N,M,S⟩,P⟩,hx,he⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp maximal_spec.2.2.2 _ hj)
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨rfl,rfl⟩,hm⟩ := he
  have hx' := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
  obtain ⟨hl,hp,hg⟩ := trace_input hx'
  obtain ⟨_,_,hw,_⟩ := eligible_remaining (List.mem_filter.mp hl).1
  have hi := ht N M S P hx' hx hw
  let : Fact P.Prime := ⟨hp⟩
  apply lt_of_lt_of_le hi
  apply fullTrace_antitone hg
  rw [Kernel.le_mask_iff, Nat.and_comm]
  exact hm

#print axioms fullTrace_antitone
#print axioms maximal_spec
#print axioms trace_of_cover
end Paper60.OggPort.Scan
