import SectionEightTraceMax

/-! # Transfer of the squared Hecke norm to a multiple of the level

Each primitive form and degeneracy divisor that contributes downstairs
also occurs upstairs when the diamond subgroup reduces into the lower one.
All additional summands are nonnegative.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.GenusEnumeration TauCeti HeckeRing.GL2
open scoped Classical

variable {N M p : ℕ} [NeZero N] [NeZero M] {H : Subgroup (ZMod N)ˣ} {K : Subgroup (ZMod M)ˣ}

noncomputable section

local instance (G : Subgroup (ZMod N)ˣ) : Fintype (compatibleIndices G) := Fintype.ofFinite _
local instance (χ : (ZMod N)ˣ →* ℂˣ) : Fintype (charIndices N χ) := Fintype.ofFinite _

private theorem sum_compatible [Fact p.Prime] (hp : ¬ p ∣ N) :
    fullTrace H p hp = ∑ v : compatibleIndices H, normAt p v.val := by
  rw [trace_sum, total_norm_sum, ← Fintype.sum_sigma
    (fun i : Σ χ : deltaCharacters H, ↥(charIndices N χ.val) => normAt p i.2.val)]
  exact Fintype.sum_equiv (splitAll H) _ _ fun _ => rfl

variable (d : M ∣ N) (hle : H.map (ZMod.unitsMap d) ≤ K)

private def raiseIndex (v : LRIndex M 2) : LRIndex N 2 :=
  ⟨⟨v.1.val, dvd_trans v.1.property d⟩,v.2⟩

omit [NeZero N] [NeZero M] in
private theorem raiseIndex_inj : Function.Injective (raiseIndex d) := by
  rintro ⟨⟨a,ha⟩,g⟩ ⟨⟨b,hb⟩,f⟩ h
  simp only [raiseIndex, Sigma.mk.inj_iff, Subtype.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  cases eq_of_heq h
  rfl

include hle in
private theorem compatible_raise (v : compatibleIndices K) : raiseIndex d v.val ∈ compatibleIndices H := by
  obtain ⟨χ,hχ⟩ := v.property
  refine ⟨⟨χ.val.comp (ZMod.unitsMap d), ?_⟩, ?_⟩
  · apply (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ H _).mpr
    intro x hx
    exact (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ K _).mp χ.property _
      (hle (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩))
  · change v.val.2.χ.comp (ZMod.unitsMap (dvd_trans (dvd_of_mul_left_dvd v.val.1.property) d)) =
      χ.val.comp (ZMod.unitsMap d)
    change v.val.2.χ.comp (ZMod.unitsMap (dvd_of_mul_left_dvd v.val.1.property)) = χ.val at hχ
    rw [← hχ, MonoidHom.comp_assoc, ZMod.unitsMap_comp]

include hle in
theorem fullTrace_of_dvd [Fact p.Prime] (hp : ¬ p ∣ N) :
    fullTrace K p (fun h => hp (dvd_trans h d)) ≤ fullTrace H p hp := by
  let f : compatibleIndices K → compatibleIndices H := fun v =>
    ⟨raiseIndex d v.val, compatible_raise d hle v⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (raiseIndex_inj d (congrArg (fun z : compatibleIndices H => z.val) he))
  rw [sum_compatible, sum_compatible]
  have hs : (∑ v : compatibleIndices K, normAt p v.val) =
      ∑ v ∈ Finset.univ.image f, normAt p v.val := by
    rw [Finset.sum_image hi.injOn]
    rfl
  rw [hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

end

#print axioms fullTrace_of_dvd

/-- The mask of the higher subgroup reduces into the lower subgroup. -/
def liftsJob (x y : Job) : Bool :=
  x.2 == y.2 && decide (x.1.1 ∣ y.1.1) &&
    (List.range y.1.1).all fun i =>
      decide (y.1.2.1.testBit i = true → x.1.2.1.testBit (i % x.1.1) = true)

def basicJobs : List Job :=
  maximalJobs.filter fun y => !(maximalJobs.any fun x => x.1.1 != y.1.1 && liftsJob x y)

theorem basic_spec :
    basicJobs.Nodup ∧ basicJobs.length = 61 ∧
    ([2,3,5,7].map fun q => (basicJobs.filter fun x => x.2 == q).length) = [29,16,14,2] ∧
    (maximalJobs.all fun y => basicJobs.any fun x => liftsJob x y) = true := by
  decide +kernel

def BasicTraces : Prop :=
  ∀ (n m s p : ℕ) [NeZero n] (h : ((n,m,s),p) ∈ traceJobs),
    ((n,m,s),p) ∈ basicJobs → ∀ hv : validB n m = true, TraceTest h hv

theorem maximal_of_basic (ht : BasicTraces) : MaximalTraces := by
  intro n m s p _ h hj hv
  obtain ⟨⟨⟨a,b,c⟩,q⟩,hx,he⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp basic_spec.2.2.2 _ hj)
  simp only [liftsJob, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨rfl,hd⟩,hm⟩ := he
  let : NeZero a := ⟨by
    intro h0
    rw [h0, zero_dvd_iff] at hd
    exact NeZero.ne n hd⟩
  have hx' := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1).1
  obtain ⟨hr,_,_⟩ := trace_input hx'
  obtain ⟨_,_,hw,_⟩ := eligible_remaining (List.mem_filter.mp hr).1
  obtain ⟨_,hp,hg⟩ := trace_input h
  let : Fact q.Prime := ⟨hp⟩
  have hi := ht a b c q hx' hx hw
  refine lt_of_lt_of_le hi (fullTrace_of_dvd hd ?_ hg)
  rintro _ ⟨u,hu,rfl⟩
  rw [mem_maskSub, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
  exact of_decide_eq_true (List.all_eq_true.mp hm _ (List.mem_range.mpr (ZMod.val_lt _)))
    (mem_maskSub.mp hu)

#print axioms basic_spec
#print axioms maximal_of_basic
end Paper60.OggPort.Scan
