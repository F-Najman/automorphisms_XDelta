import CheckScanIndices
import CheckScanTraceOp
import CheckScanTraceCoordinates

/-! # Character traces for the scan in §7

On each character space the full trace is the sum of the squared
coefficient norms with the corresponding nebentypus. On a stable space
containing the CM subspace, a subsum containing every CM contribution
gives the trace. The same choice of indices works at every good prime
where the space is stable.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan

open Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion TauCeti HeckeRing.GL2 ModularFormClass
open scoped Classical

noncomputable section

variable (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
  (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local instance : Fintype (cmIndex N χ) := Fintype.ofFinite _
local instance : Fintype (charIndices N χ) := Fintype.ofFinite _

/-- Only indices inducing the given character occur with nonzero
coefficient in a form of that character. -/
theorem mem_charIndices_of_repr_ne_zero (i : LRIndex N 2) {x : S1 N}
    (hx : x ∈ actualSpace N χ) (hi : (lrBasis N).repr x i ≠ 0) : i ∈ charIndices N χ := by
  refine MonoidHom.ext fun d => Units.ext ?_
  have hd : diamondOpCusp 2 d x = (χ d : ℂ) • x := (mem_cuspFormCharSpace_iff 2 χ x).mp hx d
  have he := repr_diagonal (lrBasis N) (diamondOpCusp 2 d)
    (fun v => (v.2.χ (ZMod.unitsMap (dvd_of_mul_left_dvd v.1.property) d) : ℂ))
    (diamond_lrBasis N d) x i
  rw [hd, map_smul, Finsupp.smul_apply, smul_eq_mul] at he
  exact mul_right_cancel₀ hi he.symm

theorem trace_normOp_restrict (W : Submodule ℂ (S1 N)) :
    ∃ s : Finset (LRIndex N 2), s.card = Module.finrank ℂ W ∧
      (∀ i, lrForm N 2 i ∈ W → i ∈ s) ∧
      (∀ i ∈ s, ∃ w ∈ W, (lrBasis N).repr w i ≠ 0) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (hW : ∀ x ∈ W, normOp N ℓ hg x ∈ W),
        LinearMap.trace ℂ W ((normOp N ℓ hg).restrict hW) =
          ((∑ i ∈ s, normAt ℓ i : ℝ) : ℂ) := by
  obtain ⟨s, hc, hm, hn, ht⟩ := exists_trace_indices (lrBasis N) W
  refine ⟨s, hc, fun i h => hm i (by rwa [lrBasis_apply]), hn, ?_⟩
  intro q hq hgood hW
  rw [Complex.ofReal_sum]
  exact ht _ (fun i => (normAt q i : ℂ)) (normOp_lrBasis N q hgood) hW

theorem trace_actual :
    LinearMap.trace ℂ (actualSpace N χ)
        ((normOp N ℓ hg).restrict (normOp_preserves_actual N χ ℓ hg)) =
      ((∑ i : charIndices N χ, normAt ℓ i.val : ℝ) : ℂ) := by
  obtain ⟨s, _, hm, hn, ht⟩ := trace_normOp_restrict N (actualSpace N χ)
  rw [ht]
  apply congrArg Complex.ofReal
  refine Finset.sum_subtype s (p := fun i => i ∈ charIndices N χ) ?_ (normAt ℓ)
  intro i
  constructor
  · intro hi
    obtain ⟨x, hx, hxi⟩ := hn i hi
    exact mem_charIndices_of_repr_ne_zero N χ i hx hxi
  · exact fun hi => hm i (lrForm_mem_actualSpace i hi)

theorem cm_trace_le (W : Submodule ℂ (S1 N)) (hcm : cmSubspace N χ ≤ W)
    (hW : ∀ x ∈ W, normOp N ℓ hg x ∈ W) :
    (∑ i : cmIndex N χ, normAt ℓ i.val) ≤
      (LinearMap.trace ℂ W ((normOp N ℓ hg).restrict hW)).re := by
  obtain ⟨s, _, hm, _, ht⟩ := trace_normOp_restrict N W
  rw [ht, Complex.ofReal_re, ← Finset.sum_subtype (cmIndex N χ).toFinset
    (p := fun i => i ∈ cmIndex N χ) (fun _ => Set.mem_toFinset) (normAt ℓ)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro i hi
  exact hm i (hcm (Submodule.subset_span ⟨i, Set.mem_toFinset.mp hi, rfl⟩))

#print axioms trace_normOp_restrict
#print axioms trace_actual
#print axioms cm_trace_le

end
end Paper60.OggPort.Scan
