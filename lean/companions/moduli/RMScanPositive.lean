import SectionEightCompleteTraces
import SectionEightTraceFinal
import SectionEightEisenResults
import RMScanList

/-! # RMScanPositive: the 1362 curves satisfying a condition of Proposition 4.1 (r2)

Manuscript `main.tex` at `fd7834f`, line 575: "There are $1449$ curves $X_\Delta(N)$ of genus at least
$2$ with $13\leq N\leq 200$, and $1362$ of them satisfy one of the conditions of \Cref{prop:corr}, so
all their automorphisms are modular by \Cref{thm:criterion}. [...] The remaining $87$ curves are the
following." and Proposition 4.1 (`prop:corr`, l. 262–270):
"a) $X_\Delta(N)$ satisfies (CM) and $S_\ell>(\ell+1)^2$,
 b) $S_\ell^\ncm-S_\ell^\cm>(\ell+1)^2$,
 c) $X_\Delta(N)$ satisfies (CM) and $\gon_\C X_\Delta(N)>2(\ell+1)$."

`Prop41 N Δ` below is literally the hypothesis of the library's `OggPort.modularityCriterion`
(the Lean form of Proposition 4.1 + Theorem 5.x): (CM) is `2 g_cm + 1 < g`, `S_ℓ` is
`Re tr(⟨ℓ⟩⁻¹T_ℓ²)` on `S₂(Γ_Δ(N))`, and b) uses the classical CM / non-CM norms.

Main results:
* `prop41_outside_printed`: every signed `Δ` of genus `≥ 2` with `13 ≤ N ≤ 200` that is **not** one of
  the 87 printed pairs satisfies `Prop41`.
* `count_1362`: hence at least `1449 − 87 = 1362` of the 1449 eligible pairs satisfy `Prop41`.
* `prop41_modular`: `Prop41` implies that all automorphisms are modular (Fourier model, any embedding).

No claim is made that the 87 printed pairs fail Proposition 4.1 (except as noted in the report);
the scan-specific negative statement is not certified here.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Paper60.RMScan
open Paper60.IndependentWork.GenusEnumeration Paper60.OggPort Paper60.OggPort.Scan
open Paper60.IndependentWork.HeckeInclusion

/-- **One of the conditions a), b), c) of Proposition 4.1 holds at some good prime `ℓ`.** -/
def Prop41 (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) : Prop :=
  ∃ (ℓ : ℕ) (hp : Fact ℓ.Prime) (hg : ¬ ℓ ∣ N),
    (2 * Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) ∧
        ((ℓ : ℝ) + 1)^2 < (LinearMap.trace ℂ (SH (gammaDelta N Δ))
          (sumSqOp (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) ℓ
            ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg))).re) ∨
      ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ ∨
      (2 * Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) ∧
        2 * (ℓ + 1) < TauCeti.gonality ℂ
          (TauCeti.RiemannSurface.MeromorphicFunction (Analytic.Curve (gammaDelta N Δ))))

/-- `Prop41` is the hypothesis of the modularity criterion. -/
theorem prop41_modular {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (h : Prop41 N Δ) (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    ∀ a, IsFourierModular N Δ ι a := by
  obtain ⟨ℓ, hp, hg, h⟩ := h
  exact modularityCriterion Δ ℓ hg ι hs h

theorem prop41_of_passesFull {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} (h : passesFull Δ) :
    Prop41 N Δ := by
  obtain ⟨ℓ, hp, hg, (⟨hc, hgon | ht⟩ | hd)⟩ := h
  · exact ⟨ℓ, ⟨hp⟩, hg, Or.inr (Or.inr ⟨hc, hgon⟩)⟩
  · haveI : NeZero ℓ := ⟨hp.ne_zero⟩
    exact ⟨ℓ, ⟨hp⟩, hg, Or.inl ⟨hc, (ht (hp.coprime_iff_not_dvd.mpr hg) Δ).1⟩⟩
  · exact ⟨ℓ, ⟨hp⟩, hg, Or.inr (Or.inl hd)⟩

/-- All 127 individual trace jobs hold (`ResidualTraces` and the reductions of the library). -/
theorem pending_traces : PendingTraces :=
  pendingTraces_iff_basic.mpr (basic_iff_open.mpr (open_iff_residual.mpr all_residual_traces))

theorem prop41_of_traceJob {n m s p : ℕ} [NeZero n] (h : ((n,m,s),p) ∈ traceJobs)
    (hv : validB n m = true) : Prop41 n (maskSub m hv) := by
  by_cases hf : n ∈ familyLevels
  · exact prop41_of_passesFull (full_at_family hf _ (neg_one_mem_maskSub hv))
  · have hj : ((n,m,s),p) ∈ pendingJobs := List.mem_filter.mpr ⟨h, decide_eq_true hf⟩
    have ht := pending_traces n m s p h hj hv
    obtain ⟨_, hp, hg⟩ := trace_input h
    haveI : Fact p.Prime := ⟨hp⟩
    have hc := trace_cm h hv
    unfold TraceTest at ht
    rw [trace_comparison] at ht
    exact ⟨p, ⟨hp⟩, hg, Or.inl ⟨hc, ht⟩⟩

theorem prop41_difference (hv : validB 144 differencePair.2.1 = true) :
    Prop41 144 (maskSub differencePair.2.1 hv) := by
  have hb := Inert.difference_bound
  refine ⟨23, ⟨by norm_num⟩, by norm_num, Or.inr (Or.inl ?_)⟩
  have : (((23 : ℕ) : ℝ) + 1) ^ 2 = 576 := by norm_num
  rw [this]
  exact lt_of_lt_of_le (by norm_num) hb

/-- **Positive part.** Every signed subgroup of genus `≥ 2` at a level `13 ≤ N ≤ 200` which is not
one of the 87 printed pairs satisfies one of the conditions of Proposition 4.1. -/
theorem prop41_outside_printed {N : ℕ} [NeZero N] (h1 : 13 ≤ N) (h2 : N ≤ 200)
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (hnp : ¬ ∃ m, ∃ hv : validB N m = true, (N, m) ∈ printed ∧ maskSub m hv = Δ) :
    Prop41 N Δ := by
  by_cases hex : IsExceptionalLevel N Δ
  · exact absurd (exceptional_printed Δ hs hex) hnp
  by_cases hf : passesFull Δ
  · exact prop41_of_passesFull hf
  obtain ⟨m, s, hm, hv, rfl⟩ := residual_listed h1 h2 Δ hs hg ⟨hex, hf⟩
  have hmem : (N, m, s) ∈ tracePairs ++ [differencePair] ++ otherPairs := by
    rw [← List.mem_toFinset, partition_remaining.2.2.2.2.2]
    exact List.mem_toFinset.mpr hm
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (ht | hd) | ho
  · obtain ⟨⟨⟨a, b, c⟩, p⟩, hp, he⟩ := List.mem_map.mp ht
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact prop41_of_traceJob hp hv
  · have h144 : N = 144 := congrArg Prod.fst hd
    subst h144
    have hm' : m = differencePair.2.1 := congrArg (fun x => x.2.1) hd
    subst hm'
    exact prop41_difference hv
  · exfalso
    apply hnp
    refine ⟨m, hv, ?_, rfl⟩
    have := List.all_eq_true.mp printed_vs_otherB.1 (N, m)
      (List.mem_map.mpr ⟨(N, m, s), ho, rfl⟩)
    exact of_decide_eq_true this

#print axioms prop41_modular
#print axioms prop41_of_passesFull
#print axioms prop41_of_traceJob
#print axioms prop41_difference
#print axioms prop41_outside_printed

end Paper60.RMScan
