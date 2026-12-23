import SectionEightOrdersAfterTraces
import CorollaryOrders
import CheckFourierForgetIff

/-! # Corollaries using the public Section 8 scan

A level and a subgroup order suffice to rule out any dependence on the
order registrations for the X₁ family. The same test applies to the
nonexceptional pairs at levels 63 and 108.
-/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open Scan ClaudeWork.CorollaryX1 ClaudeWork.DescentCorollaries
open ClaudeWork.DescentModular NormalizerLean ModularCurve
open IndependentWork.GenusEnumeration

noncomputable section
local notation "Qb" => AlgebraicClosure ℚ
local notation "Fa" n:max d:max => xHFunctionFieldBar n d
local notation "Ga" n:max d:max => (Fa n d ≃ₐ[Qb] Fa n d)

private theorem checked_orders :
    (remainingOrders.all fun x => decide (x.2.2 ≠ 2 ∧ x.1 ≠ 63 ∧ x.1 ≠ 108)) = true := by
  decide +kernel

/-- Apply the trace proofs to a single subgroup without assuming a
classification at any other level. -/
theorem modular_of_orders_covered {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hs : -1 ∈ Δ) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (he : ¬ IsExceptionalLevel N Δ)
    (hc : ∀ m, (N,m,Nat.card Δ) ∉ remainingOrders) : both N Δ := by
  by_cases hb : 200 < N
  · exact modular_above200_all Δ hs hb
  by_cases hp : passesFull Δ
  · exact both_of_full Δ hs hg hp
  have hn : 13 ≤ N := by
    by_contra! h
    have := IndependentWork.SmallGenus.result N (by omega) Δ
    omega
  obtain ⟨m,s,hm,hv,rfl⟩ := residual_pending hn (by omega) Δ hs hg ⟨he,hp⟩
  obtain ⟨hl,hnf⟩ := List.mem_filter.mp hm
  by_cases hj : (N,m,s) ∈ tracePairs
  · obtain ⟨⟨⟨a,b,c⟩,p⟩,hjob,heq⟩ := List.mem_map.mp hj
    change (a,b,c) = (N,m,s) at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl,rfl,rfl⟩ := heq
    have hpend := pendingTraces_iff_basic.mpr
      (basic_iff_open.mpr (open_iff_residual.mpr all_residual_traces))
    exact both_of_trace_job hjob hv (hpend a b c p hjob (List.mem_filter.mpr ⟨hjob,hnf⟩) hv)
  by_cases hd : (N,m,s) = differencePair
  · simp only [differencePair, Prod.mk.injEq] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    exact difference_pair_modular hv
  apply knownOrder_both hl _ hv
  by_contra hk
  obtain ⟨_,_,_,_,hsize,_,_⟩ := eligible_remaining hl
  apply hc m
  rw [hsize]
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hl,decide_eq_true ⟨hd,hj⟩⟩, by simp [hk]⟩

/-- Corollary 1.2 on the analytic curve. -/
theorem corollary12_analytic_complete (N : ℕ) [NeZero N] (hn : N = 13 ∨ 16 ≤ N) :
    X1AutomorphismConclusion N := by
  have h3 : 3 ≤ N := by omega
  have h4 : N ≠ 4 := by omega
  have ht := modular_of_orders_covered (pmOne N) (Subgroup.mem_zpowers _)
    ((genus_x1_iff N).mpr hn) (not_isExceptionalLevel_pmOne N h3) (by
      intro m hm
      exact (of_decide_eq_true (List.all_eq_true.mp checked_orders _ hm)).1 (card_pmOne h3))
  have hall := ht.1
  refine ⟨?_, fun u => ⟨hall u, exists_modular_descent le_top
    (projective_normalizer_pmOne_le_top N) u (hall u)⟩,
    x1_diamonds_normal_of_all_modular N hall, exists_x1_atkinLehner_system N,
    x1_generated_of_all_modular N h4 hall⟩
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  exact card_modularAut_X1 N h3 h4

/-- Corollary 1.2 on the Fourier field, with no classification hypothesis. -/
theorem corollary12_fourier_complete (N : ℕ) [NeZero N] (ι : Qb →ₐ[ℚ] ℂ)
    (hn : N = 13 ∨ 16 ≤ N) : FourierX1Conclusion N ι hn :=
  fourierX1_of_analytic N ι (corollary12_analytic_complete N hn) hn

/-- Remark 9.2 for the arithmetic function fields. The hypothesis on the
lift is equality on the subfield coming from X₀(N). -/
theorem remark92_fourier (ι : Qb →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) (hs : -1 ∈ Δ) (hn : N = 63 ∨ N = 108)
    (b : Ga N ⊤) (hb : ¬ IsFourierModular N ⊤ ι b)
    (a : Ga N Δ) (hl : ∀ f : Fa N ⊤,
      a (fourierForget N le_top f) = fourierForget N le_top (b f)) :
    Δ = ⊤ ∨ (N = 63 ∧ HEq Δ delta63) := by
  have ht : 2 ≤ Analytic.genus (gammaDelta N ⊤) := by
    apply exceptional_genus
    rw [isExceptionalLevel_iff]
    rcases hn with rfl | rfl <;> simp
  have hg : 2 ≤ Analytic.genus (gammaDelta N Δ) := by
    apply ht.trans
    apply IndependentWork.SmallGenus.genus_anti
    rw [gammaDelta_top_eq]
    exact gammaDelta_le_gamma0 N Δ
  have hx : IsExceptionalLevel N Δ := by
    by_contra he
    have hu := modular_of_orders_covered Δ hs hg he (by
      intro m hm
      obtain ⟨_,h63,h108⟩ := of_decide_eq_true (List.all_eq_true.mp checked_orders _ hm)
      exact hn.elim h63 h108)
    have hd := (fourierForget_commutes_iff N ι (Δ := Δ) (Δ' := ⊤) le_top rfl
      (forget le_top) (forget_ofQuotient le_top) hg ht a b).mpr hl
    apply hb
    apply (isFourierModular_iff N ⊤ ι ht b).mpr
    exact (isModular_iff_of_descends hs le_top (fourierAutEquiv N Δ ι hg a)
      (fourierAutEquiv N ⊤ ι ht b) hd).mp (hu.1 _)
  rcases hn with rfl | rfl
  · rcases (isExceptionalLevel_63_iff' Δ).mp hx with h | h
    · exact .inl h
    · exact .inr ⟨rfl, heq_of_eq h⟩
  · exact .inl ((isExceptionalLevel_108_iff' Δ).mp hx)

#print axioms remark92_fourier
#print axioms modular_of_orders_covered
#print axioms corollary12_analytic_complete
#print axioms corollary12_fourier_complete
end
end Paper60.OggPort
