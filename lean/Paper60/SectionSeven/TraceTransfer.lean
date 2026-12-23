import Paper60.SectionSeven.Reduction

/-! # Transfer of the strict trace test along level divisibility -/

namespace Paper60.SectionSeven

open CongruenceSubgroup CharacterHeckeWork.Hecke630
open IndependentWork.HeckeInclusion CharacterHeckeWork.ResidualTraceAssembly

/-- At the full diamond quotient the diamond-corrected operator is the ordinary
square. A trace certificate at any divisor therefore works at the larger level
whenever the same prime remains good. -/
theorem strictTraceDelta_of_dvd {m n p : ℕ} (hmn : m ∣ n) (hp : p.Prime)
    (h : StrictTraceDelta m p) : StrictTraceDelta n p := by
  intro hn hp0 hcop Δ
  let : NeZero m := ⟨fun h0 => hn.out (by simpa [h0] using hmn)⟩
  have hc := hcop.of_dvd_right hmn
  have ht := (h hc ⊤).1
  have he := trace_sumSqOp_congr (IndependentWork.Eta105Assembly.gammaDelta_top m)
    (gamma1_le_gammaDelta m ⊤) (gammaDelta_le_gamma0 m ⊤) (Gamma1_le_Gamma0 m) le_rfl hc
  rw [sumSqOp_gamma0 hc] at he
  change ((p : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (gammaDelta m ⊤)) _).re at ht
  rw [he, pow_two (heckeGamma0 m p)] at ht
  obtain ⟨hle, him⟩ := trace_le_sumSq hmn (gamma1_le_gammaDelta n Δ)
    (gammaDelta_le_gamma0 n Δ) hp hcop
  exact ⟨ht.trans_le hle, him⟩

/-- Removing the two multiples of 222 from the earlier provisional list. -/
def residualX0 : List ℕ := remainingX0.filter fun n => decide (¬222 ∣ n)

set_option maxHeartbeats 0 in
theorem residualX0_spec : residualX0.Nodup ∧ residualX0.length = 107 ∧
    residualX0.max? = some 438 ∧
    (residualX0.all fun n => decide (200 < n ∧ n ≤ 438)) = true := by
  decide +kernel

/-- An exact description of the previous list at multiples of 222 lets us use
the same good prime in both cases. -/
theorem reduction_of_trace222 (ht : StrictTraceDelta 222 5)
    {n i : ℕ} (hn : 200 < n) (hi : 1 ≤ i) :
    pointCountBound n i ∨ HasStrictTrace n ∨ (i = 1 ∧ n ∈ residualX0) := by
  rcases numerical_reduction hn hi with h | h | ⟨h1, hm⟩ | ⟨_, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · by_cases hd : 222 ∣ n
    · have hle := (of_decide_eq_true (List.all_eq_true.mp remainingX0_spec.2.2 n hm)).2
      have h5 : ¬5 ∣ n := by omega
      exact Or.inr (Or.inl ⟨5, by decide, h5, strictTraceDelta_of_dvd hd (by decide) ht⟩)
    exact Or.inr (Or.inr ⟨h1, List.mem_filter.mpr ⟨hm, decide_eq_true hd⟩⟩)
  · exact Or.inr (Or.inl ⟨5, by decide, by decide, ht⟩)

end Paper60.SectionSeven
