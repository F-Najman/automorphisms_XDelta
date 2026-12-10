import Paper60.Levels

/-! # Stage ResidualLevelCoverage (parent C09)

Exact residual coverage for Remark 7.3: among the levels of Proposition 7.1(c)
(`Levels.scanX0Levels`), the ones where the combined gonality estimate fails, or which are
exact levels of Proposition 6.9, are exactly the 19 listed residual levels.

All objects are the pinned definitions in `Paper60.Levels`; the endpoint is a kernel evaluation
(`decide +kernel`, no `native_decide`). -/

namespace Paper60.CharacterHeckeWork.ResidualLevelCoverage

open Paper60.Levels

/-- The 19 residual levels of Remark 7.3, in the order produced by the pinned filter. -/
def residualLevels : List ℕ :=
  [504, 510, 540, 570, 600, 630, 720, 840, 567, 640, 756, 784, 800, 900, 972, 1080, 1440, 3072,
    6912]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- **Endpoint.** Exact residual coverage, by kernel evaluation of the pinned lists. -/
theorem result :
    (Paper60.Levels.scanX0Levels.filter
        (fun n => decide (¬Paper60.Levels.combinedGonalityBound n ∨
          n ∈ Paper60.Levels.exactLevels))) =
      [504, 510, 540, 570, 600, 630, 720, 840, 567, 640, 756, 784, 800, 900, 972, 1080, 1440,
        3072, 6912] := by
  decide +kernel

/-- Consistency with the pinned count `Levels.reducedScan_count`. -/
theorem residualLevels_length : residualLevels.length = 19 := rfl

theorem residualLevels_nodup : residualLevels.Nodup := by decide

/-- Membership form of `result`. -/
theorem mem_residual_iff (n : ℕ) :
    n ∈ residualLevels ↔
      n ∈ scanX0Levels ∧ (¬combinedGonalityBound n ∨ n ∈ exactLevels) := by
  rw [residualLevels, ← result]
  simp only [List.mem_filter, decide_eq_true_eq]

/-- Semantic form: a level `n` is residual iff it is a Proposition 7.1(c) level (`500 < n`,
not an index-four level, exact or failing Lemma 7.2(b)'s stronger bound) and either the combined
gonality estimate of Remark 7.3 fails or `n` is an exact level of Proposition 6.9. -/
theorem mem_residual_iff_semantic (n : ℕ) :
    n ∈ residualLevels ↔
      (500 < n ∧ n ∉ indexFourLevels ∧
        (n ∈ exactLevels ∨ 7 * psi n ≤ 1600 * (leastMissingPrime n + 1))) ∧
      (¬combinedGonalityBound n ∨ n ∈ exactLevels) := by
  rw [mem_residual_iff, mem_scanX0Levels_iff]

/-- Coverage: every Proposition 7.1(c) level outside the residual list satisfies the combined
gonality estimate and is not an exact level. -/
theorem combinedGonalityBound_of_not_residual {n : ℕ} (hn : n ∈ scanX0Levels)
    (hr : n ∉ residualLevels) : combinedGonalityBound n ∧ n ∉ exactLevels := by
  rw [mem_residual_iff] at hr
  push Not at hr
  obtain ⟨h1, h2⟩ := hr hn
  exact ⟨h1, h2⟩

/-- The residual levels where the combined gonality estimate fails are exactly the six levels of
`Levels.combinedGonalityBound_exceptions`; the remaining 13 are exact levels. -/
theorem residual_split :
    residualLevels.filter (fun n => decide (¬combinedGonalityBound n)) =
        [510, 540, 570, 600, 630, 840] ∧
      residualLevels.filter (fun n => decide (n ∈ exactLevels)) =
        [504, 540, 600, 720, 567, 640, 756, 784, 800, 900, 972, 1080, 1440, 3072, 6912] := by
  decide +kernel

/-- The least prime not dividing each residual level (in `residualLevels` order). -/
theorem residual_leastMissingPrime :
    residualLevels.map leastMissingPrime =
      [5, 7, 7, 7, 7, 11, 7, 11, 2, 3, 5, 3, 3, 7, 5, 7, 7, 5, 5] := by
  decide +kernel

/-- The (level, ℓ) pairs of the 19 Hecke stages in `scripts/character-hecke-510/stages.json`,
in the order of `ResidualTraceAssembly.requires`. Each stage asserts
`(ℓ+1)^2 < Re tr(T_ℓ^2 | S₂(Γ₀(N)))`. -/
def stageLevelPrimes : List (ℕ × ℕ) :=
  [(510, 7), (630, 11), (840, 11), (720, 7), (1080, 7), (1440, 7), (6912, 7), (640, 3),
    (800, 3), (784, 3), (540, 7), (600, 7), (900, 7), (504, 13), (756, 13), (3072, 5),
    (972, 13), (567, 2), (570, 7)]

/-- The Hecke-stage levels are exactly the residual levels (as a permutation). -/
theorem stageLevels_perm_residual : (stageLevelPrimes.map Prod.fst).Perm residualLevels := by
  decide

/-- Every stage prime is a prime not dividing its level. At 504, 756, 972 (ℓ = 13) and
6912 (ℓ = 7) the stage prime is not the least missing prime recorded in
`residual_leastMissingPrime`. -/
theorem stagePrimes_valid :
    stageLevelPrimes.all (fun p => decide (p.2.Prime ∧ ¬p.2 ∣ p.1)) = true := by
  decide +kernel

/-- Coverage form for the assembly: every residual level carries a Hecke stage with a valid ℓ. -/
theorem residual_has_stage {n : ℕ} (hn : n ∈ residualLevels) :
    ∃ ℓ, (n, ℓ) ∈ stageLevelPrimes ∧ ℓ.Prime ∧ ¬ℓ ∣ n := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (stageLevels_perm_residual.symm.subset hn)
  have h := of_decide_eq_true (List.all_eq_true.mp stagePrimes_valid p hp)
  exact ⟨p.2, hp, h.1, h.2⟩

end Paper60.CharacterHeckeWork.ResidualLevelCoverage
