import SectionSeven
import SectionEightEisenResults
import CheckDeltaMargin
import SectionScanOrdinary
import CheckScanInertTransfer
import CheckScanCriterion
import CheckIntersectionLevels
import CheckRealTwistCM
import CheckFourierForget
import CheckSquarefreeGonality

/-! # From the numerical estimates of §7 to modularity

The strict trace branch uses the finite-intersection theorem. The imported
subgroup estimates cover all 31 levels left by the preliminary sieve,
so every signed subgroup is covered above 200 in both models. Section 8
reduces the remaining exclusion to 90 specified subgroups.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.Hecke Paper60.GonalityBridge Paper60.Levels Paper60.SectionSeven
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
local notation "H₀" => (⊤ : Subgroup (ZMod N)ˣ)
local notation "Γ₀" => gammaDelta N H₀
local notation "Fa₀" => xHFunctionFieldBar N H₀

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem small_tail :
    ((List.range' 439 62).filter fun n => decide (¬ pointCountBound n 1)) =
      [444, 450, 480] := by decide +kernel

omit [NeZero N] in
/-- Only two squarefree levels in this range fail the point-count test. -/
theorem squarefreeTop_pointCount_above438 (hN : Squarefree N) (hn : 438 < N)
    (h510 : N ≠ 510) (h570 : N ≠ 570) : pointCountBound N 1 := by
  have h4 : ¬ 4 ∣ N := Nat.squarefree_iff_prime_squarefree.mp hN 2 (by decide)
  have h9 : ¬ 9 ∣ N := Nat.squarefree_iff_prime_squarefree.mp hN 3 (by decide)
  have h25 : ¬ 25 ∣ N := Nat.squarefree_iff_prime_squarefree.mp hN 5 (by decide)
  by_contra hb
  by_cases hn' : 500 < N
  · have hm := (largeLevelExceptions_iff hn').mp hb
    simp [largeTraceLevels] at hm
    omega
  have hm : N ∈ (List.range' 439 62).filter (fun n => decide (¬ pointCountBound n 1)) :=
    List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, decide_eq_true hb⟩
  rw [small_tail] at hm
  simp at hm
  omega

/-- The point count alone gives the strict gonality bound needed in §5. -/
theorem squarefreeTop_modular_of_pointCount (hN : Squarefree N) (hpt : pointCountBound N 1)
    (ι : ℚbar →ₐ[ℚ] ℂ) :
    (∀ u : Analytic.Aut Γ₀, Analytic.IsModular u) ∧
    (∀ a : Fa₀ ≃ₐ[ℚbar] Fa₀, IsFourierModular N H₀ ι a) := by
  have hgon := strict_gammaDelta_of_pointCount (N := N) ⊤ (Subgroup.mem_top _) (by simpa using hpt)
  obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne N)
  let : Fact (leastMissingPrime N).Prime := ⟨hp⟩
  exact ⟨squarefreeTop_modular_of_gonality N _ hN hg hgon,
    squarefreeTop_fourier_modular_of_gonality N _ hN hg hgon ι⟩

/-- Unconditional exclusion on the compact curve and arithmetic Fourier
field. The two excluded levels are exceptions to the estimate only. -/
theorem squarefreeTop_modular_above438 (hN : Squarefree N) (hn : 438 < N)
    (h510 : N ≠ 510) (h570 : N ≠ 570) (ι : ℚbar →ₐ[ℚ] ℂ) :
    (∀ u : Analytic.Aut Γ₀, Analytic.IsModular u) ∧
    (∀ a : Fa₀ ≃ₐ[ℚbar] Fa₀, IsFourierModular N H₀ ι a) :=
  squarefreeTop_modular_of_pointCount hN (squarefreeTop_pointCount_above438 hN hn h510 h570) ι

/-- All smaller squarefree levels in the range of §§7–8 passing the same test. -/
def squarefreeTopSmall : List ℕ :=
  [231, 255, 273, 285, 286, 290, 291, 303, 305, 309, 310, 321, 322, 326, 327, 329,
   334, 335, 339, 341, 345, 346, 355, 357, 358, 362, 365, 367, 370, 371, 373, 374,
   377, 379, 381, 382, 383, 385, 386, 389, 391, 393, 394, 395, 397, 398, 399, 401,
   403, 406, 407, 409, 410, 411, 413, 415, 417, 418, 419, 421, 422, 427, 429, 430,
   431, 433, 434, 435, 437]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem squarefreeTopSmall_exact :
    (List.range' 13 426).filter (fun n => decide (pointCountBound n 1 ∧ Squarefree n)) =
      squarefreeTopSmall ∧ squarefreeTopSmall.length = 69 ∧ squarefreeTopSmall.Nodup := by
  decide +kernel

theorem squarefreeTop_modular_small (hm : N ∈ squarefreeTopSmall) (ι : ℚbar →ₐ[ℚ] ℂ) :
    (∀ u : Analytic.Aut Γ₀, Analytic.IsModular u) ∧
    (∀ a : Fa₀ ≃ₐ[ℚbar] Fa₀, IsFourierModular N H₀ ι a) := by
  rw [← squarefreeTopSmall_exact.1] at hm
  obtain ⟨hpt, hN⟩ := of_decide_eq_true (List.mem_filter.mp hm).2
  exact squarefreeTop_modular_of_pointCount hN hpt ι

local notation "Fa" => xHFunctionFieldBar N Δ

/-- At squarefree X₀ every level above 200 is covered. -/
theorem squarefreeTop_modular_above200 (hN : Squarefree N) (hn : 200 < N)
    (ι : ℚbar →ₐ[ℚ] ℂ) :
    ∀ a : Fa₀ ≃ₐ[ℚbar] Fa₀, IsFourierModular N H₀ ι a := by
  obtain ⟨hb, ℓ, hℓ, hg, halt⟩ := squarefree_X0_numerical_complete hn hN
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have he : Analytic.genus Γ₀ = Analytic.genus (CongruenceSubgroup.Gamma0 N) := by
    congr 1
    exact gammaDelta_top_eq N
  exact modular_of_numerical_alternative H₀ (Subgroup.mem_top _) ι
    (squarefreeTop_twistBound_zero hN) (by omega) ℓ hg halt
    (fun _ => strictTraceIntersection H₀ (Subgroup.mem_top _) ι)

/-- The squarefree X₀ conclusion on the compact analytic curve. -/
theorem squarefreeTop_analytic_modular_above200 (hN : Squarefree N) (hn : 200 < N) :
    ∀ u : Analytic.Aut Γ₀, Analytic.IsModular u := by
  obtain ⟨hb, _⟩ := squarefree_X0_numerical_complete hn hN
  have he : Analytic.genus Γ₀ = Analytic.genus (CongruenceSubgroup.Gamma0 N) := by
    congr 1
    exact gammaDelta_top_eq N
  exact (fourier_all_modular_iff N H₀ IsAlgClosed.lift (by omega)).mp
    (squarefreeTop_modular_above200 hN hn IsAlgClosed.lift)

/-- The arithmetic criterion above 200 outside the finite CM scan.
The intersection formula enters only in the strict trace case. -/
theorem modular_above200 (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N)
    (hex : N ∉ exactLevels) (ι : ℚbar →ₐ[ℚ] ℂ) :
    ∀ a : Fa ≃ₐ[ℚbar] Fa, IsFourierModular N Δ ι a := by
  obtain ⟨ℓ, hℓ, hg, halt⟩ := sectionSeven_complete Δ hs hn
  let : Fact ℓ.Prime := ⟨hℓ⟩
  exact modular_of_numerical_alternative Δ hs ι (packetCMUpperBound Δ)
    (Ribet.sectionSeven N hn hex Δ hs) ℓ hg halt (fun _ => strictTraceIntersection Δ hs ι)

/-- The point count alone now suffices outside the finite CM scan. -/
theorem modular_above200_of_pointCount (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N)
    (hex : N ∉ exactLevels) (ι : ℚbar →ₐ[ℚ] ℂ) (hpt : pointCountBound N Δ.index) :
    ∀ a : Fa ≃ₐ[ℚbar] Fa, IsFourierModular N Δ ι a := by
  obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne N)
  let : Fact (leastMissingPrime N).Prime := ⟨hp⟩
  have hgon := strict_gammaDelta_of_pointCount Δ hs hpt
  exact modular_of_numerical_alternative Δ hs ι (packetCMUpperBound Δ)
    (Ribet.sectionSeven N hn hex Δ hs) _ hg (.inl hgon) (fun h => (h hgon).elim)

theorem xOne_modular_above200 (hn : 200 < N) (hex : N ∉ exactLevels)
    (ι : ℚbar →ₐ[ℚ] ℂ) :
    ∀ a : xHFunctionFieldBar N (NormalizerLean.pmOne N) ≃ₐ[ℚbar]
      xHFunctionFieldBar N (NormalizerLean.pmOne N),
        IsFourierModular N (NormalizerLean.pmOne N) ι a :=
  modular_above200_of_pointCount _ (Subgroup.mem_zpowers _) hn hex ι
    (x1PointCount_above_60 (by omega))

/-- Both realizations, including the strict trace cases. -/
theorem modular_above200_both (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hn : 200 < N) (hex : N ∉ exactLevels) (ι : ℚbar →ₐ[ℚ] ℂ) :
    (∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u) ∧
      (∀ a : Fa ≃ₐ[ℚbar] Fa, IsFourierModular N Δ ι a) := by
  have hf := modular_above200 Δ hs hn hex ι
  have hg := Ribet.sectionSeven N hn hex Δ hs
  exact ⟨(fourier_all_modular_iff N Δ ι (by omega)).mp hf, hf⟩

theorem xOne_analytic_modular_above200 (hn : 200 < N) (hex : N ∉ exactLevels) :
    ∀ u : Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N)), Analytic.IsModular u := by
  exact (modular_above200_both _ (Subgroup.mem_zpowers _) hn hex IsAlgClosed.lift).1

/-- All signed intermediate curves above the largest level in the CM scan. -/
theorem modular_above6912 (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hn : 6912 < N) (ι : ℚbar →ₐ[ℚ] ℂ) :
    (∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u) ∧
      (∀ a : Fa ≃ₐ[ℚbar] Fa, IsFourierModular N Δ ι a) := by
  have hex : N ∉ exactLevels := by
    intro hm
    have hc : exactLevels.all (fun n => decide (n ≤ 6912)) = true := by decide
    exact hn.not_ge (of_decide_eq_true (List.all_eq_true.mp hc _ hm))
  exact modular_above200_both Δ hs (by omega) hex ι

/-- The non-top pairs left by the point-count test above 200, away from
the finite CM list. Membership says nothing about exceptional automorphisms. -/
def intermediatePointCountFailures : List (ℕ × ℕ) :=
  [(204, 2), (210, 2), (210, 3), (210, 4), (210, 5), (210, 6), (222, 2),
    (270, 2), (420, 2), (420, 3), (630, 2)]

private theorem intermediatePointCountFailures_checked :
    (intermediatePointCountFailures.all fun p => decide
      (¬ pointCountBound p.1 p.2)) = true := by decide +kernel

omit [NeZero N] in
/-- Exact reduction at every index at least two, with no upper bound on the level. -/
theorem mem_intermediatePointCountFailures_iff {i : ℕ} (hn : 200 < N)
    (hex : N ∉ exactLevels) (hi : 2 ≤ i) :
    (N, i) ∈ intermediatePointCountFailures ↔ ¬ pointCountBound N i := by
  constructor
  · intro hm
    exact of_decide_eq_true
      (List.all_eq_true.mp intermediatePointCountFailures_checked (N, i) hm)
  intro h
  by_cases hn' : 500 < N
  · rcases (largeLevelPairs_iff hn' (by omega : 1 ≤ i)).mp h with h1 | ⟨rfl, rfl⟩
    · omega
    · decide
  have sm : N = 204 ∨ N = 210 ∨ N = 222 ∨ N = 270 ∨ N = 420 := by
    rcases smallLevels_reduction hn (by omega) (by decide : 1 ≤ 2) with hp | hm | hm
    · exact (h (pointCountBound_mono hi hp)).elim
    · have h315 : N ≠ 315 := by
        rintro rfl
        exact h (pointCountBound_mono hi (by decide +kernel))
      have := hm.1
      omega
    · have ht : N ∈ smallLevelExceptionsIndexTwo := by
        simpa [smallLevelExceptions] using hm
      simp only [smallLevelExceptionsIndexTwo, List.mem_cons, List.not_mem_nil, or_false] at ht
      have h216 : N ≠ 216 := fun h => hex (h ▸ (by decide : 216 ∈ exactLevels))
      have h240 : N ≠ 240 := fun h => hex (h ▸ (by decide : 240 ∈ exactLevels))
      have h300 : N ≠ 300 := fun h => hex (h ▸ (by decide : 300 ∈ exactLevels))
      omega
  rcases sm with rfl | rfl | rfl | rfl | rfl
  · have : i < 3 := Nat.lt_of_not_ge fun he =>
      h (pointCountBound_mono he (by decide +kernel))
    interval_cases i
    decide
  · have : i < 7 := Nat.lt_of_not_ge fun he =>
      h (pointCountBound_mono he (by decide +kernel))
    interval_cases i <;> decide
  · have : i < 3 := Nat.lt_of_not_ge fun he =>
      h (pointCountBound_mono he (by decide +kernel))
    interval_cases i
    decide
  · have : i < 3 := Nat.lt_of_not_ge fun he =>
      h (pointCountBound_mono he (by decide +kernel))
    interval_cases i
    decide
  · have : i < 4 := Nat.lt_of_not_ge fun he =>
      h (pointCountBound_mono he (by decide +kernel))
    interval_cases i <;> decide

/-- All intermediate groups outside the finite CM scan. -/
theorem modular_intermediate_above200 (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hn : 200 < N) (hex : N ∉ exactLevels) (ι : ℚbar →ₐ[ℚ] ℂ) :
    (∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u) ∧
      (∀ a : Fa ≃ₐ[ℚbar] Fa, IsFourierModular N Δ ι a) :=
  modular_above200_both Δ hs hn hex ι

/-- All eleven intermediate point-count failures lie outside the CM list. -/
theorem modular_of_intermediatePointCountFailure (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (h : (N, Δ.index) ∈ intermediatePointCountFailures) (ι : ℚbar →ₐ[ℚ] ℂ) :
    (∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u) ∧
      (∀ a : Fa ≃ₐ[ℚbar] Fa, IsFourierModular N Δ ι a) := by
  have hlist : intermediatePointCountFailures.all
      (fun p => decide (200 < p.1 ∧ p.1 ∉ exactLevels)) = true := by decide
  obtain ⟨hn, hex⟩ := of_decide_eq_true (List.all_eq_true.mp hlist _ h)
  exact modular_above200_both Δ hs hn hex ι

/-- Every automorphism of the ordinary quotient is modular for N > 200,
both on the compact curve and in the arithmetic Fourier realization. -/
theorem xZero_modular_above200 (hn : 200 < N) : Scan.both N H₀ := by
  by_cases hm : N ∈ exactLevels
  · exact Scan.ordinary_exceptional_both hn hm
  · exact ⟨(modular_above200_both H₀ (Subgroup.mem_top _) hn hm IsAlgClosed.lift).1,
      modular_above200 H₀ (Subgroup.mem_top _) hn hm⟩

/-- The preliminary sieve left these 31 levels. All are covered by `modular_above200_all`. -/
def remainingIntermediate : List ℕ :=
  exactLevels.filter fun n => n ∉ [243, 256, 512, 1024] ∧ n ∉ Scan.additionalLevels

theorem remainingIntermediate_spec :
    remainingIntermediate.Nodup ∧ remainingIntermediate.length = 31 ∧
      (remainingIntermediate.all fun n => decide (n ≤ 1440)) = true := by decide +kernel

/-- Simultaneous exclusion, with no restriction on the ordinary quotient. -/
theorem modular_above200_except_intermediate (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hn : 200 < N) (h : N ∉ remainingIntermediate ∨ Δ = ⊤) : Scan.both N Δ := by
  rcases h with h | rfl
  · by_cases hm : N ∈ exactLevels
    · by_cases hp : N ∈ [243, 256, 512, 1024]
      · exact Scan.primePower_both Δ hs (by simpa using hp)
      have ha : N ∈ Scan.additionalLevels := by
        by_contra he
        exact h (List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hp, he⟩⟩)
      obtain ⟨ℓ, fs, hℓ, hg, hi, ht⟩ := Scan.additional_witness ha
      let : Fact ℓ.Prime := ⟨hℓ⟩
      exact Scan.all_inert_both Δ hs hn ℓ hg hi ht
    · exact ⟨(modular_above200_both Δ hs hn hm IsAlgClosed.lift).1,
        modular_above200 Δ hs hn hm⟩
  · exact xZero_modular_above200 hn

/-- No character or level exceptions remain above 1440. -/
theorem modular_above1440 (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 1440 < N) : Scan.both N Δ := by
  refine modular_above200_except_intermediate Δ hs (by omega) (.inl fun h => ?_)
  exact hn.not_ge (of_decide_eq_true (List.all_eq_true.mp remainingIntermediate_spec.2.2 _ h))

#print axioms Paper60.OggPort.Scan.bounds_1080
#print axioms Paper60.OggPort.Scan.bounds_1440
#print axioms Paper60.OggPort.Scan.partition_checked
#print axioms Paper60.OggPort.Scan.perDelta_scores
#print axioms Paper60.OggPort.Scan.cm_units
#print axioms Paper60.OggPort.Scan.common_witness
#print axioms Paper60.OggPort.Scan.further_witness
#print axioms Paper60.OggPort.Scan.proposition71
#print axioms Paper60.OggPort.Scan.both_of_full
#print axioms Paper60.OggPort.modular_above200_all
#print axioms Paper60.OggPort.analytic_order_above200
#print axioms Paper60.OggPort.fourier_order_above200
#print axioms Paper60.OggPort.theorem11_iff_small
#print axioms Paper60.OggPort.theorem11_iff_residual
#print axioms Paper60.OggPort.Scan.small_test_count
#print axioms Paper60.OggPort.Scan.small_positive_count
#print axioms Paper60.OggPort.Scan.residual_count_le
#print axioms Paper60.OggPort.Scan.small_point_cm
#print axioms Paper60.OggPort.Scan.base_full_count
#print axioms Paper60.OggPort.Scan.trace_accounting
#print axioms Paper60.OggPort.Scan.full_quota
#print axioms Paper60.OggPort.Scan.small_full_count
#print axioms Paper60.OggPort.Scan.small_both_count
#print axioms Paper60.OggPort.Scan.remaining_count_le
#print axioms Paper60.OggPort.Scan.leftLevels_spec
#print axioms Paper60.OggPort.Scan.residual_mem
#print axioms Paper60.OggPort.theorem11_iff_remaining
#print axioms Paper60.OggPort.Scan.remainingPairs_eq
#print axioms Paper60.OggPort.Scan.remainingPairs_spec
#print axioms Paper60.OggPort.Scan.eligible_remaining
#print axioms Paper60.OggPort.Scan.residual_listed
#print axioms Paper60.OggPort.theorem11_iff_list
#print axioms Paper60.OggPort.Scan.cm_96_of_type
#print axioms Paper60.OggPort.Scan.cm_192_of_type
#print axioms Paper60.OggPort.Scan.withCM_spec
#print axioms Paper60.OggPort.Scan.cm_remaining
#print axioms Paper60.OggPort.Scan.traceJobs_spec
#print axioms Paper60.OggPort.Scan.partition_remaining
#print axioms Paper60.OggPort.Scan.trace_cm
#print axioms Paper60.OggPort.Scan.both_of_trace_job
#print axioms Paper60.OggPort.Scan.both_of_difference_job
#print axioms Paper60.OggPort.theorem11_iff_other_of_scans
#print axioms Paper60.OggPort.Scan.family_witness
#print axioms Paper60.OggPort.Scan.jobs_spec
#print axioms Paper60.OggPort.Scan.pending_spec
#print axioms Paper60.OggPort.Scan.full_at_family
#print axioms Paper60.OggPort.Scan.solved_at_requested_prime
#print axioms Paper60.OggPort.Scan.family_modular
#print axioms Paper60.OggPort.Scan.family_full_count
#print axioms Paper60.OggPort.Scan.family_both_count
#print axioms Paper60.OggPort.Scan.family_residual_le
#print axioms Paper60.OggPort.Scan.residual_pending
#print axioms Paper60.OggPort.Scan.fullTrace_antitone
#print axioms Paper60.OggPort.Scan.maximal_spec
#print axioms Paper60.OggPort.Scan.fullTrace_of_dvd
#print axioms Paper60.OggPort.Scan.basic_spec
#print axioms Paper60.OggPort.Scan.maximal_of_basic
#print axioms Paper60.OggPort.theorem11_iff_pending
#print axioms Paper60.OggPort.pendingTraces_iff_basic
#print axioms Paper60.OggPort.theorem11_iff_other_of_basic
#print axioms Paper60.OggPort.Scan.Eta.certificate
#print axioms Paper60.OggPort.Scan.Eta.Level45.lower
#print axioms Paper60.OggPort.Scan.Eta.Level56.lower
#print axioms Paper60.OggPort.Scan.Eta.Level80A.lower
#print axioms Paper60.OggPort.Scan.Eta.Level80B.lower
#print axioms Paper60.OggPort.Scan.eta_partition
#print axioms Paper60.OggPort.Scan.eta_both
#print axioms Paper60.OggPort.Scan.basic_iff_open
#print axioms Paper60.OggPort.Scan.listed_of_not_both
#print axioms Paper60.OggPort.Scan.eta_both_count
#print axioms Paper60.OggPort.theorem11_iff_open
#print axioms Paper60.OggPort.theorem11_iff_other_after_eta
#print axioms Paper60.OggPort.Scan.order_partition
#print axioms Paper60.OggPort.Scan.knownOrder_sound
#print axioms Paper60.OggPort.Scan.both_count_after_orders
#print axioms Paper60.OggPort.theorem11_iff_after_orders
#print axioms Paper60.OggPort.theorem11_iff_remaining_orders
#print axioms Paper60.OggPort.Scan.Eisen.series_coeff
#print axioms Paper60.OggPort.Scan.Eisen.constant_nonunit
#print axioms Paper60.OggPort.Scan.Eisen.UnitRow.constant_unit
#print axioms Paper60.OggPort.Scan.Eisen.UnitRow.quad_cusp
#print axioms Paper60.OggPort.Scan.Eisen.UnitRow.periods_pending
#print axioms Paper60.OggPort.Scan.Eisen.invariant_cycle
#print axioms Paper60.OggPort.Scan.Eisen.quad_cusp
#print axioms Paper60.OggPort.Scan.Eisen.coeff_diamond
#print axioms Paper60.OggPort.Scan.Eisen.matrix_trace_bound
#print axioms Paper60.OggPort.Scan.Eisen.dimension
#print axioms Paper60.OggPort.Scan.Eisen.matrix_trace_exact
#print axioms Paper60.OggPort.Scan.Eisen.Level81H18.rank
#print axioms Paper60.OggPort.Scan.Eisen.Level81H18.trace81_eq
#print axioms Paper60.OggPort.Scan.Eisen.certificate
#print axioms Paper60.OggPort.Scan.Eisen.Level37H18.combined
#print axioms Paper60.OggPort.Scan.eisen_partition
#print axioms Paper60.OggPort.Scan.exceptional_and_eisen_count
#print axioms Paper60.OggPort.Scan.eisen_trace
#print axioms Paper60.OggPort.Scan.eisen_both
#print axioms Paper60.OggPort.Scan.open_iff_residual
#print axioms Paper60.OggPort.Scan.both_count_after_traces
#print axioms Paper60.OggPort.Scan.both_count_after_eisen
#print axioms Paper60.OggPort.theorem11_iff_after_eisen
#print axioms Paper60.OggPort.theorem11_iff_residual_orders
#print axioms Paper60.SectionEight.section8_checked_count
#print axioms Paper60.OggPort.modular_above1440
#print axioms Paper60.OggPort.xZero_modular_above200
#print axioms Paper60.OggPort.remainingIntermediate_spec
#print axioms Paper60.OggPort.modular_above200_except_intermediate
#print axioms Paper60.OggPort.Scan.proposition71c
#print axioms Paper60.OggPort.Scan.above200_of_perDelta
#print axioms Paper60.OggPort.Scan.small_modularity_count
#print axioms Paper60.OggPort.Scan.modular_of_scan
#print axioms Paper60.OggPort.modular_of_intermediatePointCountFailure
#print axioms Paper60.OggPort.squarefreeTop_analytic_modular_above200
#print axioms Paper60.OggPort.mem_intermediatePointCountFailures_iff
#print axioms Paper60.OggPort.modular_intermediate_above200
#print axioms Paper60.OggPort.modular_above6912
#print axioms Paper60.OggPort.modular_above200_both
#print axioms Paper60.OggPort.xOne_analytic_modular_above200
#print axioms Paper60.OggPort.squarefreeTop_pointCount_above438
#print axioms Paper60.OggPort.squarefreeTop_modular_of_pointCount
#print axioms Paper60.OggPort.squarefreeTopSmall_exact
#print axioms Paper60.OggPort.squarefreeTop_modular_small
#print axioms Paper60.OggPort.squarefreeTop_modular_above438
#print axioms Paper60.OggPort.squarefreeTop_modular_above200
#print axioms Paper60.OggPort.modular_above200
#print axioms Paper60.OggPort.modular_above200_of_pointCount
#print axioms Paper60.OggPort.xOne_modular_above200

end
end Paper60.OggPort
