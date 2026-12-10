import Paper60.CharacterHeckeWork.CM504.Result
import Paper60.CharacterHeckeWork.Hecke567.Result

/-! # Stage CM567 (parent C09): the actual trivial-nebentypus CM bound at level 567

Required endpoint (`scripts/character-hecke-510/stages.json`):
`2 * Module.finrank ℂ (cmSubspace 567 1) + 1 < Analytic.genus (Gamma0 567)`.

**This module does NOT state `result`**: the unconditional endpoint is not proved (see
`HANDOFF.md`). Everything is on the actual objects (`cmSubspace`, `cmSubspaceBy`, `actualSpace`,
`lrEndFamily` = Tau Ceti `heckeTCuspNat` on `S₂(Γ₁(567))`, `heckeGamma0` on `S₂(Γ₀(567))`).

* `genus_567 = 61`, `endpoint_iff` (endpoint ↔ `dim CM ≤ 29`).
* Score: `B(567,1) = 14` (only `D = 3`, local factors `7 · 2`), so `RibetHeckeCount → endpoint`.
* `discSet_567 = {3, 7}`.
* Route A (`CM510.CMRamifiedSquare`) **alone** gives `cmSubspace 567 1 = cmSubspaceBy 567 1 3`
  (no 2-adic input needed at 567, since `2 ∤ 567` and `49 ∤ 567`).
* Route B's support input `CM510.CMSupport` alone gives `cmSubspace 567 1 ≤ CM₃ ⊔ CM₇`, inside
  `ker T₅ ⊓ ker T₁₇` (both inert in `ℚ(√-3)` and `ℚ(√-7)`).
* `CM₃ ≤ actualSpace ⊓ ker T₂ ⊓ ker T₅ ⊓ ker T₁₁ ⊓ ker T₁₇` (unconditional).
* **Γ₀ comparison (proved, reusable for every `N`)**: the restriction `S₂(Γ₀(N)) → S₂(Γ₁(N))`
  lands in `actualSpace N 1` and intertwines `heckeGamma0 N q` with `lrEndFamily N 2 (inr q)`.
  Hence any `W₀ ≤ S₂(Γ₀(N))` meeting `ker (heckeGamma0 N q)` trivially for some inert `q`
  satisfies `dim(actual ⊓ inert kernel) + dim W₀ ≤ dim S₂(Γ₀(N))`.
* **Unconditional pilot at 567**: Hecke567's `±√3`-eigenspaces of `T₂` (dimension `≥ 2` each)
  give `dim(actualSpace 567 1 ⊓ inertKernel) + 4 ≤ dim S₂(Γ₀(567))`.
-/

namespace Paper60.CharacterHeckeWork.CM567

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork Paper60.FullScanSpec
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW)

noncomputable section

/-- The stage endpoint, as a proposition (exact `stages.json` type). -/
abbrev Endpoint : Prop :=
  2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 567 1) + 1 <
    Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 567)

/-! ## 1. Genus and numerical reduction -/

theorem threshold12_567 : threshold12 567 = 720 := by decide +kernel

/-- **`g(X₀(567)) = 61`** for the actual compact analytic curve. -/
theorem genus_567 : Analytic.genus (Gamma0 567) = 61 := by
  have h := Paper60.FullScanWork.Genus69.twelve_genus 567
  rw [threshold12_567] at h
  omega

theorem endpoint_iff :
    Endpoint ↔ Module.finrank ℂ (DimensionBridge.cmSubspace 567 1) ≤ 29 := by
  unfold Endpoint
  rw [genus_567]
  omega

theorem endpoint_of_finrank_le (h : Module.finrank ℂ (DimensionBridge.cmSubspace 567 1) ≤ 29) :
    Endpoint :=
  endpoint_iff.mpr h

/-! ## 2. The score `B(567, 1) = 14` and the Ribet-conditional endpoint -/

/-- `567 ∈ exactLevels`, so the uniform `EpsLocalId.cm_genus_bound_of_even` does not apply; the
score is computed directly below. -/
theorem mem_exactLevels_567 : (567 : ℕ) ∈ Paper60.Levels.exactLevels := by decide

theorem primeFactors_567 : (567 : ℕ).primeFactors = {3, 7} := by decide +kernel

/-- The local product of the scan at level 567 for the trivial code. -/
def prod567 (D : ℕ) : ℤ :=
  ∏ p ∈ ({3, 7} : Finset ℕ), localWeighted p ((567 : ℕ).factorization p) D 0 false

theorem divisors_567_cert :
    ∀ D ∈ (567 : ℕ).divisors, D ≠ 3 →
      (D % 4 = 1 ∨ D % 4 = 2) ∨ prod567 D = 0 ∨ 9 ∣ D := by
  decide +kernel

theorem prod567_three : prod567 3 = 14 := by decide +kernel

/-- **`paperScore 567 0 = 14`** (the trivial code). -/
theorem paperScore_567_zero : paperScore 567 (fun _ => 0) = 14 := by
  classical
  unfold paperScore
  rw [Finset.sum_eq_single_of_mem 3]
  · have h : (∏ p ∈ (567 : ℕ).primeFactors,
        localWeighted p ((567 : ℕ).factorization p) 3 ((fun _ => 0 : ℕ → ℕ) p) false) = 14 := by
      rw [primeFactors_567]; exact prod567_three
    rw [h, CMScore504.classNum_three]
    norm_num
  · simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨by norm_num, by norm_num⟩, CMScore504.fund_three⟩
  · intro D hD hD3
    rw [Finset.mem_filter] at hD
    rcases divisors_567_cert D hD.1 hD3 with h | h | h
    · exact absurd hD.2 (CMScore504.not_fund_of_mod h)
    · have h' : (∏ p ∈ (567 : ℕ).primeFactors,
          localWeighted p ((567 : ℕ).factorization p) D ((fun _ => 0 : ℕ → ℕ) p) false) = 0 := by
        rw [primeFactors_567]; exact h
      rw [h', mul_zero]
    · exact absurd h (CM504.not_nine_dvd_of_fundamental hD.2)

/-- **`B(567, 1) = 14`** (manuscript Prop. 6.3 score), unconditional. -/
theorem B_567_one : DimensionBridge.B 567 1 = 14 := by
  rw [EpsLocalId.DB_B_eq_paperScore, CMScore504.code_one, paperScore_567_zero]

theorem isEvenChar_one : DimensionBridge.IsEvenChar (1 : (ZMod 567)ˣ →* ℂˣ) :=
  MonoidHom.one_apply _

/-- **Conditional (named Ribet hypothesis).** `dim S₂(567,1)^CM ≤ 14`. -/
theorem finrank_cm_le_14_of_ribet (HR : DimensionBridge.RibetHeckeCount) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 567 1) ≤ 14 := by
  have h := EpsLocalId.finrank_cm_le_paperScore HR 567 1 isEvenChar_one
  rw [CMScore504.code_one, paperScore_567_zero] at h
  exact_mod_cast h

/-- **Conditional (named Ribet hypothesis).** The endpoint type. -/
theorem endpoint_of_ribet (HR : DimensionBridge.RibetHeckeCount) : Endpoint :=
  endpoint_of_finrank_le ((finrank_cm_le_14_of_ribet HR).trans (by norm_num))

/-! ## 3. Discriminants at 567 -/

theorem discSet_567 : DimensionBridge.discSet 567 = {3, 7} := by
  have h : (567 : ℕ).divisors.filter (fun D : ℕ ↦ Int.IsFundamentalDiscr (-(D : ℤ))) =
      {3, 7} := by decide +kernel
  rw [← h]
  ext D
  simp [DimensionBridge.mem_discSet]

/-- A fundamental `-D` whose prime factors are all `3` is `-3`. -/
theorem eq_three_of_fundamental {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hp : ∀ p, p.Prime → p ∣ D → p = 3) : D = 3 := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hD.ne_zero (by simp)
  have h3 : D ∣ 3 := by
    refine (Nat.factorization_prime_le_iff_dvd hD0 (by norm_num)).mp fun p hpp ↦ ?_
    by_cases hpD : p ∣ D
    · obtain rfl := hp p hpp hpD
      have h1 : ¬ 2 ≤ D.factorization 3 := fun h ↦
        CM504.not_nine_dvd_of_fundamental hD
          ((Nat.prime_three.pow_dvd_iff_le_factorization hD0).mpr h)
      have h2 : 1 ≤ (3 : ℕ).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpD]
      exact Nat.zero_le _
  rcases (Nat.dvd_prime Nat.prime_three).mp h3 with rfl | rfl
  · exact absurd hD (CMScore504.not_fund_of_mod (by norm_num))
  · rfl

theorem prime_sq_dvd_567 {p : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ 567) : p = 3 := by
  have hp567 : p ∈ (567 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans h, by norm_num⟩
  rw [primeFactors_567] at hp567
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp567
  rcases hp567 with rfl | rfl
  · rfl
  · exact absurd h (by decide)

/-! ## 4. Route A at 567: only `D = 3` -/

/-- **Route A at 567.** A trivial-nebentypus CM newform of level `M ∣ 567` has CM by `ℚ(√-3)`. -/
theorem disc_eq_three_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) {M : ℕ} [NeZero M]
    (g : Newform M 2) (hM : M ∣ 567) (hχ : g.χ = 1) {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hcm : DimensionBridge.HasCMBy g D) : D = 3 :=
  eq_three_of_fundamental hD fun p hp hpD ↦
    prime_sq_dvd_567 hp ((hA M g D hD hχ hcm p hp hpD).trans hM)

/-- **Support at 567 from route A** (the `hsupp` of `CMResidualKernelBound.result` at 567). -/
theorem support_567_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) :
    ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) →
      ∀ x ∈ DimensionBridge.cmIndexBy 567 1 D, D ∣ 567 := by
  rintro D hD ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, hcm⟩
  have hMN : (M : ℕ) ∣ 567 := dvd_of_mul_left_dvd hdM
  rw [disc_eq_three_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm]
  norm_num

theorem cmIndex_567_eq (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmIndex 567 1 = DimensionBridge.cmIndexBy 567 1 3 := by
  ext ⟨⟨⟨M, d⟩, hdM⟩, g⟩
  constructor
  · rintro ⟨hind, D, hD, hcm⟩
    have hMN : (M : ℕ) ∣ 567 := dvd_of_mul_left_dvd hdM
    obtain rfl :=
      disc_eq_three_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm
    exact ⟨hind, hcm⟩
  · rintro ⟨hind, hcm⟩
    exact ⟨hind, 3, CMScore504.fund_three, hcm⟩

/-- **Route A alone**: `S₂(567,1)^CM = S₂(567,1)^{CM by -3}`. -/
theorem cmSubspace_567_eq (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmSubspace 567 1 = DimensionBridge.cmSubspaceBy 567 1 3 := by
  rw [DimensionBridge.cmSubspace, DimensionBridge.cmSubspaceBy, cmIndex_567_eq hA]

/-! ## 5. Inert primes and the inert-kernel containment -/

def q2 : {q : ℕ // q.Prime ∧ Nat.Coprime q 567} := ⟨2, by norm_num, by norm_num⟩
def q5 : {q : ℕ // q.Prime ∧ Nat.Coprime q 567} := ⟨5, by norm_num, by norm_num⟩
def q11 : {q : ℕ // q.Prime ∧ Nat.Coprime q 567} := ⟨11, by norm_num, by norm_num⟩
def q17 : {q : ℕ // q.Prime ∧ Nat.Coprime q 567} := ⟨17, by norm_num, by norm_num⟩

/-- Good primes inert in `ℚ(√-3)`: `2, 5, 11, 17`. -/
def inertQ : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q 567} := {q2, q5, q11, q17}

theorem inertQ_inert : ∀ q ∈ inertQ, kroneckerSym (-((3 : ℕ) : ℤ)) q.val = -1 := by
  intro q hq
  simp only [inertQ, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 2 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 5 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 11 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 17 = -1
    decide +kernel

abbrev S1N := CuspForm ((Gamma1 567).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2

/-- The joint inert kernel at 567 (`T₂, T₅, T₁₁, T₁₇`). -/
abbrev inertKernel : Submodule ℂ S1N :=
  ⨅ q ∈ inertQ, LinearMap.ker (DimensionBridge.lrEndFamily 567 2 (Sum.inr q))

theorem q2_mem : q2 ∈ inertQ := by simp [inertQ]

/-- `CM₃ ⊆ S₂(567,1) ∩ ker T₂ ∩ ker T₅ ∩ ker T₁₁ ∩ ker T₁₇` (unconditional). -/
theorem cmSubspaceBy3_le_kernel :
    DimensionBridge.cmSubspaceBy 567 1 3 ≤ DimensionBridge.actualSpace 567 1 ⊓ inertKernel :=
  CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 567 1 3 inertQ inertQ_inert

theorem cmSubspace_567_le_kernel (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmSubspace 567 1 ≤ DimensionBridge.actualSpace 567 1 ⊓ inertKernel := by
  rw [cmSubspace_567_eq hA]
  exact cmSubspaceBy3_le_kernel

/-- **Endpoint from route A and the inert-kernel rank** (no 2-adic input needed at 567). -/
theorem endpoint_of_local_kernel (hA : CM510.CMRamifiedSquare)
    (hK : Module.finrank ℂ (DimensionBridge.actualSpace 567 1 ⊓ inertKernel :
      Submodule ℂ _) ≤ 29) : Endpoint :=
  endpoint_of_finrank_le ((Submodule.finrank_mono (cmSubspace_567_le_kernel hA)).trans hK)

/-! ### Route B's support input alone: `D ∈ {3, 7}` -/

/-- Good primes inert in both `ℚ(√-3)` and `ℚ(√-7)`: `5, 17`. -/
def inertQ37 : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q 567} := {q5, q17}

theorem inertQ37_inert3 : ∀ q ∈ inertQ37, kroneckerSym (-((3 : ℕ) : ℤ)) q.val = -1 := by
  intro q hq
  exact inertQ_inert q (by
    simp only [inertQ37, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [inertQ])

theorem inertQ37_inert7 : ∀ q ∈ inertQ37, kroneckerSym (-((7 : ℕ) : ℤ)) q.val = -1 := by
  intro q hq
  simp only [inertQ37, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · show kroneckerSym (-((7 : ℕ) : ℤ)) 5 = -1
    decide +kernel
  · show kroneckerSym (-((7 : ℕ) : ℤ)) 17 = -1
    decide +kernel

abbrev inertKernel37 : Submodule ℂ S1N :=
  ⨅ q ∈ inertQ37, LinearMap.ker (DimensionBridge.lrEndFamily 567 2 (Sum.inr q))

theorem disc_mem_of_support (hS : CM510.CMSupport) {M : ℕ} [NeZero M]
    (g : Newform M 2) (hM : M ∣ 567) (hχ : g.χ = 1) {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hcm : DimensionBridge.HasCMBy g D) :
    D = 3 ∨ D = 7 := by
  have hmem : D ∈ DimensionBridge.discSet 567 :=
    DimensionBridge.mem_discSet.mpr ⟨⟨(hS M g D hD hχ hcm).trans hM, by norm_num⟩, hD⟩
  rw [discSet_567] at hmem
  simpa using hmem

theorem cmSubspace_567_le_sup_of_support (hS : CM510.CMSupport) :
    DimensionBridge.cmSubspace 567 1 ≤
      DimensionBridge.cmSubspaceBy 567 1 3 ⊔ DimensionBridge.cmSubspaceBy 567 1 7 := by
  unfold DimensionBridge.cmSubspace DimensionBridge.cmSubspaceBy
  rw [← Submodule.span_union, ← Set.image_union]
  refine Submodule.span_mono (Set.image_mono ?_)
  rintro ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, D, hD, hcm⟩
  have hMN : (M : ℕ) ∣ 567 := dvd_of_mul_left_dvd hdM
  rcases disc_mem_of_support hS g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm with
    rfl | rfl
  · exact Or.inl ⟨hind, hcm⟩
  · exact Or.inr ⟨hind, hcm⟩

/-- **Support input alone**: `S₂(567,1)^CM ⊆ S₂(567,1) ∩ ker T₅ ∩ ker T₁₇`. -/
theorem cmSubspace_567_le_kernel37_of_support (hS : CM510.CMSupport) :
    DimensionBridge.cmSubspace 567 1 ≤ DimensionBridge.actualSpace 567 1 ⊓ inertKernel37 :=
  (cmSubspace_567_le_sup_of_support hS).trans (sup_le
    (CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 567 1 3 inertQ37 inertQ37_inert3)
    (CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 567 1 7 inertQ37 inertQ37_inert7))

theorem endpoint_of_support_kernel37 (hS : CM510.CMSupport)
    (hK : Module.finrank ℂ (DimensionBridge.actualSpace 567 1 ⊓ inertKernel37 :
      Submodule ℂ _) ≤ 29) : Endpoint :=
  endpoint_of_finrank_le
    ((Submodule.finrank_mono (cmSubspace_567_le_kernel37_of_support hS)).trans hK)

end

end Paper60.CharacterHeckeWork.CM567

/-! ## 6. Γ₀ ↔ trivial-character comparison (general `N`, reusable) -/

namespace Paper60.CharacterHeckeWork.CM567.Gamma0Bridge

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW)

noncomputable section

variable (N : ℕ) [NeZero N]

/-- The restriction `S₂(Γ₀(N)) → S₂(Γ₁(N))` lands in the trivial-character space. -/
theorem resH_mem_actualSpace (f : SH (Gamma0 N)) :
    resH (Gamma1_le_Gamma0 N) f ∈ DimensionBridge.actualSpace N 1 :=
  restrict_mem_cuspFormCharSpace_one f

/-- **Hecke comparison**: `lrEndFamily N 2 (inr q) ∘ res = res ∘ heckeGamma0 N q`. -/
theorem lrEnd_resH (q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) (f : SH (Gamma0 N)) :
    haveI : NeZero q.val := ⟨q.2.1.ne_zero⟩
    DimensionBridge.lrEndFamily N 2 (Sum.inr q) (resH (Gamma1_le_Gamma0 N) f) =
      resH (Gamma1_le_Gamma0 N) (heckeGamma0 N q.val f) := by
  have : NeZero q.val := ⟨q.2.1.ne_zero⟩
  exact (resH_heckeH (Gamma1_le_Gamma0 N) le_rfl q.val f).symm

/-- **Γ₀-side complement bound.** If `W₀ ≤ S₂(Γ₀(N))` meets `ker (heckeGamma0 N q)` trivially for
some `q ∈ Q`, then `dim(S₂(N,1) ∩ ⋂_{q∈Q} ker T_q) + dim W₀ ≤ dim S₂(Γ₀(N))`. -/
theorem finrank_kernel_add_le (Q : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q N})
    (q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) (hq : q ∈ Q) (W₀ : Submodule ℂ (SH (Gamma0 N)))
    (hd : haveI : NeZero q.val := ⟨q.2.1.ne_zero⟩
      Disjoint W₀ (LinearMap.ker (heckeGamma0 N q.val))) :
    Module.finrank ℂ (DimensionBridge.actualSpace N 1 ⊓
        ⨅ q ∈ Q, LinearMap.ker (DimensionBridge.lrEndFamily N 2 (Sum.inr q)) : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 N)) := by
  have : NeZero q.val := ⟨q.2.1.ne_zero⟩
  set K := ⨅ q ∈ Q, LinearMap.ker (DimensionBridge.lrEndFamily N 2 (Sum.inr q))
  set W := W₀.map (resH (Gamma1_le_Gamma0 N))
  have hWle : W ≤ DimensionBridge.actualSpace N 1 := by
    rintro _ ⟨f, -, rfl⟩
    exact resH_mem_actualSpace N f
  have hWK : Disjoint W K := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨f, hf, rfl⟩ hK
    have hker : DimensionBridge.lrEndFamily N 2 (Sum.inr q) (resH (Gamma1_le_Gamma0 N) f) = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hK q) hq)
    rw [lrEnd_resH] at hker
    have h0 : heckeGamma0 N q.val f = 0 :=
      resH_injective (Gamma1_le_Gamma0 N) (by rw [hker, map_zero])
    have hf0 : f = 0 := (Submodule.disjoint_def.mp hd) f hf (LinearMap.mem_ker.mpr h0)
    rw [hf0, map_zero]
  have hWfin : Module.finrank ℂ W = Module.finrank ℂ W₀ :=
    (Submodule.equivMapOfInjective _ (resH_injective (Gamma1_le_Gamma0 N)) W₀).finrank_eq.symm
  have hsum := CM504.finrank_add_le_of_disjoint (S := DimensionBridge.actualSpace N 1)
    inf_le_left hWle (hWK.symm.mono_left inf_le_right)
  rw [hWfin, CM510.finrank_actualSpace_one_eq] at hsum
  exact hsum

/-- Two nonzero distinct eigenvalues: their eigenspaces sum to a space meeting `ker T` trivially. -/
theorem disjoint_ker_sup_eigen (p : ℕ) [NeZero p] {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) :
    Disjoint (eigenW N p a ⊔ eigenW N p b) (LinearMap.ker (heckeGamma0 N p)) := by
  rw [Submodule.disjoint_def]
  intro y hy hy0
  obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy
  rw [mem_eigenW] at hy1 hy2
  have hT : a • y1 + b • y2 = 0 := by
    rw [← hy1, ← hy2, ← map_add]; exact LinearMap.mem_ker.mp hy0
  -- apply `T - b` : `a(a-b) y1 = 0`
  have hT2 : heckeGamma0 N p (a • y1 + b • y2) = 0 := by rw [hT, map_zero]
  rw [map_add, map_smul, map_smul, hy1, hy2] at hT2
  have h1 : (a * (a - b)) • y1 = 0 := by
    have : (a * (a - b)) • y1 = a • (a • y1) + b • (b • y2) - b • (a • y1 + b • y2) := by
      simp only [smul_add, smul_smul, mul_sub, sub_smul, mul_comm b a]; abel
    rw [this, hT2, hT, smul_zero, sub_zero]
  have hy1' : y1 = 0 :=
    (smul_eq_zero.mp h1).resolve_left (mul_ne_zero ha (sub_ne_zero.mpr hab))
  rw [hy1', smul_zero, zero_add] at hT
  rw [hy1', (smul_eq_zero.mp hT).resolve_left hb, add_zero]

theorem finrank_sup_eigen (p : ℕ) [NeZero p] {a b : ℂ} (hab : a ≠ b) :
    Module.finrank ℂ (eigenW N p a) + Module.finrank ℂ (eigenW N p b) =
      Module.finrank ℂ (eigenW N p a ⊔ eigenW N p b : Submodule ℂ _) := by
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  have hd : Disjoint (eigenW N p a) (eigenW N p b) := by
    rw [Submodule.disjoint_def]
    intro y h1 h2
    rw [mem_eigenW] at h1 h2
    have : (a - b) • y = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]

end

end Paper60.CharacterHeckeWork.CM567.Gamma0Bridge

/-! ## 7. The unconditional pilot at 567 and the complement route -/

namespace Paper60.CharacterHeckeWork.CM567

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW)

noncomputable section

/-- Hecke567's `T₂`-eigenvalues `±√3` on `S₂(Γ₀(567))`. -/
abbrev sPlus : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
abbrev sMinus : ℂ := ((-Real.sqrt 3 : ℝ) : ℂ)

theorem sPlus_ne_zero : sPlus ≠ 0 := by
  simp only [sPlus, ne_eq, Complex.ofReal_eq_zero]; positivity

theorem sMinus_ne_zero : sMinus ≠ 0 := by
  simp only [sMinus, ne_eq, Complex.ofReal_eq_zero, neg_eq_zero]; positivity

theorem sPlus_ne_sMinus : sPlus ≠ sMinus := by
  intro h
  have h' := Complex.ofReal_injective h
  have : 0 < Real.sqrt 3 := by positivity
  linarith

/-- The certified pilot complement: `E₊ ⊕ E₋ ≤ S₂(Γ₀(567))`, the `±√3`-eigenspaces of `T₂`. -/
abbrev pilotW : Submodule ℂ (SH (Gamma0 567)) := eigenW 567 2 sPlus ⊔ eigenW 567 2 sMinus

theorem four_le_finrank_pilotW : 4 ≤ Module.finrank ℂ pilotW := by
  rw [← Gamma0Bridge.finrank_sup_eigen 567 2 sPlus_ne_sMinus]
  have h1 : 2 ≤ Module.finrank ℂ (eigenW 567 2 sPlus) := Hecke567.two_le_finrank_eigen567_pos
  have h2 : 2 ≤ Module.finrank ℂ (eigenW 567 2 sMinus) := Hecke567.two_le_finrank_eigen567_neg
  omega

theorem pilotW_disjoint_ker :
    Disjoint pilotW (LinearMap.ker (heckeGamma0 567 2)) :=
  Gamma0Bridge.disjoint_ker_sup_eigen 567 2 sPlus_ne_zero sMinus_ne_zero sPlus_ne_sMinus

/-- **Unconditional pilot certificate on actual forms at 567**:
`dim(S₂(567,1) ∩ ker T₂ ∩ ker T₅ ∩ ker T₁₁ ∩ ker T₁₇) + 4 ≤ dim S₂(Γ₀(567))`. -/
theorem pilot_kernel_add_four_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 567 1 ⊓ inertKernel : Submodule ℂ _) + 4 ≤
      Module.finrank ℂ (SH (Gamma0 567)) :=
  le_trans (Nat.add_le_add_left four_le_finrank_pilotW _)
    (Gamma0Bridge.finrank_kernel_add_le 567 inertQ q2 q2_mem pilotW pilotW_disjoint_ker)

/-- With `dim S₂(Γ₀(567)) ≤ g = 61`, the pilot gives `dim(inert kernel) ≤ 57` (need `≤ 29`). -/
theorem kernel_le_57_of_dim (hdim : CM504.CuspDimLeGenus 567) :
    Module.finrank ℂ (DimensionBridge.actualSpace 567 1 ⊓ inertKernel : Submodule ℂ _) ≤ 57 := by
  have h := pilot_kernel_add_four_le
  have h61 : Module.finrank ℂ (SH (Gamma0 567)) ≤ 61 := genus_567 ▸ hdim
  omega

/-- **Complement route.** `dim S₂(Γ₀(567)) ≤ 61` plus `32` dimensions of `S₂(Γ₀(567))` meeting
`ker T_q` trivially (some `q ∈ {2,5,11,17}`) bound the inert kernel by `29`. -/
theorem kernel_le_29_of_complement (hdim : CM504.CuspDimLeGenus 567)
    (q : {q : ℕ // q.Prime ∧ Nat.Coprime q 567}) (hq : q ∈ inertQ)
    (W₀ : Submodule ℂ (SH (Gamma0 567)))
    (hd : haveI : NeZero q.val := ⟨q.2.1.ne_zero⟩
      Disjoint W₀ (LinearMap.ker (heckeGamma0 567 q.val)))
    (h32 : 32 ≤ Module.finrank ℂ W₀) :
    Module.finrank ℂ (DimensionBridge.actualSpace 567 1 ⊓ inertKernel : Submodule ℂ _) ≤ 29 := by
  have h : Module.finrank ℂ (DimensionBridge.actualSpace 567 1 ⊓ inertKernel : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 567)) :=
    Gamma0Bridge.finrank_kernel_add_le 567 inertQ q hq W₀ hd
  have h61 : Module.finrank ℂ (SH (Gamma0 567)) ≤ 61 := genus_567 ▸ hdim
  omega

/-- **Endpoint from the named inputs of the complement route** (route A, dimension ≤ genus,
32-dimensional `T_q`-nondegenerate subspace of `S₂(Γ₀(567))`). -/
theorem endpoint_of_local_dim_complement (hA : CM510.CMRamifiedSquare)
    (hdim : CM504.CuspDimLeGenus 567)
    (q : {q : ℕ // q.Prime ∧ Nat.Coprime q 567}) (hq : q ∈ inertQ)
    (W₀ : Submodule ℂ (SH (Gamma0 567)))
    (hd : haveI : NeZero q.val := ⟨q.2.1.ne_zero⟩
      Disjoint W₀ (LinearMap.ker (heckeGamma0 567 q.val)))
    (h32 : 32 ≤ Module.finrank ℂ W₀) : Endpoint :=
  endpoint_of_local_kernel hA (kernel_le_29_of_complement hdim q hq W₀ hd h32)

/-- Variant: the pilot plus a further `28`-dimensional `T₂`-nondegenerate subspace independent
of it. -/
theorem endpoint_of_pilot_extension (hA : CM510.CMRamifiedSquare)
    (hdim : CM504.CuspDimLeGenus 567) (W₁ : Submodule ℂ (SH (Gamma0 567)))
    (hd : Disjoint (pilotW ⊔ W₁) (LinearMap.ker (heckeGamma0 567 2)))
    (h32 : 32 ≤ Module.finrank ℂ (pilotW ⊔ W₁ : Submodule ℂ _)) : Endpoint :=
  endpoint_of_local_dim_complement hA hdim q2 q2_mem (pilotW ⊔ W₁) hd h32

end

end Paper60.CharacterHeckeWork.CM567
