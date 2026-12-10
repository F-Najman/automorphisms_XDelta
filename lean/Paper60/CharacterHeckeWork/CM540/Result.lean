import Paper60.CharacterHeckeWork.CM567.Result
import Paper60.CharacterHeckeWork.Hecke540.Result
import Paper60.CharacterHeckeWork.CMResidualKernelBound.Result
import Paper60.CharacterHeckeWork.CM540.Source15

/-! # Stage CM540 (parent C09): the actual trivial-nebentypus CM bound at level 540

Required endpoint (`scripts/character-hecke-510/stages.json`):
`2 * Module.finrank ℂ (cmSubspace 540 1) + 1 < Analytic.genus (Gamma0 540)`.

**This module does NOT state `result`**: the unconditional endpoint is not proved (see
`HANDOFF.md`). Everything is on the actual objects (`cmSubspace`, `cmSubspaceBy`, `actualSpace`,
`lrEndFamily` = Tau Ceti `heckeTCuspNat` on `S₂(Γ₁(540))`, `heckeGamma0` on `S₂(Γ₀(540))`).

* `genus_540 = 91`; `endpoint_iff` (endpoint ↔ `dim CM ≤ 44`).
* Score `B(540,1) = 40` (only `D = 3`), so `RibetHeckeCount → endpoint` (`81 < 91`).
* `discSet_540 = {3, 4, 15, 20}`; `11` is inert in all four fields.
* Support (`hsupp`, the CMResidualSupport statement at 540, or `CM510.CMSupport`) gives
  `cmSubspace 540 1 ≤ actualSpace 540 1 ⊓ ker T₁₁`.
* Route A + 2-adic input gives `cmSubspace 540 1 = cmSubspaceBy 540 1 3`
  (route A alone only gives `D ∈ {3,4,8,24}`).
* **Unconditional pilots on actual forms** (via `CM567.Gamma0Bridge`):
  - `dim(S₂(540,1) ∩ ker T₁₁) + 9 ≤ dim S₂(Γ₀(540))` (nine images of `15a = η(τ)η(3τ)η(5τ)η(15τ)`,
    `a₁₁ = -4`, new source `Source15`);
  - `dim(S₂(540,1) ∩ ker T₁₁ ∩ ker T₁₇ ∩ ker T₂₃ ∩ ker T₂₉) + 13 ≤ dim S₂(Γ₀(540))`
    (`15a`: `a₁₇ = 2`, 9 images; `20a`: `a₁₇ = -6`, 4 images);
  - `dim(S₂(540,1) ∩ ker T₇) + 8 ≤ dim S₂(Γ₀(540))` (Hecke540's eigenspaces).
-/

namespace Paper60.CharacterHeckeWork.CM540

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork Paper60.FullScanSpec
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW card_le_finrank_eigen)

noncomputable section

/-- The stage endpoint, as a proposition (exact `stages.json` type). -/
abbrev Endpoint : Prop :=
  2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 540 1) + 1 <
    Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 540)

/-! ## 1. Genus and numerical reduction -/

theorem threshold12_540 : threshold12 540 = 1080 := by decide +kernel

/-- **`g(X₀(540)) = 91`** for the actual compact analytic curve. -/
theorem genus_540 : Analytic.genus (Gamma0 540) = 91 := by
  have h := Paper60.FullScanWork.Genus69.twelve_genus 540
  rw [threshold12_540] at h
  omega

theorem endpoint_iff :
    Endpoint ↔ Module.finrank ℂ (DimensionBridge.cmSubspace 540 1) ≤ 44 := by
  unfold Endpoint
  rw [genus_540]
  omega

theorem endpoint_of_finrank_le (h : Module.finrank ℂ (DimensionBridge.cmSubspace 540 1) ≤ 44) :
    Endpoint :=
  endpoint_iff.mpr h

/-! ## 2. The score `B(540, 1) = 40` and the Ribet-conditional endpoint -/

/-- `540 ∈ exactLevels`: the uniform `EpsLocalId.cm_genus_bound_of_even` does not apply. -/
theorem mem_exactLevels_540 : (540 : ℕ) ∈ Paper60.Levels.exactLevels := by decide

theorem primeFactors_540 : (540 : ℕ).primeFactors = {2, 3, 5} := by decide +kernel

/-- The local product of the scan at level 540 for the trivial code. -/
def prod540 (D : ℕ) : ℤ :=
  ∏ p ∈ ({2, 3, 5} : Finset ℕ), localWeighted p ((540 : ℕ).factorization p) D 0 false

theorem divisors_540_cert :
    ∀ D ∈ (540 : ℕ).divisors, D ≠ 3 →
      ¬ Int.IsFundamentalDiscr (-(D : ℤ)) ∨ prod540 D = 0 := by
  decide +kernel

theorem prod540_three : prod540 3 = 40 := by decide +kernel

/-- **`paperScore 540 0 = 40`** (the trivial code). -/
theorem paperScore_540_zero : paperScore 540 (fun _ => 0) = 40 := by
  classical
  unfold paperScore
  rw [Finset.sum_eq_single_of_mem 3]
  · have h : (∏ p ∈ (540 : ℕ).primeFactors,
        localWeighted p ((540 : ℕ).factorization p) 3 ((fun _ => 0 : ℕ → ℕ) p) false) = 40 := by
      rw [primeFactors_540]; exact prod540_three
    rw [h, CMScore504.classNum_three]
    norm_num
  · simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨by norm_num, by norm_num⟩, CMScore504.fund_three⟩
  · intro D hD hD3
    rw [Finset.mem_filter] at hD
    rcases divisors_540_cert D hD.1 hD3 with h | h
    · exact absurd hD.2 h
    · have h' : (∏ p ∈ (540 : ℕ).primeFactors,
          localWeighted p ((540 : ℕ).factorization p) D ((fun _ => 0 : ℕ → ℕ) p) false) = 0 := by
        rw [primeFactors_540]; exact h
      rw [h', mul_zero]

/-- **`B(540, 1) = 40`** (manuscript Prop. 6.3 score), unconditional. -/
theorem B_540_one : DimensionBridge.B 540 1 = 40 := by
  rw [EpsLocalId.DB_B_eq_paperScore, CMScore504.code_one, paperScore_540_zero]

theorem isEvenChar_one : DimensionBridge.IsEvenChar (1 : (ZMod 540)ˣ →* ℂˣ) :=
  MonoidHom.one_apply _

/-- **Conditional (named Ribet hypothesis).** `dim S₂(540,1)^CM ≤ 40`. -/
theorem finrank_cm_le_40_of_ribet (HR : DimensionBridge.RibetHeckeCount) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 540 1) ≤ 40 := by
  have h := EpsLocalId.finrank_cm_le_paperScore HR 540 1 isEvenChar_one
  rw [CMScore504.code_one, paperScore_540_zero] at h
  exact_mod_cast h

/-- **Conditional (named Ribet hypothesis).** The endpoint type (`2·40 + 1 = 81 < 91`). -/
theorem endpoint_of_ribet (HR : DimensionBridge.RibetHeckeCount) : Endpoint :=
  endpoint_of_finrank_le ((finrank_cm_le_40_of_ribet HR).trans (by norm_num))

/-! ## 3. Discriminants at 540 -/

theorem discSet_540 : DimensionBridge.discSet 540 = {3, 4, 15, 20} := by
  have h : (540 : ℕ).divisors.filter (fun D : ℕ ↦ Int.IsFundamentalDiscr (-(D : ℤ))) =
      {3, 4, 15, 20} := by decide +kernel
  rw [← h]
  ext D
  simp [DimensionBridge.mem_discSet]

theorem prime_sq_dvd_540 {p : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ 540) : p = 2 ∨ p = 3 := by
  have hp540 : p ∈ (540 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans h, by norm_num⟩
  rw [primeFactors_540] at hp540
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp540
  rcases hp540 with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h (by decide)

/-! ## 4. Route A (+ 2-adic input) at 540 -/

/-- **Route A alone at 540**: `D ∈ {3, 4, 8, 24}` (the prime 5 is excluded since `25 ∤ 540`). -/
theorem disc_mem_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) {M : ℕ} [NeZero M]
    (g : Newform M 2) (hM : M ∣ 540) (hχ : g.χ = 1) {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hcm : DimensionBridge.HasCMBy g D) :
    D ∈ ({3, 4, 8, 24} : Finset ℕ) :=
  CM504.mem_of_dvd_24 hD (CM504.dvd_24_of_fundamental hD fun p hp hpD ↦
    prime_sq_dvd_540 hp ((hA M g D hD hχ hcm p hp hpD).trans hM))

/-- **Route A + 2-adic input at 540**: only `D = 3` (`16 ∤ 540`). -/
theorem disc_eq_three_of_local (hA : CM510.CMRamifiedSquare) (h2 : CM504.CMTwoAdicSixteen)
    {M : ℕ} [NeZero M] (g : Newform M 2) (hM : M ∣ 540) (hχ : g.χ = 1) {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hcm : DimensionBridge.HasCMBy g D) : D = 3 := by
  have hmem := disc_mem_of_ramifiedSquare hA g hM hχ hD hcm
  by_contra h3
  have h2D : 2 ∣ D := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact absurd rfl h3
    all_goals norm_num
  have h16 : 16 ∣ 540 := (h2 M g D hD hχ hcm h2D).trans hM
  exact absurd h16 (by decide)

theorem cmIndex_540_eq (hA : CM510.CMRamifiedSquare) (h2 : CM504.CMTwoAdicSixteen) :
    DimensionBridge.cmIndex 540 1 = DimensionBridge.cmIndexBy 540 1 3 := by
  ext ⟨⟨⟨M, d⟩, hdM⟩, g⟩
  constructor
  · rintro ⟨hind, D, hD, hcm⟩
    have hMN : (M : ℕ) ∣ 540 := dvd_of_mul_left_dvd hdM
    obtain rfl :=
      disc_eq_three_of_local hA h2 g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm
    exact ⟨hind, hcm⟩
  · rintro ⟨hind, hcm⟩
    exact ⟨hind, 3, CMScore504.fund_three, hcm⟩

/-- **Route A + 2-adic input**: `S₂(540,1)^CM = S₂(540,1)^{CM by -3}`. -/
theorem cmSubspace_540_eq (hA : CM510.CMRamifiedSquare) (h2 : CM504.CMTwoAdicSixteen) :
    DimensionBridge.cmSubspace 540 1 = DimensionBridge.cmSubspaceBy 540 1 3 := by
  rw [DimensionBridge.cmSubspace, DimensionBridge.cmSubspaceBy, cmIndex_540_eq hA h2]

/-! ## 5. Inert primes and inert-kernel containments -/

def q7 : {q : ℕ // q.Prime ∧ Nat.Coprime q 540} := ⟨7, by norm_num, by norm_num⟩
def q11 : {q : ℕ // q.Prime ∧ Nat.Coprime q 540} := ⟨11, by norm_num, by norm_num⟩
def q17 : {q : ℕ // q.Prime ∧ Nat.Coprime q 540} := ⟨17, by norm_num, by norm_num⟩
def q23 : {q : ℕ // q.Prime ∧ Nat.Coprime q 540} := ⟨23, by norm_num, by norm_num⟩
def q29 : {q : ℕ // q.Prime ∧ Nat.Coprime q 540} := ⟨29, by norm_num, by norm_num⟩

abbrev S1N := CuspForm ((Gamma1 540).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2

/-- `{11}`: inert in every `ℚ(√-D)`, `D ∈ discSet 540 = {3, 4, 15, 20}`. -/
def Q11 : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q 540} := {q11}

abbrev kernel11 : Submodule ℂ S1N :=
  ⨅ q ∈ Q11, LinearMap.ker (DimensionBridge.lrEndFamily 540 2 (Sum.inr q))

theorem q11_mem : q11 ∈ Q11 := by simp [Q11]

/-- Each block `CM_D`, `D ∈ discSet 540`, lies in `S₂(540,1) ∩ ker T₁₁` (unconditional). -/
theorem cmSubspaceBy_le_kernel11 :
    ∀ D ∈ DimensionBridge.discSet 540,
      DimensionBridge.cmSubspaceBy 540 1 D ≤ DimensionBridge.actualSpace 540 1 ⊓ kernel11 := by
  intro D hD
  rw [discSet_540] at hD
  refine CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 540 1 D Q11 ?_
  intro q hq
  simp only [Q11, Finset.mem_singleton] at hq
  subst hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 11 = -1
    decide +kernel
  · show kroneckerSym (-((4 : ℕ) : ℤ)) 11 = -1
    decide +kernel
  · show kroneckerSym (-((15 : ℕ) : ℤ)) 11 = -1
    decide +kernel
  · show kroneckerSym (-((20 : ℕ) : ℤ)) 11 = -1
    decide +kernel

/-- The support hypothesis at 540, exactly CMResidualSupport's statement specialized to `N = 540`
(the `hsupp` of `CMResidualKernelBound.result`). -/
abbrev Support540 : Prop :=
  ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) →
    ∀ x ∈ DimensionBridge.cmIndexBy 540 1 D, D ∣ 540

theorem support540_of_cmSupport (hS : CM510.CMSupport) : Support540 := by
  rintro D hD ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, hcm⟩
  have hMN : (M : ℕ) ∣ 540 := dvd_of_mul_left_dvd hdM
  exact (hS M g D hD (CM510.trivChar_of_induces g hMN hind) hcm).trans hMN

/-- **Support alone**: `S₂(540,1)^CM ⊆ S₂(540,1) ∩ ker T₁₁`. -/
theorem cmSubspace_540_le_kernel11 (hsupp : Support540) :
    DimensionBridge.cmSubspace 540 1 ≤ DimensionBridge.actualSpace 540 1 ⊓ kernel11 :=
  (CMResidualKernelBound.cmSubspace_le_biSup 540 1 hsupp).trans
    (iSup₂_le cmSubspaceBy_le_kernel11)

/-- Good primes inert in `ℚ(√-3)`: `11, 17, 23, 29`. -/
def inertQ3 : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q 540} := {q11, q17, q23, q29}

theorem inertQ3_inert : ∀ q ∈ inertQ3, kroneckerSym (-((3 : ℕ) : ℤ)) q.val = -1 := by
  intro q hq
  simp only [inertQ3, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 11 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 17 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 23 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 29 = -1
    decide +kernel

abbrev kernel3 : Submodule ℂ S1N :=
  ⨅ q ∈ inertQ3, LinearMap.ker (DimensionBridge.lrEndFamily 540 2 (Sum.inr q))

theorem q17_mem : q17 ∈ inertQ3 := by simp [inertQ3]

/-- `CM₃ ⊆ S₂(540,1) ∩ ker T₁₁ ∩ ker T₁₇ ∩ ker T₂₃ ∩ ker T₂₉` (unconditional). -/
theorem cmSubspaceBy3_le_kernel3 :
    DimensionBridge.cmSubspaceBy 540 1 3 ≤ DimensionBridge.actualSpace 540 1 ⊓ kernel3 :=
  CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 540 1 3 inertQ3 inertQ3_inert

theorem cmSubspace_540_le_kernel3 (hA : CM510.CMRamifiedSquare) (h2 : CM504.CMTwoAdicSixteen) :
    DimensionBridge.cmSubspace 540 1 ≤ DimensionBridge.actualSpace 540 1 ⊓ kernel3 := by
  rw [cmSubspace_540_eq hA h2]
  exact cmSubspaceBy3_le_kernel3

/-- `{7}`: inert in `ℚ(i)` and `ℚ(√-15)` (split in `ℚ(√-3)`, `ℚ(√-5)`). -/
def Q7 : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q 540} := {q7}

abbrev kernel7 : Submodule ℂ S1N :=
  ⨅ q ∈ Q7, LinearMap.ker (DimensionBridge.lrEndFamily 540 2 (Sum.inr q))

theorem q7_mem : q7 ∈ Q7 := by simp [Q7]

theorem cmSubspaceBy4_le_kernel7 :
    DimensionBridge.cmSubspaceBy 540 1 4 ≤ DimensionBridge.actualSpace 540 1 ⊓ kernel7 := by
  refine CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 540 1 4 Q7 ?_
  intro q hq
  simp only [Q7, Finset.mem_singleton] at hq
  subst hq
  show kroneckerSym (-((4 : ℕ) : ℤ)) 7 = -1
  decide +kernel

theorem cmSubspaceBy15_le_kernel7 :
    DimensionBridge.cmSubspaceBy 540 1 15 ≤ DimensionBridge.actualSpace 540 1 ⊓ kernel7 := by
  refine CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 540 1 15 Q7 ?_
  intro q hq
  simp only [Q7, Finset.mem_singleton] at hq
  subst hq
  show kroneckerSym (-((15 : ℕ) : ℤ)) 7 = -1
  decide +kernel

end

end Paper60.CharacterHeckeWork.CM540

/-! ## 6. New eigenvalue `T₁₇ E20 = -6 E20` on `S₂(Γ₀(20))` -/

namespace Paper60.CharacterHeckeWork.CM540

open PowerSeries
open CongruenceSubgroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke640 (E20 E20_ne_zero jet20 coeff_E20 eq_of_coeff20)
open Paper60.CharacterHeckeWork.Hecke510 (coeff_hecke coeffLin coeffLin_apply)
open scoped ModularForm UpperHalfPlane

/-- The `T₁₇`-relation `a_{17n} + [17 ∣ n]·17·a_{n/17} = -6 aₙ` through the Sturm bound `6`. -/
def HeckeListT17at20 (a : List ℤ) : Prop :=
  ∀ n : Fin 7, a.getD (17 * n) 0 + (if 17 ∣ (n : ℕ) then 17 * a.getD (n / 17) 0 else 0) =
    -6 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeListT17at20 a) := by
  unfold HeckeListT17at20; infer_instance

theorem hecke17_jet20 : HeckeListT17at20 jet20 := by decide +kernel

/-- **`T₁₇ E20 = -6 E20`** on the actual `S₂(Γ₀(20))` (coefficients up to `q¹⁰²`). -/
theorem T17_E20 : heckeGamma0 20 17 E20 = (-6 : ℂ) • E20 := by
  apply eq_of_coeff20
  intro n hn
  rw [← coeffLin_apply 20 n ((-6 : ℂ) • E20), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_E20 (n := 17 * n) (by omega),
    coeff_E20 (n := n) (by omega), coeff_E20 (n := n / 17) (by omega)]
  have hk := hecke17_jet20 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h17
  · simp only [h17, ite_true] at hk
    exact_mod_cast hk
  · simp only [h17, ite_false] at hk
    exact_mod_cast hk

end Paper60.CharacterHeckeWork.CM540

/-! ## 7. Unconditional pilots on actual forms and the complement route -/

namespace Paper60.CharacterHeckeWork.CM540

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW card_le_finrank_eigen)
open Paper60.CharacterHeckeWork.Hecke640 (E20 E20_ne_zero)

noncomputable section

/-- A single nonzero eigenvalue: its eigenspace meets `ker T` trivially (any level). -/
theorem disjoint_ker_eigen (N : ℕ) [NeZero N] (p : ℕ) [NeZero p] {a : ℂ} (ha : a ≠ 0) :
    Disjoint (eigenW N p a) (LinearMap.ker (heckeGamma0 N p)) := by
  rw [Submodule.disjoint_def]
  intro y hy hy0
  rw [mem_eigenW] at hy
  have h : a • y = 0 := by rw [← hy]; exact LinearMap.mem_ker.mp hy0
  exact (smul_eq_zero.mp h).resolve_left ha

theorem dvd_15_540 : 15 ∣ 540 := ⟨36, by norm_num⟩

theorem card_divisors_540_15 : (540 / 15 : ℕ).divisors.card = 9 := by decide

/-- The `-4`-eigenspace of `T₁₁` on `S₂(Γ₀(540))` has dimension `≥ 9` (`E15(dτ)`, `d ∣ 36`). -/
theorem nine_le_finrank_eigen540_T11 : 9 ≤ Module.finrank ℂ (eigenW 540 11 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 540) dvd_15_540 (p := 11) (by norm_num) (by norm_num)
    E15_ne_zero T11_E15
  rw [card_divisors_540_15] at h
  exact h

/-- The `2`-eigenspace of `T₁₇` on `S₂(Γ₀(540))` has dimension `≥ 9` (`E15(dτ)`, `d ∣ 36`). -/
theorem nine_le_finrank_eigen540_T17 : 9 ≤ Module.finrank ℂ (eigenW 540 17 (2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 540) dvd_15_540 (p := 17) (by norm_num) (by norm_num)
    E15_ne_zero T17_E15
  rw [card_divisors_540_15] at h
  exact h

/-- The `-6`-eigenspace of `T₁₇` on `S₂(Γ₀(540))` has dimension `≥ 4` (`E20(dτ)`, `d ∣ 27`). -/
theorem four_le_finrank_eigen540_T17_neg6 : 4 ≤ Module.finrank ℂ (eigenW 540 17 (-6 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 540) Hecke540.dvd_20_540 (p := 17) (by norm_num)
    (by norm_num) E20_ne_zero T17_E20
  rw [Hecke540.card_divisors_540_20] at h
  exact h

/-! ### Pilot 1: `T₁₁` (covers every `D ∈ discSet 540`) -/

abbrev pilot11W : Submodule ℂ (SH (Gamma0 540)) := eigenW 540 11 (-4 : ℂ)

theorem pilot11W_disjoint_ker : Disjoint pilot11W (LinearMap.ker (heckeGamma0 540 11)) :=
  disjoint_ker_eigen 540 11 (by norm_num)

/-- **Unconditional pilot certificate on actual forms at 540 (T₁₁)**:
`dim(S₂(540,1) ∩ ker T₁₁) + 9 ≤ dim S₂(Γ₀(540))`. -/
theorem pilot11_kernel_add_nine_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 540 1 ⊓ kernel11 : Submodule ℂ _) + 9 ≤
      Module.finrank ℂ (SH (Gamma0 540)) :=
  le_trans (Nat.add_le_add_left nine_le_finrank_eigen540_T11 _)
    (CM567.Gamma0Bridge.finrank_kernel_add_le 540 Q11 q11 q11_mem pilot11W pilot11W_disjoint_ker)

/-! ### Pilot 2: `T₁₇` (the `D = 3` block) -/

abbrev pilot17W : Submodule ℂ (SH (Gamma0 540)) := eigenW 540 17 (2 : ℂ) ⊔ eigenW 540 17 (-6 : ℂ)

theorem thirteen_le_finrank_pilot17W : 13 ≤ Module.finrank ℂ pilot17W := by
  rw [← CM567.Gamma0Bridge.finrank_sup_eigen 540 17 (by norm_num : (2 : ℂ) ≠ -6)]
  have h1 := nine_le_finrank_eigen540_T17
  have h2 := four_le_finrank_eigen540_T17_neg6
  omega

theorem pilot17W_disjoint_ker : Disjoint pilot17W (LinearMap.ker (heckeGamma0 540 17)) :=
  CM567.Gamma0Bridge.disjoint_ker_sup_eigen 540 17 (by norm_num) (by norm_num) (by norm_num)

/-- **Unconditional pilot certificate on actual forms at 540 (T₁₇)**:
`dim(S₂(540,1) ∩ ker T₁₁ ∩ ker T₁₇ ∩ ker T₂₃ ∩ ker T₂₉) + 13 ≤ dim S₂(Γ₀(540))`. -/
theorem pilot17_kernel_add_thirteen_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 540 1 ⊓ kernel3 : Submodule ℂ _) + 13 ≤
      Module.finrank ℂ (SH (Gamma0 540)) :=
  le_trans (Nat.add_le_add_left thirteen_le_finrank_pilot17W _)
    (CM567.Gamma0Bridge.finrank_kernel_add_le 540 inertQ3 q17 q17_mem pilot17W
      pilot17W_disjoint_ker)

/-! ### Pilot 3: `T₇` (the `D = 4` and `D = 15` blocks), Hecke540's eigenspaces -/

abbrev pilot7W : Submodule ℂ (SH (Gamma0 540)) := eigenW 540 7 (-4 : ℂ) ⊔ eigenW 540 7 (2 : ℂ)

theorem eight_le_finrank_pilot7W : 8 ≤ Module.finrank ℂ pilot7W := by
  rw [← CM567.Gamma0Bridge.finrank_sup_eigen 540 7 (by norm_num : (-4 : ℂ) ≠ 2)]
  have h1 := Hecke540.four_le_finrank_eigen540_neg4
  have h2 := Hecke540.four_le_finrank_eigen540_two
  omega

theorem pilot7W_disjoint_ker : Disjoint pilot7W (LinearMap.ker (heckeGamma0 540 7)) :=
  CM567.Gamma0Bridge.disjoint_ker_sup_eigen 540 7 (by norm_num) (by norm_num) (by norm_num)

/-- **Unconditional pilot certificate (T₇)**: `dim(S₂(540,1) ∩ ker T₇) + 8 ≤ dim S₂(Γ₀(540))`. -/
theorem pilot7_kernel_add_eight_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 540 1 ⊓ kernel7 : Submodule ℂ _) + 8 ≤
      Module.finrank ℂ (SH (Gamma0 540)) :=
  le_trans (Nat.add_le_add_left eight_le_finrank_pilot7W _)
    (CM567.Gamma0Bridge.finrank_kernel_add_le 540 Q7 q7 q7_mem pilot7W pilot7W_disjoint_ker)

/-! ### Conditional consequences (all hypotheses named) -/

/-- With `dim S₂(Γ₀(540)) ≤ g = 91`: `dim(S₂(540,1) ∩ ker T₁₁) ≤ 82` (need `≤ 44`). -/
theorem kernel11_le_82_of_dim (hdim : CM504.CuspDimLeGenus 540) :
    Module.finrank ℂ (DimensionBridge.actualSpace 540 1 ⊓ kernel11 : Submodule ℂ _) ≤ 82 := by
  have h := pilot11_kernel_add_nine_le
  have h91 : Module.finrank ℂ (SH (Gamma0 540)) ≤ 91 := genus_540 ▸ hdim
  omega

/-- With `dim S₂(Γ₀(540)) ≤ 91`: `dim(S₂(540,1) ∩ kernel3) ≤ 78` (need `≤ 44`). -/
theorem kernel3_le_78_of_dim (hdim : CM504.CuspDimLeGenus 540) :
    Module.finrank ℂ (DimensionBridge.actualSpace 540 1 ⊓ kernel3 : Submodule ℂ _) ≤ 78 := by
  have h := pilot17_kernel_add_thirteen_le
  have h91 : Module.finrank ℂ (SH (Gamma0 540)) ≤ 91 := genus_540 ▸ hdim
  omega

/-- **Support route.** `Support540`, `dim S₂(Γ₀(540)) ≤ 91` and a `47`-dimensional subspace of
`S₂(Γ₀(540))` meeting `ker T₁₁` trivially give the endpoint. -/
theorem endpoint_of_support_dim_complement (hsupp : Support540)
    (hdim : CM504.CuspDimLeGenus 540) (W₀ : Submodule ℂ (SH (Gamma0 540)))
    (hd : Disjoint W₀ (LinearMap.ker (heckeGamma0 540 11)))
    (h47 : 47 ≤ Module.finrank ℂ W₀) : Endpoint := by
  have h : Module.finrank ℂ (DimensionBridge.actualSpace 540 1 ⊓ kernel11 : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 540)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 540 Q11 q11 q11_mem W₀ hd
  have h91 : Module.finrank ℂ (SH (Gamma0 540)) ≤ 91 := genus_540 ▸ hdim
  exact endpoint_of_finrank_le
    ((Submodule.finrank_mono (cmSubspace_540_le_kernel11 hsupp)).trans (by omega))

/-- Variant: the `T₁₁` pilot plus a further subspace (`38` more dimensions in total). -/
theorem endpoint_of_support_pilot_extension (hsupp : Support540)
    (hdim : CM504.CuspDimLeGenus 540) (W₁ : Submodule ℂ (SH (Gamma0 540)))
    (hd : Disjoint (pilot11W ⊔ W₁) (LinearMap.ker (heckeGamma0 540 11)))
    (h47 : 47 ≤ Module.finrank ℂ (pilot11W ⊔ W₁ : Submodule ℂ _)) : Endpoint :=
  endpoint_of_support_dim_complement hsupp hdim (pilot11W ⊔ W₁) hd h47

/-- **Local route.** Route A, the 2-adic input, `dim S₂(Γ₀(540)) ≤ 91` and `47` dimensions of
`S₂(Γ₀(540))` meeting `ker T_q` trivially for one `q ∈ {11, 17, 23, 29}`. -/
theorem endpoint_of_local_dim_complement (hA : CM510.CMRamifiedSquare)
    (h2 : CM504.CMTwoAdicSixteen) (hdim : CM504.CuspDimLeGenus 540)
    (q : {q : ℕ // q.Prime ∧ Nat.Coprime q 540}) (hq : q ∈ inertQ3)
    (W₀ : Submodule ℂ (SH (Gamma0 540)))
    (hd : haveI : NeZero q.val := ⟨q.2.1.ne_zero⟩
      Disjoint W₀ (LinearMap.ker (heckeGamma0 540 q.val)))
    (h47 : 47 ≤ Module.finrank ℂ W₀) : Endpoint := by
  have h : Module.finrank ℂ (DimensionBridge.actualSpace 540 1 ⊓ kernel3 : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 540)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 540 inertQ3 q hq W₀ hd
  have h91 : Module.finrank ℂ (SH (Gamma0 540)) ≤ 91 := genus_540 ▸ hdim
  exact endpoint_of_finrank_le
    ((Submodule.finrank_mono (cmSubspace_540_le_kernel3 hA h2)).trans (by omega))

/-- Variant: the `T₁₇` pilot plus a further subspace (`34` more dimensions in total). -/
theorem endpoint_of_local_pilot_extension (hA : CM510.CMRamifiedSquare)
    (h2 : CM504.CMTwoAdicSixteen) (hdim : CM504.CuspDimLeGenus 540)
    (W₁ : Submodule ℂ (SH (Gamma0 540)))
    (hd : Disjoint (pilot17W ⊔ W₁) (LinearMap.ker (heckeGamma0 540 17)))
    (h47 : 47 ≤ Module.finrank ℂ (pilot17W ⊔ W₁ : Submodule ℂ _)) : Endpoint :=
  endpoint_of_local_dim_complement hA h2 hdim q17 q17_mem (pilot17W ⊔ W₁) hd h47

/-- **CMResidualSupport + CM510.CMSupport bridge**: route B's support input gives `Support540`,
hence `cmSubspace 540 1 ≤ S₂(540,1) ∩ ker T₁₁`. -/
theorem cmSubspace_540_le_kernel11_of_cmSupport (hS : CM510.CMSupport) :
    DimensionBridge.cmSubspace 540 1 ≤ DimensionBridge.actualSpace 540 1 ⊓ kernel11 :=
  cmSubspace_540_le_kernel11 (support540_of_cmSupport hS)

end

end Paper60.CharacterHeckeWork.CM540
