import Paper60.CharacterHeckeWork.CM567.Result
import Paper60.CharacterHeckeWork.Hecke570.Result
import Paper60.CharacterHeckeWork.CMResidualKernelBound.Result
import Paper60.CharacterHeckeWork.CM570.SelfTwist

/-! # Stage CM570 (parent C09): the actual trivial-nebentypus CM bound at level 570

Required endpoint (`scripts/character-hecke-510/stages.json`):
`2 * Module.finrank ℂ (cmSubspace 570 1) + 1 < Analytic.genus (Gamma0 570)`.

**This module does NOT state `result`**: the unconditional endpoint is not proved (see
`HANDOFF.md`).  Everything is on the actual objects.

* `genus_570 = 113`; `endpoint_iff` (endpoint ↔ `dim CM ≤ 55`); `570 = 2·3·5·19` is squarefree.
* Score `B(570,1) = 0` (every local product vanishes), so `RibetHeckeCount → dim CM = 0`.
* `discSet_570 = {3, 15, 19, 95}`; the single prime `29` is inert in all four fields, so the
  support hypothesis alone gives `cmSubspace 570 1 ≤ actualSpace 570 1 ⊓ ker T₂₉`.
* Route A (`CM510.CMRamifiedSquare`) gives `cmSubspace 570 1 = ⊥`; by `SelfTwist` route A follows
  from the CM-free local input `TwistLevelRamified`, so `TwistLevelRamified → endpoint`.
* Unconditional: `CM₁₅ ⊔ CM₉₅ ≤ actualSpace ⊓ ker T₇`, and the pilot
  `dim(S₂(570,1) ∩ ker T₇) + 8 ≤ dim S₂(Γ₀(570))` from Hecke570's `T₇`-eigenforms (`3`, `-1`). -/

namespace Paper60.CharacterHeckeWork.CM570

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork Paper60.FullScanSpec
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW)

noncomputable section

/-- The stage endpoint, as a proposition (exact `stages.json` type). -/
abbrev Endpoint : Prop :=
  2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 570 1) + 1 <
    Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 570)

/-! ## 1. Genus and numerical reduction -/

theorem threshold12_570 : threshold12 570 = 1344 := by decide +kernel

/-- **`g(X₀(570)) = 113`** for the actual compact analytic curve. -/
theorem genus_570 : Analytic.genus (Gamma0 570) = 113 := by
  have h := Paper60.FullScanWork.Genus69.twelve_genus 570
  rw [threshold12_570] at h
  omega

theorem endpoint_iff :
    Endpoint ↔ Module.finrank ℂ (DimensionBridge.cmSubspace 570 1) ≤ 55 := by
  unfold Endpoint
  rw [genus_570]
  omega

theorem endpoint_of_finrank_le (h : Module.finrank ℂ (DimensionBridge.cmSubspace 570 1) ≤ 55) :
    Endpoint :=
  endpoint_iff.mpr h

theorem squarefree_570 : Squarefree (570 : ℕ) := by decide +kernel

/-! ## 2. The score `B(570, 1) = 0` and the Ribet-conditional endpoint -/

theorem not_mem_exactLevels_570 : (570 : ℕ) ∉ Paper60.Levels.exactLevels := by decide

theorem primeFactors_570 : (570 : ℕ).primeFactors = {2, 3, 5, 19} := by decide +kernel

/-- The local product of the scan at level 570 for the trivial code. -/
def prod570 (D : ℕ) : ℤ :=
  ∏ p ∈ ({2, 3, 5, 19} : Finset ℕ), localWeighted p ((570 : ℕ).factorization p) D 0 false

theorem divisors_570_cert :
    ∀ D ∈ (570 : ℕ).divisors, ¬ Int.IsFundamentalDiscr (-(D : ℤ)) ∨ prod570 D = 0 := by
  decide +kernel

/-- **`paperScore 570 0 = 0`** (the trivial code). -/
theorem paperScore_570_zero : paperScore 570 (fun _ => 0) = 0 := by
  classical
  unfold paperScore
  refine Finset.sum_eq_zero fun D hD ↦ ?_
  rw [Finset.mem_filter] at hD
  rcases divisors_570_cert D hD.1 with h | h
  · exact absurd hD.2 h
  · have h' : (∏ p ∈ (570 : ℕ).primeFactors,
        localWeighted p ((570 : ℕ).factorization p) D ((fun _ => 0 : ℕ → ℕ) p) false) = 0 := by
      rw [primeFactors_570]; exact h
    rw [h', mul_zero]

/-- **`B(570, 1) = 0`** (manuscript Prop. 6.3 score), unconditional. -/
theorem B_570_one : DimensionBridge.B 570 1 = 0 := by
  rw [EpsLocalId.DB_B_eq_paperScore, CMScore504.code_one, paperScore_570_zero]

theorem isEvenChar_one : DimensionBridge.IsEvenChar (1 : (ZMod 570)ˣ →* ℂˣ) :=
  MonoidHom.one_apply _

/-- **Conditional (named Ribet hypothesis).** `dim S₂(570,1)^CM = 0`. -/
theorem finrank_cm_eq_zero_of_ribet (HR : DimensionBridge.RibetHeckeCount) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 570 1) = 0 := by
  have h := EpsLocalId.finrank_cm_le_paperScore HR 570 1 isEvenChar_one
  rw [CMScore504.code_one, paperScore_570_zero] at h
  omega

/-- **Conditional (named Ribet hypothesis).** The endpoint (`1 < 113`). -/
theorem endpoint_of_ribet (HR : DimensionBridge.RibetHeckeCount) : Endpoint :=
  endpoint_of_finrank_le (by rw [finrank_cm_eq_zero_of_ribet HR]; norm_num)

/-! ## 3. Route A and the twist-level input -/

/-- **Route A** (`CM510.CMRamifiedSquare`): `S₂(570,1)^CM = ⊥` (570 is squarefree). -/
theorem cmSubspace_570_eq_bot (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmSubspace 570 1 = ⊥ :=
  CM510.cmSubspace_eq_bot_of_squarefree hA 570 squarefree_570

theorem endpoint_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) : Endpoint := by
  unfold Endpoint
  rw [CM510.finrank_cmSubspace_eq_zero_of_squarefree hA 570 squarefree_570, genus_570]
  norm_num

/-- **The CM-free local input suffices**: `TwistLevelRamified → endpoint` (via the unconditional
self-twist `selfTwist_of_hasCMBy`). -/
theorem endpoint_of_twistLevel (hT : TwistLevelRamified) : Endpoint :=
  endpoint_of_ramifiedSquare (ramifiedSquare_of_twistLevel hT)

/-- Route B of CM510 (support + ramified vanishing + bad-prime local type). -/
theorem endpoint_of_localType (hS : CM510.CMSupport) (hV : CM510.CMRamifiedVanishing)
    (hB : CM510.BadPrimeNonvanishing) : Endpoint :=
  endpoint_of_ramifiedSquare (CM510.sq_dvd_of_routeB hS hV hB)

/-! ## 4. Discriminants at 570 and the single inert prime 29 -/

theorem discSet_570 : DimensionBridge.discSet 570 = {3, 15, 19, 95} := by
  have h : (570 : ℕ).divisors.filter (fun D : ℕ ↦ Int.IsFundamentalDiscr (-(D : ℤ))) =
      {3, 15, 19, 95} := by decide +kernel
  rw [← h]
  ext D
  simp [DimensionBridge.mem_discSet]

def q7 : {q : ℕ // q.Prime ∧ Nat.Coprime q 570} := ⟨7, by norm_num, by norm_num⟩
def q29 : {q : ℕ // q.Prime ∧ Nat.Coprime q 570} := ⟨29, by norm_num, by norm_num⟩

abbrev S1N := CuspForm ((Gamma1 570).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2

/-- `{29}`: inert in every `ℚ(√-D)`, `D ∈ discSet 570 = {3, 15, 19, 95}`. -/
def Q29 : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q 570} := {q29}

abbrev kernel29 : Submodule ℂ S1N :=
  ⨅ q ∈ Q29, LinearMap.ker (DimensionBridge.lrEndFamily 570 2 (Sum.inr q))

theorem q29_mem : q29 ∈ Q29 := by simp [Q29]

/-- Each block `CM_D`, `D ∈ discSet 570`, lies in `S₂(570,1) ∩ ker T₂₉` (unconditional). -/
theorem cmSubspaceBy_le_kernel29 :
    ∀ D ∈ DimensionBridge.discSet 570,
      DimensionBridge.cmSubspaceBy 570 1 D ≤ DimensionBridge.actualSpace 570 1 ⊓ kernel29 := by
  intro D hD
  rw [discSet_570] at hD
  refine CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 570 1 D Q29 ?_
  intro q hq
  simp only [Q29, Finset.mem_singleton] at hq
  subst hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 29 = -1
    decide +kernel
  · show kroneckerSym (-((15 : ℕ) : ℤ)) 29 = -1
    decide +kernel
  · show kroneckerSym (-((19 : ℕ) : ℤ)) 29 = -1
    decide +kernel
  · show kroneckerSym (-((95 : ℕ) : ℤ)) 29 = -1
    decide +kernel

/-- The support hypothesis at 570: CMResidualSupport's statement specialized to `N = 570`
(the `hsupp` of `CMResidualKernelBound.result`). -/
abbrev Support570 : Prop :=
  ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) →
    ∀ x ∈ DimensionBridge.cmIndexBy 570 1 D, D ∣ 570

theorem support570_of_cmSupport (hS : CM510.CMSupport) : Support570 := by
  rintro D hD ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, hcm⟩
  have hMN : (M : ℕ) ∣ 570 := dvd_of_mul_left_dvd hdM
  exact (hS M g D hD (CM510.trivChar_of_induces g hMN hind) hcm).trans hMN

/-- **Support alone**: `S₂(570,1)^CM ⊆ S₂(570,1) ∩ ker T₂₉`. -/
theorem cmSubspace_570_le_kernel29 (hsupp : Support570) :
    DimensionBridge.cmSubspace 570 1 ≤ DimensionBridge.actualSpace 570 1 ⊓ kernel29 :=
  (CMResidualKernelBound.cmSubspace_le_biSup 570 1 hsupp).trans
    (iSup₂_le cmSubspaceBy_le_kernel29)

/-! ## 5. `T₇`: inert for `D = 15, 95`; unconditional pilot from Hecke570 -/

def Q7 : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q 570} := {q7}

abbrev kernel7 : Submodule ℂ S1N :=
  ⨅ q ∈ Q7, LinearMap.ker (DimensionBridge.lrEndFamily 570 2 (Sum.inr q))

theorem q7_mem : q7 ∈ Q7 := by simp [Q7]

theorem cmSubspaceBy15_le_kernel7 :
    DimensionBridge.cmSubspaceBy 570 1 15 ≤ DimensionBridge.actualSpace 570 1 ⊓ kernel7 := by
  refine CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 570 1 15 Q7 ?_
  intro q hq
  simp only [Q7, Finset.mem_singleton] at hq
  subst hq
  show kroneckerSym (-((15 : ℕ) : ℤ)) 7 = -1
  decide +kernel

theorem cmSubspaceBy95_le_kernel7 :
    DimensionBridge.cmSubspaceBy 570 1 95 ≤ DimensionBridge.actualSpace 570 1 ⊓ kernel7 := by
  refine CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 570 1 95 Q7 ?_
  intro q hq
  simp only [Q7, Finset.mem_singleton] at hq
  subst hq
  show kroneckerSym (-((95 : ℕ) : ℤ)) 7 = -1
  decide +kernel

/-- `7` splits in `ℚ(√-3)` and `ℚ(√-19)`, so `T₇` cannot see `CM₃`, `CM₁₉`. -/
theorem seven_split_3_19 :
    kroneckerSym (-((3 : ℕ) : ℤ)) 7 = 1 ∧ kroneckerSym (-((19 : ℕ) : ℤ)) 7 = 1 := by
  constructor <;> decide +kernel

/-- Hecke570's `3`- and `(-1)`-eigenspaces of `T₇` on `S₂(Γ₀(570))`. -/
abbrev pilot7W : Submodule ℂ (SH (Gamma0 570)) :=
  eigenW 570 7 (((3 : ℝ)) : ℂ) ⊔ eigenW 570 7 (((-1 : ℝ)) : ℂ)

theorem eight_le_finrank_pilot7W : 8 ≤ Module.finrank ℂ pilot7W := by
  rw [← CM567.Gamma0Bridge.finrank_sup_eigen 570 7 (by norm_num : (((3 : ℝ)) : ℂ) ≠ ((-1 : ℝ)))]
  have h1 := Hecke570.four_le_finrank_eigen570_three
  have h2 := Hecke570.four_le_finrank_eigen570_neg1
  omega

theorem pilot7W_disjoint_ker : Disjoint pilot7W (LinearMap.ker (heckeGamma0 570 7)) :=
  CM567.Gamma0Bridge.disjoint_ker_sup_eigen 570 7 (by norm_num) (by norm_num) (by norm_num)

/-- **Unconditional pilot certificate (T₇)**: `dim(S₂(570,1) ∩ ker T₇) + 8 ≤ dim S₂(Γ₀(570))`. -/
theorem pilot7_kernel_add_eight_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 570 1 ⊓ kernel7 : Submodule ℂ _) + 8 ≤
      Module.finrank ℂ (SH (Gamma0 570)) :=
  le_trans (Nat.add_le_add_left eight_le_finrank_pilot7W _)
    (CM567.Gamma0Bridge.finrank_kernel_add_le 570 Q7 q7 q7_mem pilot7W pilot7W_disjoint_ker)

/-- **Unconditional**: `dim(CM₁₅ ⊔ CM₉₅) + 8 ≤ dim S₂(Γ₀(570))`. -/
theorem cm15_95_add_eight_le :
    Module.finrank ℂ (DimensionBridge.cmSubspaceBy 570 1 15 ⊔
        DimensionBridge.cmSubspaceBy 570 1 95 : Submodule ℂ _) + 8 ≤
      Module.finrank ℂ (SH (Gamma0 570)) :=
  le_trans (Nat.add_le_add_right
    (Submodule.finrank_mono (sup_le cmSubspaceBy15_le_kernel7 cmSubspaceBy95_le_kernel7)) 8)
    pilot7_kernel_add_eight_le

/-! ## 6. Conditional complement route (all hypotheses named) -/

/-- **Support route.** `Support570`, `dim S₂(Γ₀(570)) ≤ 113` and a `58`-dimensional subspace of
`S₂(Γ₀(570))` meeting `ker T₂₉` trivially give the endpoint. -/
theorem endpoint_of_support_dim_complement (hsupp : Support570)
    (hdim : CM504.CuspDimLeGenus 570) (W₀ : Submodule ℂ (SH (Gamma0 570)))
    (hd : Disjoint W₀ (LinearMap.ker (heckeGamma0 570 29)))
    (h58 : 58 ≤ Module.finrank ℂ W₀) : Endpoint := by
  have h : Module.finrank ℂ (DimensionBridge.actualSpace 570 1 ⊓ kernel29 : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 570)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 570 Q29 q29 q29_mem W₀ hd
  have h113 : Module.finrank ℂ (SH (Gamma0 570)) ≤ 113 := genus_570 ▸ hdim
  exact endpoint_of_finrank_le
    ((Submodule.finrank_mono (cmSubspace_570_le_kernel29 hsupp)).trans (by omega))

end

end Paper60.CharacterHeckeWork.CM570
