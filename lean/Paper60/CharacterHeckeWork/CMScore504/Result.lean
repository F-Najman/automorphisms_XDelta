import Paper60.FullScanWork.Genus69
import Paper60.FullScanWork.ClassFast
import Paper60.CharacterHeckeWork.EpsLocalId.Result

/-! # Stage CMScore504 (parent C09): the numerical score `B(504, 1)`

Required endpoint (`scripts/character-hecke-510/stages.json`):
`2 * (Paper60.CMBridgeWork.DimensionBridge.B 504 1) + 1 <
  (Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 504) : ℤ)`.

`DimensionBridge.B N χ` is the manuscript's **score** `B(χ) = ∑_D h(-D) ∏_{p ∣ N} E_p(D, χ)`
(Prop. 6.3), defined from the character. It is a number, **not** the CM dimension
`dim S₂(N, χ)^CM` and **not** the Jacobian quantity `g_CM`. Turning `B` into an upper bound for
`dim S₂(504, 1)^CM` needs `RibetHeckeCount` (resp. `BridgeAssembly.CMInputs`); this stage does not
use or claim that.

Proof, unconditional:
* `B 504 1 = paperScore 504 (code 504 1)` (`EpsLocalId.DB_B_eq_paperScore`, unconditional:
  `EpsLocalId.result` and `ConductorLocal.result` are proved);
* the trivial character has local code `0` at every prime (`code_one`);
* among the 24 divisors `D ∣ 504` only `D ∈ {1, 2, 3, 6}` have nonzero local product
  `∏_{p ∈ {2,3,7}} localWeighted p (v_p 504) D 0`, with values `96, 32, 16, 8`; `-1, -2, -6` are
  not discriminants, so only `D = 3` survives, with product `8 · 1 · 2 = 16`;
* `h(-3) = 1` (`ClassFast.primitive_card_eq_hcl` and kernel evaluation);
* so `B(504, 1) = 16`, while `g(X₀(504)) = 81` (`threshold12 504 = 960`), and `33 < 81`. -/

namespace Paper60.CharacterHeckeWork.CMScore504

open Paper60.FullScanSpec Paper60.CMBridgeWork

noncomputable section

/-! ## 1. The genus of `X₀(504)` -/

theorem threshold12_504 : threshold12 504 = 960 := by decide +kernel

/-- **`g(X₀(504)) = 81`** for the actual compact analytic curve. -/
theorem genus_504 : Analytic.genus (CongruenceSubgroup.Gamma0 504) = 81 := by
  have h := Paper60.FullScanWork.Genus69.twelve_genus 504
  rw [threshold12_504] at h
  omega

/-! ## 2. The local code of the trivial character -/

theorem localChar_one (N : ℕ) [NeZero N] (p : ℕ) :
    EvenCharacterTypes.localChar N (1 : (ZMod N)ˣ →* ℂˣ) p = 1 := by
  unfold EvenCharacterTypes.localChar
  split_ifs
  · refine MulChar.ext fun a => ?_
    rw [MulChar.ofUnitHom_coe]
    simp
  · rfl

theorem localCode_one (p e : ℕ) [NeZero (p ^ e)] :
    EvenCharacterTypes.localCode p e (1 : DirichletCharacter ℂ (p ^ e)) = 0 := by
  have hm : (1 : DirichletCharacter ℂ (p ^ e)) (-1) = 1 :=
    MulChar.one_apply (isUnit_one.neg)
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  unfold EvenCharacterTypes.localCode
  split_ifs with h2 h3 h4 <;>
    simp_all [EvenCharacterTypes.cexp_one]

/-- **The trivial character has local type code `0` at every prime.** -/
theorem code_one (N : ℕ) [NeZero N] :
    EvenCharacterTypes.code N (1 : (ZMod N)ˣ →* ℂˣ) = fun _ => 0 := by
  funext p
  have : NeZero (p ^ N.factorization p) := ⟨by
    by_cases hp : p.Prime
    · exact pow_ne_zero _ hp.ne_zero
    · simp [Nat.factorization_eq_zero_of_not_prime N hp]⟩
  simp only [EvenCharacterTypes.code, localChar_one, localCode_one]

/-! ## 3. Scan arithmetic at level 504 for the trivial code -/

/-- The local product of the scan at level 504 for the trivial code. -/
def prod504 (D : ℕ) : ℤ :=
  ∏ p ∈ ({2, 3, 7} : Finset ℕ), localWeighted p ((504 : ℕ).factorization p) D 0 false

theorem primeFactors_504 : (504 : ℕ).primeFactors = {2, 3, 7} := by decide +kernel

/-- Every divisor `D ≠ 3` of `504` either has `D ≡ 1, 2 (mod 4)` (so `-D` is not a
discriminant) or zero local product. -/
theorem divisors_504_cert :
    ∀ D ∈ (504 : ℕ).divisors, D ≠ 3 → (D % 4 = 1 ∨ D % 4 = 2) ∨ prod504 D = 0 := by
  decide +kernel

theorem prod504_three : prod504 3 = 16 := by decide +kernel

theorem fund_three : Int.IsFundamentalDiscr (-((3 : ℕ) : ℤ)) := by
  rw [Int.isFundamentalDiscr_iff_squarefree]
  left
  refine ⟨by norm_num, ?_⟩
  rw [← Int.squarefree_natAbs]
  exact Nat.prime_three.squarefree

theorem not_fund_of_mod {D : ℕ} (h : D % 4 = 1 ∨ D % 4 = 2) :
    ¬ Int.IsFundamentalDiscr (-(D : ℤ)) := by
  intro hD
  have := hD.1
  omega

/-- `h(-3) = 1`, as the Tau Ceti count of primitive reduced forms. -/
theorem classNum_three : (TauCeti.primitiveReducedForms 3).card = 1 := by
  rw [Paper60.FullScanWork.ClassFast.primitive_card_eq_hcl 3 le_rfl (by norm_num) fund_three]
  decide +kernel

/-- **`paperScore 504 0 = 16`** (the trivial code). -/
theorem paperScore_504_zero : paperScore 504 (fun _ => 0) = 16 := by
  classical
  unfold paperScore
  rw [Finset.sum_eq_single_of_mem 3]
  · have h : (∏ p ∈ (504 : ℕ).primeFactors,
        localWeighted p ((504 : ℕ).factorization p) 3 ((fun _ => 0 : ℕ → ℕ) p) false) = 16 := by
      rw [primeFactors_504]; exact prod504_three
    rw [h, classNum_three]
    norm_num
  · simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨by norm_num, by norm_num⟩, fund_three⟩
  · intro D hD hD3
    rw [Finset.mem_filter] at hD
    rcases divisors_504_cert D hD.1 hD3 with h | h
    · exact absurd hD.2 (not_fund_of_mod h)
    · have h' : (∏ p ∈ (504 : ℕ).primeFactors,
          localWeighted p ((504 : ℕ).factorization p) D ((fun _ => 0 : ℕ → ℕ) p) false) = 0 := by
        rw [primeFactors_504]; exact h
      rw [h', mul_zero]

/-! ## 4. The score and the endpoint -/

/-- **`B(504, 1) = 16`** (manuscript Prop. 6.3 score for the trivial character), unconditional. -/
theorem B_504_one : DimensionBridge.B 504 1 = 16 := by
  rw [EpsLocalId.DB_B_eq_paperScore, code_one, paperScore_504_zero]

/-- **Stage endpoint.** `2 B(504, 1) + 1 = 33 < 81 = g(X₀(504))`. This is a statement about the
numerical score `B`, not about `dim S₂(504,1)^CM` or `g_CM`. -/
theorem result :
    2 * (Paper60.CMBridgeWork.DimensionBridge.B 504 1) + 1 <
      (Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 504) : ℤ) := by
  rw [B_504_one, genus_504]
  norm_num

/-! ## 5. Partial lemmas toward the actual CM504 endpoint (separately named, conditional)

`504 ∈ Levels.exactLevels`, so `EpsLocalId.cm_genus_bound_of_even` does **not** apply at 504; the
following specializes Prop. 6.3 directly with the score just computed. `RibetHeckeCount` stays an
explicit hypothesis; this is **not** an unconditional CM504 proof. -/

theorem isEvenChar_one : DimensionBridge.IsEvenChar (1 : (ZMod 504)ˣ →* ℂˣ) :=
  MonoidHom.one_apply _

/-- **Conditional.** `RibetHeckeCount → dim S₂(504, 1)^CM ≤ 16`. -/
theorem finrank_cm_le_16_of_ribet (HR : DimensionBridge.RibetHeckeCount) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 504 1) ≤ 16 := by
  have h := EpsLocalId.finrank_cm_le_paperScore HR 504 1 isEvenChar_one
  rw [code_one, paperScore_504_zero] at h
  exact_mod_cast h

/-- The CM504 endpoint is implied by `dim S₂(504, 1)^CM ≤ 39` (genus 81). -/
theorem cm504_endpoint_of_finrank_le
    (h : Module.finrank ℂ (DimensionBridge.cmSubspace 504 1) ≤ 39) :
    2 * Module.finrank ℂ (DimensionBridge.cmSubspace 504 1) + 1 <
      Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 504) := by
  rw [genus_504]; omega

/-- **Conditional (named Ribet hypothesis).** The CM504 endpoint type from `RibetHeckeCount`. -/
theorem cm504_endpoint_of_ribet (HR : DimensionBridge.RibetHeckeCount) :
    2 * Module.finrank ℂ (DimensionBridge.cmSubspace 504 1) + 1 <
      Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 504) :=
  cm504_endpoint_of_finrank_le ((finrank_cm_le_16_of_ribet HR).trans (by norm_num))

end

end Paper60.CharacterHeckeWork.CMScore504
