import Paper60.CharacterHeckeWork.CM570.Result
import Paper60.CharacterHeckeWork.CM540.Result
import Paper60.CharacterHeckeWork.Hecke600.Result

/-! # Stage CM600 (parent C09): the actual trivial-nebentypus CM bound at level 600

Required endpoint (`scripts/character-hecke-510/stages.json`):
`2 * Module.finrank ℂ (cmSubspace 600 1) + 1 < Analytic.genus (Gamma0 600)`.

**This module does NOT state `result`**: the unconditional endpoint is not proved (see
`HANDOFF.md`).  Everything is on the actual objects.

* `genus_600 = 97`; `endpoint_iff` (endpoint ↔ `dim CM ≤ 47`); `600 = 2³·3·5² ∈ exactLevels`.
* Score `B(600,1) = 0` (only `D ∈ {1,2,5,10}` have nonzero local product, none fundamental), so
  `RibetHeckeCount → dim CM = 0`.
* **Reusable (any `N`)**: route A (`CM510.CMRamifiedSquare`) + the 2-adic input
  (`CM504.CMTwoAdicSixteen`) give `cmSubspace N 1 = ⊥` whenever every odd `p` with `p² ∣ N` is
  `≡ 1 mod 4` and `16 ∤ N` (`cmSubspace_eq_bot_of_twoAdic`).  An odd fundamental `D` has a prime
  factor `≢ 1 mod 4`.  Applies to 600 (also 510, 570, 840).
* CM-free form of the 2-adic input: `TwoAdicNoSelfTwist → CMTwoAdicSixteen` (via CM570's
  unconditional `selfTwist_of_hasCMBy`), so `TwistLevelRamified ∧ TwoAdicNoSelfTwist → endpoint`.
* `discSet_600 = {3,4,8,15,20,24,40,120}`; `71` is inert in all eight fields; route A alone gives
  `D ∈ {4,8,20,40}`, all inert at `31`.
* **Unconditional pilots on actual forms** (`T₇`: Hecke600's `F30`, `E20` images, 14 dims;
  `T₁₇`: CM540's `E15` (`a₁₇ = 2`) and `E20` (`a₁₇ = -6`) images, 16 dims).  `T₇` is inert for
  `D ∈ {4,8,15,120}` and `T₁₇` for `D ∈ {3,20,24,40}`, which together cover `discSet 600`. -/

namespace Paper60.CharacterHeckeWork.CM600

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork Paper60.FullScanSpec
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW card_le_finrank_eigen)
open Paper60.CharacterHeckeWork.Hecke640 (E20 E20_ne_zero)

noncomputable section

/-- The stage endpoint, as a proposition (exact `stages.json` type). -/
abbrev Endpoint : Prop :=
  2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 600 1) + 1 <
    Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 600)

/-! ## 1. Genus and numerical reduction -/

theorem threshold12_600 : threshold12 600 = 1152 := by decide +kernel

/-- **`g(X₀(600)) = 97`** for the actual compact analytic curve
(index 1440, no elliptic points, 48 cusps). -/
theorem genus_600 : Analytic.genus (Gamma0 600) = 97 := by
  have h := Paper60.FullScanWork.Genus69.twelve_genus 600
  rw [threshold12_600] at h
  omega

theorem endpoint_iff :
    Endpoint ↔ Module.finrank ℂ (DimensionBridge.cmSubspace 600 1) ≤ 47 := by
  unfold Endpoint
  rw [genus_600]
  omega

theorem endpoint_of_finrank_le (h : Module.finrank ℂ (DimensionBridge.cmSubspace 600 1) ≤ 47) :
    Endpoint :=
  endpoint_iff.mpr h

theorem endpoint_of_eq_bot (h : DimensionBridge.cmSubspace 600 1 = ⊥) : Endpoint :=
  endpoint_of_finrank_le (by rw [h, finrank_bot]; norm_num)

/-! ## 2. The score `B(600, 1) = 0` and the Ribet-conditional endpoint -/

/-- `600 ∈ exactLevels`: the uniform `EpsLocalId.cm_genus_bound_of_even` does not apply. -/
theorem mem_exactLevels_600 : (600 : ℕ) ∈ Paper60.Levels.exactLevels := by decide

theorem primeFactors_600 : (600 : ℕ).primeFactors = {2, 3, 5} := by decide +kernel

/-- The local product of the scan at level 600 for the trivial code. -/
def prod600 (D : ℕ) : ℤ :=
  ∏ p ∈ ({2, 3, 5} : Finset ℕ), localWeighted p ((600 : ℕ).factorization p) D 0 false

theorem divisors_600_cert :
    ∀ D ∈ (600 : ℕ).divisors, ¬ Int.IsFundamentalDiscr (-(D : ℤ)) ∨ prod600 D = 0 := by
  decide +kernel

/-- **`paperScore 600 0 = 0`** (the trivial code). -/
theorem paperScore_600_zero : paperScore 600 (fun _ => 0) = 0 := by
  classical
  unfold paperScore
  refine Finset.sum_eq_zero fun D hD ↦ ?_
  rw [Finset.mem_filter] at hD
  rcases divisors_600_cert D hD.1 with h | h
  · exact absurd hD.2 h
  · have h' : (∏ p ∈ (600 : ℕ).primeFactors,
        localWeighted p ((600 : ℕ).factorization p) D ((fun _ => 0 : ℕ → ℕ) p) false) = 0 := by
      rw [primeFactors_600]; exact h
    rw [h', mul_zero]

/-- **`B(600, 1) = 0`** (manuscript Prop. 6.3 score), unconditional. -/
theorem B_600_one : DimensionBridge.B 600 1 = 0 := by
  rw [EpsLocalId.DB_B_eq_paperScore, CMScore504.code_one, paperScore_600_zero]

theorem isEvenChar_one : DimensionBridge.IsEvenChar (1 : (ZMod 600)ˣ →* ℂˣ) :=
  MonoidHom.one_apply _

/-- **Conditional (named Ribet hypothesis).** `dim S₂(600,1)^CM = 0`. -/
theorem finrank_cm_eq_zero_of_ribet (HR : DimensionBridge.RibetHeckeCount) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 600 1) = 0 := by
  have h := EpsLocalId.finrank_cm_le_paperScore HR 600 1 isEvenChar_one
  rw [CMScore504.code_one, paperScore_600_zero] at h
  omega

/-- **Conditional (named Ribet hypothesis).** The endpoint (`1 < 97`). -/
theorem endpoint_of_ribet (HR : DimensionBridge.RibetHeckeCount) : Endpoint :=
  endpoint_of_finrank_le (by rw [finrank_cm_eq_zero_of_ribet HR]; norm_num)

/-! ## 3. Reusable: route A + 2-adic input kill the CM space at many non-squarefree levels -/

/-- A natural number all of whose prime factors are `≡ 1 mod 4` is `≡ 1 mod 4`. -/
theorem mod_four_eq_one_of_primes (n : ℕ) (h : ∀ p, p.Prime → p ∣ n → p % 4 = 1) :
    n % 4 = 1 := by
  induction n using Nat.recOnMul with
  | zero => have := h 2 Nat.prime_two (dvd_zero 2); omega
  | one => rfl
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ha hb =>
    have h1 := ha fun p hp hpa ↦ h p hp (hpa.mul_right b)
    have h2 := hb fun p hp hpb ↦ h p hp (hpb.mul_left a)
    rw [Nat.mul_mod, h1, h2]

/-- A fundamental `-D` has a prime factor `p` with `p % 4 ≠ 1` (`D ≡ 0, 3 mod 4`). -/
theorem exists_prime_ne_one_mod_four {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    ∃ p, p.Prime ∧ p ∣ D ∧ p % 4 ≠ 1 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  exact CMScore504.not_fund_of_mod (Or.inl (mod_four_eq_one_of_primes D hcon)) hD

/-- **Reusable (any `N`).** Under route A (`CMRamifiedSquare`) and the 2-adic input
(`CMTwoAdicSixteen`), there are no trivial-nebentypus CM indices at a level `N` such that every
prime `p` with `p² ∣ N` is `2` or `≡ 1 mod 4`, and `16 ∤ N`. -/
theorem cmIndex_eq_empty_of_twoAdic (hA : CM510.CMRamifiedSquare) (h2 : CM504.CMTwoAdicSixteen)
    (N : ℕ) [NeZero N] (hsq : ∀ p, p.Prime → p ^ 2 ∣ N → p = 2 ∨ p % 4 = 1)
    (h16 : ¬ 16 ∣ N) : DimensionBridge.cmIndex N 1 = ∅ := by
  ext ⟨⟨⟨M, d⟩, hdM⟩, g⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hind, D, hD, hcm⟩
  have hMN : (M : ℕ) ∣ N := dvd_of_mul_left_dvd hdM
  have hχ := CM510.trivChar_of_induces g hMN hind
  by_cases h2D : 2 ∣ D
  · exact h16 ((h2 (M : ℕ) g D hD hχ hcm h2D).trans hMN)
  · obtain ⟨p, hp, hpD, hp4⟩ := exists_prime_ne_one_mod_four hD
    rcases hsq p hp ((hA (M : ℕ) g D hD hχ hcm p hp hpD).trans hMN) with rfl | h
    · exact h2D hpD
    · exact hp4 h

theorem cmSubspace_eq_bot_of_twoAdic (hA : CM510.CMRamifiedSquare) (h2 : CM504.CMTwoAdicSixteen)
    (N : ℕ) [NeZero N] (hsq : ∀ p, p.Prime → p ^ 2 ∣ N → p = 2 ∨ p % 4 = 1)
    (h16 : ¬ 16 ∣ N) : DimensionBridge.cmSubspace N 1 = ⊥ := by
  rw [DimensionBridge.cmSubspace, cmIndex_eq_empty_of_twoAdic hA h2 N hsq h16, Set.image_empty,
    Submodule.span_empty]

theorem prime_sq_dvd_600 {p : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ 600) : p = 2 ∨ p = 5 := by
  have hp600 : p ∈ (600 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans h, by norm_num⟩
  rw [primeFactors_600] at hp600
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp600
  rcases hp600 with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd h (by decide)
  · exact Or.inr rfl

theorem sq_hyp_600 : ∀ p, p.Prime → p ^ 2 ∣ 600 → p = 2 ∨ p % 4 = 1 := by
  intro p hp h
  rcases prime_sq_dvd_600 hp h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem not_sixteen_dvd_600 : ¬ 16 ∣ (600 : ℕ) := by decide

/-- **Route A + 2-adic at 600**: `S₂(600,1)^CM = ⊥`. -/
theorem cmSubspace_600_eq_bot (hA : CM510.CMRamifiedSquare) (h2 : CM504.CMTwoAdicSixteen) :
    DimensionBridge.cmSubspace 600 1 = ⊥ :=
  cmSubspace_eq_bot_of_twoAdic hA h2 600 sq_hyp_600 not_sixteen_dvd_600

theorem endpoint_of_local (hA : CM510.CMRamifiedSquare) (h2 : CM504.CMTwoAdicSixteen) :
    Endpoint :=
  endpoint_of_eq_bot (cmSubspace_600_eq_bot hA h2)

/-- **CM-free 2-adic input (NOT proved).** A trivial-nebentypus newform of level `M` with
`16 ∤ M` is not a self-twist by `ε_D = (-D/·)` when `2 ∣ D`.  (Locally: a self-twist is dihedral
from the ramified `K₂`, with `a(π₂) = d(K₂) + f(ψ) ≥ 2 + 3`.) -/
def TwoAdicNoSelfTwist : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2) (D : ℕ) [NeZero D]
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))), g.χ = 1 → 2 ∣ D → ¬ 16 ∣ M →
      ¬ (M = g.primitiveTwistLevel (CM570.cmChar hD) ∧
        ⇑g.toCuspForm = ⇑(g.primitiveTwist (CM570.cmChar hD)).toCuspForm)

/-- `TwoAdicNoSelfTwist → CMTwoAdicSixteen`, via the unconditional self-twist bridge. -/
theorem twoAdicSixteen_of_noSelfTwist (h : TwoAdicNoSelfTwist) : CM504.CMTwoAdicSixteen := by
  intro M _ g D hD hχ hcm h2D
  have := CM570.neZero_of_fundamental hD
  by_contra h16
  exact h M g D hD hχ h2D h16 (CM570.selfTwist_of_hasCMBy g hD hχ hcm)

/-- **Both inputs CM-free**: `TwistLevelRamified ∧ TwoAdicNoSelfTwist → endpoint`. -/
theorem endpoint_of_twistLevel_twoAdic (hT : CM570.TwistLevelRamified)
    (h2 : TwoAdicNoSelfTwist) : Endpoint :=
  endpoint_of_local (CM570.ramifiedSquare_of_twistLevel hT) (twoAdicSixteen_of_noSelfTwist h2)

/-- Route B of CM510 plus the 2-adic input. -/
theorem endpoint_of_localType (hS : CM510.CMSupport) (hV : CM510.CMRamifiedVanishing)
    (hB : CM510.BadPrimeNonvanishing) (h2 : CM504.CMTwoAdicSixteen) : Endpoint :=
  endpoint_of_local (CM510.sq_dvd_of_routeB hS hV hB) h2

/-! ## 4. Discriminants at 600 and inert primes -/

theorem discSet_600 : DimensionBridge.discSet 600 = {3, 4, 8, 15, 20, 24, 40, 120} := by
  have h : (600 : ℕ).divisors.filter (fun D : ℕ ↦ Int.IsFundamentalDiscr (-(D : ℤ))) =
      {3, 4, 8, 15, 20, 24, 40, 120} := by decide +kernel
  rw [← h]
  ext D
  simp [DimensionBridge.mem_discSet]

abbrev GoodQ := {q : ℕ // q.Prime ∧ Nat.Coprime q 600}

def q7 : GoodQ := ⟨7, by norm_num, by norm_num⟩
def q17 : GoodQ := ⟨17, by norm_num, by norm_num⟩
def q31 : GoodQ := ⟨31, by norm_num, by norm_num⟩
def q71 : GoodQ := ⟨71, by norm_num, by norm_num⟩

abbrev S1N := CuspForm ((Gamma1 600).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2

/-- The kernel of the single actual operator `T_q` on `S₂(Γ₁(600))`. -/
abbrev kernelQ (q : GoodQ) : Submodule ℂ S1N :=
  ⨅ q' ∈ ({q} : Finset GoodQ), LinearMap.ker (DimensionBridge.lrEndFamily 600 2 (Sum.inr q'))

/-- A block `CM_D` lies in `S₂(600,1) ∩ ker T_q` whenever `q` is inert in `ℚ(√-D)`
(unconditional, CMInertKernel). -/
theorem block_le_kernelQ (q : GoodQ) (D : ℕ) (h : kroneckerSym (-((D : ℕ) : ℤ)) q.val = -1) :
    DimensionBridge.cmSubspaceBy 600 1 D ≤ DimensionBridge.actualSpace 600 1 ⊓ kernelQ q := by
  refine CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 600 1 D {q} ?_
  intro q' hq'
  rw [Finset.mem_singleton.mp hq']
  exact h

/-- `7` is inert for `D ∈ {4, 8, 15, 120}`. -/
theorem inert7 : ∀ D ∈ ({4, 8, 15, 120} : Finset ℕ), kroneckerSym (-((D : ℕ) : ℤ)) 7 = -1 := by
  decide +kernel

/-- `17` is inert for `D ∈ {3, 20, 24, 40}`. -/
theorem inert17 : ∀ D ∈ ({3, 20, 24, 40} : Finset ℕ), kroneckerSym (-((D : ℕ) : ℤ)) 17 = -1 := by
  decide +kernel

/-- `31` is inert for `D ∈ {4, 8, 20, 40}` (the route-A discriminants). -/
theorem inert31 : ∀ D ∈ ({4, 8, 20, 40} : Finset ℕ), kroneckerSym (-((D : ℕ) : ℤ)) 31 = -1 := by
  decide +kernel

/-- `71` is inert for every `D ∈ discSet 600`. -/
theorem inert71 : ∀ D ∈ ({3, 4, 8, 15, 20, 24, 40, 120} : Finset ℕ),
    kroneckerSym (-((D : ℕ) : ℤ)) 71 = -1 := by
  decide +kernel

/-- `7` splits in `ℚ(√-3)`, `ℚ(√-5)`, `ℚ(√-6)`, `ℚ(√-10)`; `17` splits in `ℚ(i)`, `ℚ(√-2)`,
`ℚ(√-15)`, `ℚ(√-30)`: neither prime alone sees all of `discSet 600`. -/
theorem split7_17 :
    (∀ D ∈ ({3, 20, 24, 40} : Finset ℕ), kroneckerSym (-((D : ℕ) : ℤ)) 7 = 1) ∧
    (∀ D ∈ ({4, 8, 15, 120} : Finset ℕ), kroneckerSym (-((D : ℕ) : ℤ)) 17 = 1) := by
  constructor <;> decide +kernel

/-! ### Support route: `Support600` (CMResidualSupport at 600) -/

abbrev Support600 : Prop :=
  ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) →
    ∀ x ∈ DimensionBridge.cmIndexBy 600 1 D, D ∣ 600

theorem support600_of_cmSupport (hS : CM510.CMSupport) : Support600 := by
  rintro D hD ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, hcm⟩
  have hMN : (M : ℕ) ∣ 600 := dvd_of_mul_left_dvd hdM
  exact (hS M g D hD (CM510.trivChar_of_induces g hMN hind) hcm).trans hMN

/-- **Support alone**: `S₂(600,1)^CM ⊆ S₂(600,1) ∩ ker T₇₁`. -/
theorem cmSubspace_600_le_kernel71 (hsupp : Support600) :
    DimensionBridge.cmSubspace 600 1 ≤ DimensionBridge.actualSpace 600 1 ⊓ kernelQ q71 := by
  refine (CMResidualKernelBound.cmSubspace_le_biSup 600 1 hsupp).trans (iSup₂_le ?_)
  intro D hD
  rw [discSet_600] at hD
  exact block_le_kernelQ q71 D (inert71 D hD)

/-- **Support alone, two primes**:
`S₂(600,1)^CM ⊆ (S₂(600,1) ∩ ker T₇) ⊔ (S₂(600,1) ∩ ker T₁₇)`. -/
theorem cmSubspace_600_le_kernel7_sup_kernel17 (hsupp : Support600) :
    DimensionBridge.cmSubspace 600 1 ≤
      (DimensionBridge.actualSpace 600 1 ⊓ kernelQ q7) ⊔
        (DimensionBridge.actualSpace 600 1 ⊓ kernelQ q17) := by
  refine (CMResidualKernelBound.cmSubspace_le_biSup 600 1 hsupp).trans (iSup₂_le ?_)
  intro D hD
  rw [discSet_600] at hD
  have : D ∈ ({4, 8, 15, 120} : Finset ℕ) ∨ D ∈ ({3, 20, 24, 40} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD ⊢
    omega
  rcases this with h | h
  · exact (block_le_kernelQ q7 D (inert7 D h)).trans le_sup_left
  · exact (block_le_kernelQ q17 D (inert17 D h)).trans le_sup_right

/-! ### Route A alone: `D ∈ {4, 8, 20, 40}` -/

theorem not_twentyfive_dvd_of_fundamental {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    ¬ 25 ∣ D := by
  rintro ⟨k, rfl⟩
  exact hD.2.2 5 Nat.prime_five ⟨2, rfl⟩ ⟨-(k : ℤ), by push_cast; ring⟩

/-- A fundamental `-D` whose prime factors lie in `{2, 5}` has `D ∣ 40`. -/
theorem dvd_40_of_fundamental {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hp : ∀ p, p.Prime → p ∣ D → p = 2 ∨ p = 5) : D ∣ 40 := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hD.ne_zero (by simp)
  refine (Nat.factorization_prime_le_iff_dvd hD0 (by norm_num)).mp fun p hpp ↦ ?_
  by_cases hpD : p ∣ D
  · rcases hp p hpp hpD with rfl | rfl
    · have h1 : ¬ 4 ≤ D.factorization 2 := fun h ↦
        CM504.not_sixteen_dvd_of_fundamental hD
          ((Nat.prime_two.pow_dvd_iff_le_factorization hD0).mpr h)
      have h2 : 3 ≤ (40 : ℕ).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      omega
    · have h1 : ¬ 2 ≤ D.factorization 5 := fun h ↦
        not_twentyfive_dvd_of_fundamental hD
          ((Nat.prime_five.pow_dvd_iff_le_factorization hD0).mpr h)
      have h2 : 1 ≤ (40 : ℕ).factorization 5 :=
        (Nat.prime_five.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpD]
    exact Nat.zero_le _

theorem mem_of_dvd_40 {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (h40 : D ∣ 40) :
    D ∈ ({4, 8, 20, 40} : Finset ℕ) := by
  have key : ∀ E ∈ (40 : ℕ).divisors,
      (E % 4 = 1 ∨ E % 4 = 2) ∨ E ∈ ({4, 8, 20, 40} : Finset ℕ) := by decide
  rcases key D (Nat.mem_divisors.mpr ⟨h40, by norm_num⟩) with h | h
  · exact absurd hD (CMScore504.not_fund_of_mod h)
  · exact h

/-- **Route A at 600.** A trivial-nebentypus CM newform of level `M ∣ 600` has CM discriminant
`D ∈ {4, 8, 20, 40}`, given `CM510.CMRamifiedSquare` (no 2-adic input). -/
theorem disc_mem_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) {M : ℕ} [NeZero M]
    (g : Newform M 2) (hM : M ∣ 600) (hχ : g.χ = 1) {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hcm : DimensionBridge.HasCMBy g D) :
    D ∈ ({4, 8, 20, 40} : Finset ℕ) :=
  mem_of_dvd_40 hD (dvd_40_of_fundamental hD fun p hp hpD ↦
    prime_sq_dvd_600 hp ((hA M g D hD hχ hcm p hp hpD).trans hM))

/-- Route A gives `Support600`. -/
theorem support600_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) : Support600 := by
  rintro D hD ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, hcm⟩
  have hMN : (M : ℕ) ∣ 600 := dvd_of_mul_left_dvd hdM
  have h := disc_mem_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

/-- **Route A alone**: `S₂(600,1)^CM ⊆ S₂(600,1) ∩ ker T₃₁`. -/
theorem cmSubspace_600_le_kernel31 (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmSubspace 600 1 ≤ DimensionBridge.actualSpace 600 1 ⊓ kernelQ q31 := by
  unfold DimensionBridge.cmSubspace
  rw [Submodule.span_le]
  rintro _ ⟨⟨⟨⟨M, d⟩, hdM⟩, g⟩, ⟨hind, D, hD, hcm⟩, rfl⟩
  have hMN : (M : ℕ) ∣ 600 := dvd_of_mul_left_dvd hdM
  have h := disc_mem_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm
  exact block_le_kernelQ q31 D (inert31 D h) (Submodule.subset_span ⟨_, ⟨hind, hcm⟩, rfl⟩)

/-! ## 5. Unconditional pilots on actual forms -/

/-- Hecke600's `(-4)`- and `2`-eigenspaces of `T₇` on `S₂(Γ₀(600))` (`F30`, `E20` images). -/
abbrev pilot7W : Submodule ℂ (SH (Gamma0 600)) := eigenW 600 7 (-4 : ℂ) ⊔ eigenW 600 7 (2 : ℂ)

theorem fourteen_le_finrank_pilot7W : 14 ≤ Module.finrank ℂ pilot7W := by
  rw [← CM567.Gamma0Bridge.finrank_sup_eigen 600 7 (by norm_num : (-4 : ℂ) ≠ 2)]
  have h1 := Hecke600.six_le_finrank_eigen600_neg4
  have h2 := Hecke600.eight_le_finrank_eigen600_two
  omega

theorem pilot7W_disjoint_ker : Disjoint pilot7W (LinearMap.ker (heckeGamma0 600 7)) :=
  CM567.Gamma0Bridge.disjoint_ker_sup_eigen 600 7 (by norm_num) (by norm_num) (by norm_num)

/-- **Unconditional pilot (T₇)**: `dim(S₂(600,1) ∩ ker T₇) + 14 ≤ dim S₂(Γ₀(600))`. -/
theorem pilot7_kernel_add_fourteen_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 600 1 ⊓ kernelQ q7 : Submodule ℂ _) + 14 ≤
      Module.finrank ℂ (SH (Gamma0 600)) :=
  le_trans (Nat.add_le_add_left fourteen_le_finrank_pilot7W _)
    (CM567.Gamma0Bridge.finrank_kernel_add_le 600 {q7} q7 (Finset.mem_singleton_self _) pilot7W
      pilot7W_disjoint_ker)

theorem card_divisors_600_15 : (600 / 15 : ℕ).divisors.card = 8 := by decide

/-- The `2`-eigenspace of `T₁₇` on `S₂(Γ₀(600))` has dim `≥ 8` (`E15(dτ)`, `d ∣ 40`). -/
theorem eight_le_finrank_eigen600_T17_two : 8 ≤ Module.finrank ℂ (eigenW 600 17 (2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 600) (by norm_num : 15 ∣ 600) (p := 17) (by norm_num)
    (by norm_num) CM540.E15_ne_zero CM540.T17_E15
  rw [card_divisors_600_15] at h
  exact h

/-- The `-6`-eigenspace of `T₁₇` on `S₂(Γ₀(600))` has dim `≥ 8` (`E20(dτ)`, `d ∣ 30`). -/
theorem eight_le_finrank_eigen600_T17_neg6 : 8 ≤ Module.finrank ℂ (eigenW 600 17 (-6 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 600) Hecke600.dvd_20_600 (p := 17) (by norm_num)
    (by norm_num) E20_ne_zero CM540.T17_E20
  rw [Hecke600.card_divisors_600_20] at h
  exact h

abbrev pilot17W : Submodule ℂ (SH (Gamma0 600)) :=
  eigenW 600 17 (2 : ℂ) ⊔ eigenW 600 17 (-6 : ℂ)

theorem sixteen_le_finrank_pilot17W : 16 ≤ Module.finrank ℂ pilot17W := by
  rw [← CM567.Gamma0Bridge.finrank_sup_eigen 600 17 (by norm_num : (2 : ℂ) ≠ -6)]
  have h1 := eight_le_finrank_eigen600_T17_two
  have h2 := eight_le_finrank_eigen600_T17_neg6
  omega

theorem pilot17W_disjoint_ker : Disjoint pilot17W (LinearMap.ker (heckeGamma0 600 17)) :=
  CM567.Gamma0Bridge.disjoint_ker_sup_eigen 600 17 (by norm_num) (by norm_num) (by norm_num)

/-- **Unconditional pilot (T₁₇)**: `dim(S₂(600,1) ∩ ker T₁₇) + 16 ≤ dim S₂(Γ₀(600))`. -/
theorem pilot17_kernel_add_sixteen_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 600 1 ⊓ kernelQ q17 : Submodule ℂ _) + 16 ≤
      Module.finrank ℂ (SH (Gamma0 600)) :=
  le_trans (Nat.add_le_add_left sixteen_le_finrank_pilot17W _)
    (CM567.Gamma0Bridge.finrank_kernel_add_le 600 {q17} q17 (Finset.mem_singleton_self _)
      pilot17W pilot17W_disjoint_ker)

/-- **Unconditional**: `dim(CM₄ ⊔ CM₈ ⊔ CM₁₅ ⊔ CM₁₂₀) + 14 ≤ dim S₂(Γ₀(600))`. -/
theorem cm_4_8_15_120_add_fourteen_le :
    Module.finrank ℂ (DimensionBridge.cmSubspaceBy 600 1 4 ⊔ DimensionBridge.cmSubspaceBy 600 1 8 ⊔
        DimensionBridge.cmSubspaceBy 600 1 15 ⊔ DimensionBridge.cmSubspaceBy 600 1 120 :
        Submodule ℂ _) + 14 ≤ Module.finrank ℂ (SH (Gamma0 600)) := by
  have hb : ∀ D ∈ ({4, 8, 15, 120} : Finset ℕ), DimensionBridge.cmSubspaceBy 600 1 D ≤
      DimensionBridge.actualSpace 600 1 ⊓ kernelQ q7 := fun D h ↦ block_le_kernelQ q7 D (inert7 D h)
  refine le_trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) 14)
    pilot7_kernel_add_fourteen_le
  exact sup_le (sup_le (sup_le (hb 4 (by decide)) (hb 8 (by decide))) (hb 15 (by decide)))
    (hb 120 (by decide))

/-- **Unconditional**: `dim(CM₃ ⊔ CM₂₀ ⊔ CM₂₄ ⊔ CM₄₀) + 16 ≤ dim S₂(Γ₀(600))`. -/
theorem cm_3_20_24_40_add_sixteen_le :
    Module.finrank ℂ (DimensionBridge.cmSubspaceBy 600 1 3 ⊔ DimensionBridge.cmSubspaceBy 600 1 20 ⊔
        DimensionBridge.cmSubspaceBy 600 1 24 ⊔ DimensionBridge.cmSubspaceBy 600 1 40 :
        Submodule ℂ _) + 16 ≤ Module.finrank ℂ (SH (Gamma0 600)) := by
  have hb : ∀ D ∈ ({3, 20, 24, 40} : Finset ℕ), DimensionBridge.cmSubspaceBy 600 1 D ≤
      DimensionBridge.actualSpace 600 1 ⊓ kernelQ q17 :=
    fun D h ↦ block_le_kernelQ q17 D (inert17 D h)
  refine le_trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) 16)
    pilot17_kernel_add_sixteen_le
  exact sup_le (sup_le (sup_le (hb 3 (by decide)) (hb 20 (by decide))) (hb 24 (by decide)))
    (hb 40 (by decide))

/-- **Support alone + both pilots**: `dim CM + 30 ≤ 2 · dim S₂(Γ₀(600))`. -/
theorem finrank_cm_add_thirty_le_of_support (hsupp : Support600) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 600 1) + 30 ≤
      2 * Module.finrank ℂ (SH (Gamma0 600)) := by
  have h := (Submodule.finrank_mono (cmSubspace_600_le_kernel7_sup_kernel17 hsupp)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h7 := pilot7_kernel_add_fourteen_le
  have h17 := pilot17_kernel_add_sixteen_le
  omega

/-! ## 6. Conditional complement routes (all hypotheses named) -/

/-- **Support route (one prime).** `Support600`, `dim S₂(Γ₀(600)) ≤ 97` and a `50`-dimensional
subspace of `S₂(Γ₀(600))` meeting `ker T₇₁` trivially give the endpoint. -/
theorem endpoint_of_support_dim_complement (hsupp : Support600)
    (hdim : CM504.CuspDimLeGenus 600) (W₀ : Submodule ℂ (SH (Gamma0 600)))
    (hd : Disjoint W₀ (LinearMap.ker (heckeGamma0 600 71)))
    (h50 : 50 ≤ Module.finrank ℂ W₀) : Endpoint := by
  have h : Module.finrank ℂ (DimensionBridge.actualSpace 600 1 ⊓ kernelQ q71 : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 600)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 600 {q71} q71 (Finset.mem_singleton_self _) W₀ hd
  have h97 : Module.finrank ℂ (SH (Gamma0 600)) ≤ 97 := genus_600 ▸ hdim
  exact endpoint_of_finrank_le
    ((Submodule.finrank_mono (cmSubspace_600_le_kernel71 hsupp)).trans (by omega))

/-- **Support route (two primes, extends the pilots).** Complements `W₇`, `W₁₇` for `T₇` and
`T₁₇` with `dim W₇ + dim W₁₇ ≥ 147` suffice. -/
theorem endpoint_of_support_two_complements (hsupp : Support600)
    (hdim : CM504.CuspDimLeGenus 600) (W₇ W₁₇ : Submodule ℂ (SH (Gamma0 600)))
    (hd7 : Disjoint W₇ (LinearMap.ker (heckeGamma0 600 7)))
    (hd17 : Disjoint W₁₇ (LinearMap.ker (heckeGamma0 600 17)))
    (h147 : 147 ≤ Module.finrank ℂ W₇ + Module.finrank ℂ W₁₇) : Endpoint := by
  have h := (Submodule.finrank_mono (cmSubspace_600_le_kernel7_sup_kernel17 hsupp)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h7 : Module.finrank ℂ (DimensionBridge.actualSpace 600 1 ⊓ kernelQ q7 : Submodule ℂ _) +
      Module.finrank ℂ W₇ ≤ Module.finrank ℂ (SH (Gamma0 600)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 600 {q7} q7 (Finset.mem_singleton_self _) W₇ hd7
  have h17 : Module.finrank ℂ (DimensionBridge.actualSpace 600 1 ⊓ kernelQ q17 : Submodule ℂ _) +
      Module.finrank ℂ W₁₇ ≤ Module.finrank ℂ (SH (Gamma0 600)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 600 {q17} q17 (Finset.mem_singleton_self _) W₁₇ hd17
  have h97 : Module.finrank ℂ (SH (Gamma0 600)) ≤ 97 := genus_600 ▸ hdim
  exact endpoint_of_finrank_le (by omega)

/-- **Route A route (no 2-adic input).** `CMRamifiedSquare`, `dim S₂(Γ₀(600)) ≤ 97` and a
`50`-dimensional subspace meeting `ker T₃₁` trivially give the endpoint. -/
theorem endpoint_of_ramifiedSquare_dim_complement (hA : CM510.CMRamifiedSquare)
    (hdim : CM504.CuspDimLeGenus 600) (W₀ : Submodule ℂ (SH (Gamma0 600)))
    (hd : Disjoint W₀ (LinearMap.ker (heckeGamma0 600 31)))
    (h50 : 50 ≤ Module.finrank ℂ W₀) : Endpoint := by
  have h : Module.finrank ℂ (DimensionBridge.actualSpace 600 1 ⊓ kernelQ q31 : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 600)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 600 {q31} q31 (Finset.mem_singleton_self _) W₀ hd
  have h97 : Module.finrank ℂ (SH (Gamma0 600)) ≤ 97 := genus_600 ▸ hdim
  exact endpoint_of_finrank_le
    ((Submodule.finrank_mono (cmSubspace_600_le_kernel31 hA)).trans (by omega))

end

end Paper60.CharacterHeckeWork.CM600
