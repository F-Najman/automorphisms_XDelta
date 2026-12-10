import Paper60.CharacterHeckeWork.CM600.Result
import Paper60.CharacterHeckeWork.Hecke504.Result

/-! # Stage CM840 (parent C09): the actual trivial-nebentypus CM bound at level 840

Required endpoint (`scripts/character-hecke-510/stages.json`):
`2 * Module.finrank ℂ (cmSubspace 840 1) + 1 < Analytic.genus (Gamma0 840)`.

**This module does NOT state `result`**: the unconditional endpoint is not proved (see
`HANDOFF.md`).  Everything is on the actual objects.

* `genus_840 = 177` (index 2304, no elliptic points, 32 cusps); `endpoint_iff` (↔ `dim CM ≤ 87`).
* `840 = 2³·3·5·7 ∉ exactLevels`.  Score `B(840,1) = 0` (nonzero local products only at the
  non-fundamental `D = 1, 2`), so `RibetHeckeCount → dim CM = 0`.
* `discSet 840` has 16 elements; `311` is inert in all of them (support route).
* Route A + the 2-adic input give `cmSubspace 840 1 = ⊥` (`CM600.cmSubspace_eq_bot_of_twoAdic`);
  route A alone gives `D ∈ {4, 8}`.
* **Unconditional pilots on actual forms.**  `T₁₃`: 34 dims (15a, 42a, 14a, 20a images with
  `a₁₃ = -2, 6, -4, 2`); `T₁₁`: 14 dims (15a and 42a, both `a₁₁ = -4`, separated by `T₁₃`).

§0 re-proves (verbatim from `CM630/Result.lean`, whose olean is not built and which this stage may
not build) the certificates `T13_E15`, `T11_F42` and `card_le_finrank_eigen2`, and adds the new
certificate `T13_E20`.  §0' (`CM840.Eigen`) is a reusable any-level lemma set: distinct
`T_p`-eigenspaces are independent (Mathlib `Module.End.eigenspaces_iSupIndep`), so four of them
have additive dimension and their sum meets `ker T_p` trivially when all eigenvalues are nonzero. -/

namespace Paper60.CharacterHeckeWork.CM840

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeff_hecke coeffLin coeffLin_apply)
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW V hecke_V linearIndependent_V
  dvd_of_mem_divisors_div)
open scoped MatrixGroups ModularForm UpperHalfPlane

/-! ## 0. Hecke eigen-certificates (Sturm bound + kernel jet check) -/

/-- The `T_ℓ`-relation with eigenvalue `c` through the bound `B`, on one jet. -/
def HeckeRel (ℓ B : ℕ) (c : ℤ) (a : List ℤ) : Prop :=
  ∀ n : Fin (B + 1), a.getD (ℓ * n) 0 + (if ℓ ∣ (n : ℕ) then (ℓ : ℤ) * a.getD (n / ℓ) 0 else 0) =
    c * a.getD n 0

instance (ℓ B : ℕ) (c : ℤ) (a : List ℤ) : Decidable (HeckeRel ℓ B c a) := by
  unfold HeckeRel; infer_instance

/-- The `T_ℓ`-relation with eigenvalue `c` through the bound `B`, on a difference of two jets. -/
def HeckeRel2 (ℓ B : ℕ) (c : ℤ) (a a' : List ℤ) : Prop :=
  ∀ n : Fin (B + 1), (a.getD (ℓ * n) 0 - a'.getD (ℓ * n) 0) +
      (if ℓ ∣ (n : ℕ) then (ℓ : ℤ) * (a.getD (n / ℓ) 0 - a'.getD (n / ℓ) 0) else 0) =
    c * (a.getD n 0 - a'.getD n 0)

instance (ℓ B : ℕ) (c : ℤ) (a a' : List ℤ) : Decidable (HeckeRel2 ℓ B c a a') := by
  unfold HeckeRel2; infer_instance

theorem hecke13_jet15 : HeckeRel 13 4 (-2) CM540.jet15 := by decide +kernel

theorem hecke11_jet42 : HeckeRel2 11 16 (-4) Hecke504.jetA Hecke504.jetB := by decide +kernel

/-- New: the `T₁₃`-relation for `η(2τ)²η(10τ)²` (20a, `a₁₃ = 2`) through the Sturm bound `6`
of `Γ₀(20)`; it uses coefficients through `q⁷⁸ < q¹¹⁷`. -/
theorem hecke13_jet20 : HeckeRel 13 6 2 Hecke640.jet20 := by decide +kernel

/-- **`T₁₃ E15 = -2 E15`** on the actual `S₂(Γ₀(15))` (as in CM630). -/
theorem T13_E15 : heckeGamma0 15 13 CM540.E15 = (-2 : ℂ) • CM540.E15 := by
  apply CM540.eq_of_coeff15
  intro n hn
  rw [← coeffLin_apply 15 n ((-2 : ℂ) • CM540.E15), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), CM540.coeff_E15 (n := 13 * n) (by omega),
    CM540.coeff_E15 (n := n) (by omega), CM540.coeff_E15 (n := n / 13) (by omega)]
  have hk := hecke13_jet15 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h13
  · simp only [h13, ite_true] at hk
    exact_mod_cast hk
  · simp only [h13, ite_false] at hk
    exact_mod_cast hk

/-- **`T₁₁ F42 = -4 F42`** on the actual `S₂(Γ₀(42))` (as in CM630). -/
theorem T11_F42 : heckeGamma0 42 11 Hecke504.F42 = (-4 : ℂ) • Hecke504.F42 := by
  apply Hecke504.eq_of_coeff42
  intro n hn
  rw [← coeffLin_apply 42 n ((-4 : ℂ) • Hecke504.F42), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), Hecke504.coeff_F42 (n := 11 * n) (by omega),
    Hecke504.coeff_F42 (n := n) (by omega), Hecke504.coeff_F42 (n := n / 11) (by omega)]
  have hk := hecke11_jet42 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h11
  · simp only [h11, ite_true] at hk
    exact_mod_cast hk
  · simp only [h11, ite_false] at hk
    exact_mod_cast hk

/-- **New: `T₁₃ E20 = 2 E20`** on the actual `S₂(Γ₀(20))` (`E20 = η(2τ)²η(10τ)²`, Hecke640). -/
theorem T13_E20 : heckeGamma0 20 13 Hecke640.E20 = (2 : ℂ) • Hecke640.E20 := by
  apply Hecke640.eq_of_coeff20
  intro n hn
  rw [← coeffLin_apply 20 n ((2 : ℂ) • Hecke640.E20), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), Hecke640.coeff_E20 (n := 13 * n) (by omega),
    Hecke640.coeff_E20 (n := n) (by omega), Hecke640.coeff_E20 (n := n / 13) (by omega)]
  have hk := hecke13_jet20 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h13
  · simp only [h13, ite_true] at hk
    exact_mod_cast hk
  · simp only [h13, ite_false] at hk
    exact_mod_cast hk

noncomputable section

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- **Joint degeneracy multiplicity (any level; as in CM630).** A nonzero simultaneous
eigenform at level `M ∣ N` gives `τ(N/M)` independent images in `eigenW N p a ⊓ eigenW N q b`. -/
theorem card_le_finrank_eigen2 (hMN : M ∣ N) {p q : ℕ} [NeZero p] [NeZero q] (hp : p.Prime)
    (hpN : p.Coprime N) (hq : q.Prime) (hqN : q.Coprime N) {f : SH (Gamma0 M)} (hf : f ≠ 0)
    {a b : ℂ} (hTf : heckeGamma0 M p f = a • f) (hSf : heckeGamma0 M q f = b • f) :
    (N / M).divisors.card ≤ Module.finrank ℂ (eigenW N p a ⊓ eigenW N q b : Submodule ℂ _) := by
  have hmem : ∀ d : (N / M).divisors,
      V (d : ℕ) (dvd_of_mem_divisors_div hMN d) f ∈ (eigenW N p a ⊓ eigenW N q b) := fun d ↦ by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, mem_eigenW, hecke_V _ _ hp hpN, hTf, map_smul]
    · rw [SetLike.mem_coe, mem_eigenW, hecke_V _ _ hq hqN, hSf, map_smul]
  let w : (N / M).divisors → (eigenW N p a ⊓ eigenW N q b : Submodule ℂ _) := fun d ↦ ⟨_, hmem d⟩
  have hw : LinearIndependent ℂ w :=
    LinearIndependent.of_comp (v := w) (eigenW N p a ⊓ eigenW N q b).subtype
      (linearIndependent_V hMN hf)
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  simpa using hw.fintype_card_le_finrank

end

end Paper60.CharacterHeckeWork.CM840

/-! ## 0'. Reusable: independence of distinct `T_p`-eigenspaces on `S₂(Γ₀(N))` (any `N`, `p`) -/

namespace Paper60.CharacterHeckeWork.CM840.Eigen

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW)

noncomputable section

variable (N : ℕ) [NeZero N] (p : ℕ) [NeZero p]

theorem eigenW_eq_eigenspace (a : ℂ) :
    eigenW N p a = Module.End.eigenspace (heckeGamma0 N p) a := by
  ext f
  rw [mem_eigenW, Module.End.mem_eigenspace_iff]

/-- The family `a ↦ eigenW N p a` is supremum-independent. -/
theorem iSupIndep_eigenW : iSupIndep (eigenW N p) := by
  have h : eigenW N p = Module.End.eigenspace (heckeGamma0 N p) :=
    funext (eigenW_eq_eigenspace N p)
  rw [h]
  exact Module.End.eigenspaces_iSupIndep _

theorem ker_eq_eigenW_zero : LinearMap.ker (heckeGamma0 N p) = eigenW N p 0 := by
  ext f
  rw [LinearMap.mem_ker, mem_eigenW, zero_smul]

theorem finrank_sup_of_disjoint {X Y : Submodule ℂ (SH (Gamma0 N))} (h : Disjoint X Y) :
    Module.finrank ℂ (X ⊔ Y : Submodule ℂ _) = Module.finrank ℂ X + Module.finrank ℂ Y := by
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, h.eq_bot, finrank_bot, add_zero]

variable {N p}

theorem disjoint_eigen_one {a b : ℂ} (h : b ≠ a) : Disjoint (eigenW N p b) (eigenW N p a) :=
  (iSupIndep_eigenW N p).pairwiseDisjoint h

theorem disjoint_eigen_two {a b c : ℂ} (ha : c ≠ a) (hb : c ≠ b) :
    Disjoint (eigenW N p c) (eigenW N p a ⊔ eigenW N p b) := by
  have h := (iSupIndep_eigenW N p).disjoint_biSup (x := c) (y := {a, b}) (by simp [ha, hb])
  rwa [iSup_pair] at h

theorem disjoint_eigen_three {a b c d : ℂ} (ha : d ≠ a) (hb : d ≠ b) (hc : d ≠ c) :
    Disjoint (eigenW N p d) (eigenW N p a ⊔ eigenW N p b ⊔ eigenW N p c) := by
  have h := (iSupIndep_eigenW N p).disjoint_biSup (x := d) (y := {a, b, c})
    (by simp [ha, hb, hc])
  rwa [iSup_insert, iSup_pair, ← sup_assoc] at h

/-- **Four distinct eigenvalues: dimensions add.** -/
theorem finrank_eigen_sup4 {a b c d : ℂ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Module.finrank ℂ (eigenW N p a ⊔ eigenW N p b ⊔ eigenW N p c ⊔ eigenW N p d :
        Submodule ℂ _) =
      Module.finrank ℂ (eigenW N p a) + Module.finrank ℂ (eigenW N p b) +
        Module.finrank ℂ (eigenW N p c) + Module.finrank ℂ (eigenW N p d) := by
  rw [finrank_sup_of_disjoint N (disjoint_eigen_three had.symm hbd.symm hcd.symm).symm,
    finrank_sup_of_disjoint N (disjoint_eigen_two hac.symm hbc.symm).symm,
    finrank_sup_of_disjoint N (disjoint_eigen_one hab.symm).symm]

/-- **Four nonzero eigenvalues: the sum meets `ker T_p` trivially.** -/
theorem disjoint_ker_eigen_sup4 {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    Disjoint (eigenW N p a ⊔ eigenW N p b ⊔ eigenW N p c ⊔ eigenW N p d : Submodule ℂ _)
      (LinearMap.ker (heckeGamma0 N p)) := by
  rw [ker_eq_eigenW_zero]
  have h := (iSupIndep_eigenW N p).disjoint_biSup (x := 0) (y := {a, b, c, d})
    (by simp [ha.symm, hb.symm, hc.symm, hd.symm])
  rw [iSup_insert, iSup_insert, iSup_pair] at h
  simpa only [sup_assoc] using h.symm

/-- A subspace of a nonzero eigenspace meets `ker T_p` trivially. -/
theorem disjoint_ker_of_le_eigen {a : ℂ} (ha : a ≠ 0) {X : Submodule ℂ (SH (Gamma0 N))}
    (hX : X ≤ eigenW N p a) : Disjoint X (LinearMap.ker (heckeGamma0 N p)) := by
  rw [ker_eq_eigenW_zero]
  exact Disjoint.mono_left hX (disjoint_eigen_one ha)

end

end Paper60.CharacterHeckeWork.CM840.Eigen

namespace Paper60.CharacterHeckeWork.CM840

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork Paper60.FullScanSpec
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW card_le_finrank_eigen)

noncomputable section

/-- The stage endpoint, as a proposition (exact `stages.json` type). -/
abbrev Endpoint : Prop :=
  2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 840 1) + 1 <
    Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 840)

/-! ## 1. Genus and numerical reduction -/

theorem threshold12_840 : threshold12 840 = 2112 := by decide +kernel

/-- **`g(X₀(840)) = 177`** for the actual compact analytic curve
(index 2304, no elliptic points, 32 cusps). -/
theorem genus_840 : Analytic.genus (Gamma0 840) = 177 := by
  have h := Paper60.FullScanWork.Genus69.twelve_genus 840
  rw [threshold12_840] at h
  omega

theorem endpoint_iff :
    Endpoint ↔ Module.finrank ℂ (DimensionBridge.cmSubspace 840 1) ≤ 87 := by
  unfold Endpoint
  rw [genus_840]
  omega

theorem endpoint_of_finrank_le (h : Module.finrank ℂ (DimensionBridge.cmSubspace 840 1) ≤ 87) :
    Endpoint :=
  endpoint_iff.mpr h

theorem endpoint_of_eq_bot (h : DimensionBridge.cmSubspace 840 1 = ⊥) : Endpoint :=
  endpoint_of_finrank_le (by rw [h, finrank_bot]; norm_num)

/-! ## 2. The score `B(840, 1) = 0` and the Ribet-conditional endpoint -/

theorem not_mem_exactLevels_840 : (840 : ℕ) ∉ Paper60.Levels.exactLevels := by decide

theorem primeFactors_840 : (840 : ℕ).primeFactors = {2, 3, 5, 7} := by decide +kernel

/-- The local product of the scan at level 840 for the trivial code. -/
def prod840 (D : ℕ) : ℤ :=
  ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), localWeighted p ((840 : ℕ).factorization p) D 0 false

theorem divisors_840_cert :
    ∀ D ∈ (840 : ℕ).divisors, ¬ Int.IsFundamentalDiscr (-(D : ℤ)) ∨ prod840 D = 0 := by
  decide +kernel

/-- **`paperScore 840 0 = 0`** (the trivial code). -/
theorem paperScore_840_zero : paperScore 840 (fun _ => 0) = 0 := by
  classical
  unfold paperScore
  refine Finset.sum_eq_zero fun D hD ↦ ?_
  rw [Finset.mem_filter] at hD
  rcases divisors_840_cert D hD.1 with h | h
  · exact absurd hD.2 h
  · have h' : (∏ p ∈ (840 : ℕ).primeFactors,
        localWeighted p ((840 : ℕ).factorization p) D ((fun _ => 0 : ℕ → ℕ) p) false) = 0 := by
      rw [primeFactors_840]; exact h
    rw [h', mul_zero]

/-- **`B(840, 1) = 0`** (manuscript Prop. 6.3 score), unconditional. -/
theorem B_840_one : DimensionBridge.B 840 1 = 0 := by
  rw [EpsLocalId.DB_B_eq_paperScore, CMScore504.code_one, paperScore_840_zero]

theorem isEvenChar_one : DimensionBridge.IsEvenChar (1 : (ZMod 840)ˣ →* ℂˣ) :=
  MonoidHom.one_apply _

/-- **Conditional (named Ribet hypothesis).** `dim S₂(840,1)^CM = 0`. -/
theorem finrank_cm_eq_zero_of_ribet (HR : DimensionBridge.RibetHeckeCount) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 840 1) = 0 := by
  have h := EpsLocalId.finrank_cm_le_paperScore HR 840 1 isEvenChar_one
  rw [CMScore504.code_one, paperScore_840_zero] at h
  omega

/-- **Conditional (named Ribet hypothesis).** The endpoint (`1 < 177`). -/
theorem endpoint_of_ribet (HR : DimensionBridge.RibetHeckeCount) : Endpoint :=
  endpoint_of_finrank_le (by rw [finrank_cm_eq_zero_of_ribet HR]; norm_num)

/-! ## 3. Local route: route A + 2-adic input kill the CM space (CM600's general lemma) -/

theorem prime_sq_dvd_840 {p : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ 840) : p = 2 := by
  have hp840 : p ∈ (840 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans h, by norm_num⟩
  rw [primeFactors_840] at hp840
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp840
  rcases hp840 with rfl | rfl | rfl | rfl
  · rfl
  all_goals exact absurd h (by decide)

theorem sq_hyp_840 : ∀ p, p.Prime → p ^ 2 ∣ 840 → p = 2 ∨ p % 4 = 1 :=
  fun _ hp h ↦ Or.inl (prime_sq_dvd_840 hp h)

theorem not_sixteen_dvd_840 : ¬ 16 ∣ (840 : ℕ) := by decide

/-- **Route A + 2-adic at 840**: `S₂(840,1)^CM = ⊥`. -/
theorem cmSubspace_840_eq_bot (hA : CM510.CMRamifiedSquare) (h2 : CM504.CMTwoAdicSixteen) :
    DimensionBridge.cmSubspace 840 1 = ⊥ :=
  CM600.cmSubspace_eq_bot_of_twoAdic hA h2 840 sq_hyp_840 not_sixteen_dvd_840

theorem endpoint_of_local (hA : CM510.CMRamifiedSquare) (h2 : CM504.CMTwoAdicSixteen) :
    Endpoint :=
  endpoint_of_eq_bot (cmSubspace_840_eq_bot hA h2)

/-- **Both inputs CM-free**: `TwistLevelRamified ∧ TwoAdicNoSelfTwist → endpoint`. -/
theorem endpoint_of_twistLevel_twoAdic (hT : CM570.TwistLevelRamified)
    (h2 : CM600.TwoAdicNoSelfTwist) : Endpoint :=
  endpoint_of_local (CM570.ramifiedSquare_of_twistLevel hT)
    (CM600.twoAdicSixteen_of_noSelfTwist h2)

/-- Route B of CM510 plus the 2-adic input. -/
theorem endpoint_of_localType (hS : CM510.CMSupport) (hV : CM510.CMRamifiedVanishing)
    (hB : CM510.BadPrimeNonvanishing) (h2 : CM504.CMTwoAdicSixteen) : Endpoint :=
  endpoint_of_local (CM510.sq_dvd_of_routeB hS hV hB) h2

/-! ## 4. Discriminants at 840 and inert primes -/

theorem discSet_840 : DimensionBridge.discSet 840 =
    {3, 4, 7, 8, 15, 20, 24, 35, 40, 56, 84, 120, 168, 280, 420, 840} := by
  have h : (840 : ℕ).divisors.filter (fun D : ℕ ↦ Int.IsFundamentalDiscr (-(D : ℤ))) =
      {3, 4, 7, 8, 15, 20, 24, 35, 40, 56, 84, 120, 168, 280, 420, 840} := by decide +kernel
  rw [← h]
  ext D
  simp [DimensionBridge.mem_discSet]

abbrev GoodQ := {q : ℕ // q.Prime ∧ Nat.Coprime q 840}

def q11 : GoodQ := ⟨11, by norm_num, by norm_num⟩
def q13 : GoodQ := ⟨13, by norm_num, by norm_num⟩
def q23 : GoodQ := ⟨23, by norm_num, by norm_num⟩
def q311 : GoodQ := ⟨311, by norm_num, by norm_num⟩

abbrev S1N := CuspForm ((Gamma1 840).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2

/-- The kernel of the single actual operator `T_q` on `S₂(Γ₁(840))`. -/
abbrev kernelQ (q : GoodQ) : Submodule ℂ S1N :=
  ⨅ q' ∈ ({q} : Finset GoodQ), LinearMap.ker (DimensionBridge.lrEndFamily 840 2 (Sum.inr q'))

/-- A block `CM_D` lies in `S₂(840,1) ∩ ker T_q` whenever `q` is inert in `ℚ(√-D)`
(unconditional, CMInertKernel). -/
theorem block_le_kernelQ (q : GoodQ) (D : ℕ) (h : kroneckerSym (-((D : ℕ) : ℤ)) q.val = -1) :
    DimensionBridge.cmSubspaceBy 840 1 D ≤ DimensionBridge.actualSpace 840 1 ⊓ kernelQ q := by
  refine CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 840 1 D {q} ?_
  intro q' hq'
  rw [Finset.mem_singleton.mp hq']
  exact h

/-- `11` is inert exactly for `D ∈ {3, 4, 15, 20, 56, 168, 280, 840}` within `discSet 840`. -/
theorem inert11 : ∀ D ∈ ({3, 4, 15, 20, 56, 168, 280, 840} : Finset ℕ),
    kroneckerSym (-((D : ℕ) : ℤ)) 11 = -1 := by
  decide +kernel

/-- `13` is inert exactly for `D ∈ {7, 8, 15, 20, 24, 84, 280, 840}` within `discSet 840`. -/
theorem inert13 : ∀ D ∈ ({7, 8, 15, 20, 24, 84, 280, 840} : Finset ℕ),
    kroneckerSym (-((D : ℕ) : ℤ)) 13 = -1 := by
  decide +kernel

/-- `11` and `13` both split for `D ∈ {35, 40, 120, 420}`: neither pilot sees these blocks. -/
theorem split11_13 : ∀ D ∈ ({35, 40, 120, 420} : Finset ℕ),
    kroneckerSym (-((D : ℕ) : ℤ)) 11 = 1 ∧ kroneckerSym (-((D : ℕ) : ℤ)) 13 = 1 := by
  decide +kernel

/-- `23` is inert in `ℚ(i)` and `ℚ(√-2)` (the route-A discriminants). -/
theorem inert23 : ∀ D ∈ ({4, 8} : Finset ℕ), kroneckerSym (-((D : ℕ) : ℤ)) 23 = -1 := by
  decide +kernel

/-- `311` is inert in all 16 fields of `discSet 840`
(`311 ≡ 7 mod 8`, `≡ 2 mod 3`, `≡ 1 mod 5`, `≡ 3 mod 7`). -/
theorem inert311 : ∀ D ∈ ({3, 4, 7, 8, 15, 20, 24, 35, 40, 56, 84, 120, 168, 280, 420, 840} :
    Finset ℕ), kroneckerSym (-((D : ℕ) : ℤ)) 311 = -1 := by
  decide +kernel

/-! ### Support route: `Support840` (CMResidualSupport at 840) -/

abbrev Support840 : Prop :=
  ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) →
    ∀ x ∈ DimensionBridge.cmIndexBy 840 1 D, D ∣ 840

theorem support840_of_cmSupport (hS : CM510.CMSupport) : Support840 := by
  rintro D hD ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, hcm⟩
  have hMN : (M : ℕ) ∣ 840 := dvd_of_mul_left_dvd hdM
  exact (hS M g D hD (CM510.trivChar_of_induces g hMN hind) hcm).trans hMN

/-- **Support alone**: `S₂(840,1)^CM ⊆ S₂(840,1) ∩ ker T₃₁₁`. -/
theorem cmSubspace_840_le_kernel311 (hsupp : Support840) :
    DimensionBridge.cmSubspace 840 1 ≤ DimensionBridge.actualSpace 840 1 ⊓ kernelQ q311 := by
  refine (CMResidualKernelBound.cmSubspace_le_biSup 840 1 hsupp).trans (iSup₂_le ?_)
  intro D hD
  rw [discSet_840] at hD
  exact block_le_kernelQ q311 D (inert311 D hD)

/-! ### Route A alone: `D ∈ {4, 8}` -/

/-- **Route A at 840.** A trivial-nebentypus CM newform of level `M ∣ 840` has CM discriminant
`D ∈ {4, 8}`, given `CM510.CMRamifiedSquare` (no 2-adic input). -/
theorem disc_mem_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) {M : ℕ} [NeZero M]
    (g : Newform M 2) (hM : M ∣ 840) (hχ : g.χ = 1) {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hcm : DimensionBridge.HasCMBy g D) :
    D ∈ ({4, 8} : Finset ℕ) := by
  have hp2 : ∀ p, p.Prime → p ∣ D → p = 2 := fun p hp hpD ↦
    prime_sq_dvd_840 hp ((hA M g D hD hχ hcm p hp hpD).trans hM)
  have h := CM600.mem_of_dvd_40 hD
    (CM600.dvd_40_of_fundamental hD fun p hp hpD ↦ Or.inl (hp2 p hp hpD))
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (hp2 5 Nat.prime_five (by norm_num)) (by norm_num)
  · exact absurd (hp2 5 Nat.prime_five (by norm_num)) (by norm_num)

theorem support840_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) : Support840 := by
  rintro D hD ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, hcm⟩
  have hMN : (M : ℕ) ∣ 840 := dvd_of_mul_left_dvd hdM
  have h := disc_mem_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> norm_num

/-- **Route A alone**: `S₂(840,1)^CM ⊆ S₂(840,1) ∩ ker T₂₃`. -/
theorem cmSubspace_840_le_kernel23 (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmSubspace 840 1 ≤ DimensionBridge.actualSpace 840 1 ⊓ kernelQ q23 := by
  unfold DimensionBridge.cmSubspace
  rw [Submodule.span_le]
  rintro _ ⟨⟨⟨⟨M, d⟩, hdM⟩, g⟩, ⟨hind, D, hD, hcm⟩, rfl⟩
  have hMN : (M : ℕ) ∣ 840 := dvd_of_mul_left_dvd hdM
  have h := disc_mem_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm
  exact block_le_kernelQ q23 D (inert23 D h) (Submodule.subset_span ⟨_, ⟨hind, hcm⟩, rfl⟩)

/-- **Route A alone, two pilot primes**: `CM₄ ⊆ ker T₁₁`, `CM₈ ⊆ ker T₁₃`. -/
theorem cmSubspace_840_le_kernel11_sup_kernel13 (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmSubspace 840 1 ≤
      (DimensionBridge.actualSpace 840 1 ⊓ kernelQ q11) ⊔
        (DimensionBridge.actualSpace 840 1 ⊓ kernelQ q13) := by
  unfold DimensionBridge.cmSubspace
  rw [Submodule.span_le]
  rintro _ ⟨⟨⟨⟨M, d⟩, hdM⟩, g⟩, ⟨hind, D, hD, hcm⟩, rfl⟩
  have hMN : (M : ℕ) ∣ 840 := dvd_of_mul_left_dvd hdM
  have h := disc_mem_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact Submodule.mem_sup_left
      (block_le_kernelQ q11 4 (inert11 4 (by decide)) (Submodule.subset_span ⟨_, ⟨hind, hcm⟩, rfl⟩))
  · exact Submodule.mem_sup_right
      (block_le_kernelQ q13 8 (inert13 8 (by decide)) (Submodule.subset_span ⟨_, ⟨hind, hcm⟩, rfl⟩))

/-! ## 5. Unconditional pilots on actual forms -/

theorem card_divisors_840_15 : (840 / 15 : ℕ).divisors.card = 8 := by decide
theorem card_divisors_840_42 : (840 / 42 : ℕ).divisors.card = 6 := by decide
theorem card_divisors_840_14 : (840 / 14 : ℕ).divisors.card = 12 := by decide
theorem card_divisors_840_20 : (840 / 20 : ℕ).divisors.card = 8 := by decide

/-! ### `T₁₃`: four eigenvalues, 34 dimensions -/

/-- 15a images `E15(dτ)`, `d ∣ 56`: `T₁₃ = -2`. -/
theorem eight_le_eigen13_neg2 : 8 ≤ Module.finrank ℂ (eigenW 840 13 (-2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 840) (by norm_num : 15 ∣ 840) (p := 13) (by norm_num)
    (by norm_num) CM540.E15_ne_zero T13_E15
  rw [card_divisors_840_15] at h
  exact h

/-- 42a images `F42(dτ)`, `d ∣ 20`: `T₁₃ = 6`. -/
theorem six_le_eigen13_six : 6 ≤ Module.finrank ℂ (eigenW 840 13 (6 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 840) (by norm_num : 42 ∣ 840) (p := 13) (by norm_num)
    (by norm_num) Hecke504.F42_ne_zero Hecke504.T13_F42
  rw [card_divisors_840_42] at h
  exact h

/-- 14a images `E14(dτ)`, `d ∣ 60`: `T₁₃ = -4`. -/
theorem twelve_le_eigen13_neg4 : 12 ≤ Module.finrank ℂ (eigenW 840 13 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 840) (by norm_num : 14 ∣ 840) (p := 13) (by norm_num)
    (by norm_num) Hecke784.E14_ne_zero Hecke504.T13_E14
  rw [card_divisors_840_14] at h
  exact h

/-- 20a images `E20(dτ)`, `d ∣ 42`: `T₁₃ = 2`. -/
theorem eight_le_eigen13_two : 8 ≤ Module.finrank ℂ (eigenW 840 13 (2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 840) (by norm_num : 20 ∣ 840) (p := 13) (by norm_num)
    (by norm_num) Hecke640.E20_ne_zero T13_E20
  rw [card_divisors_840_20] at h
  exact h

abbrev pilot13W : Submodule ℂ (SH (Gamma0 840)) :=
  eigenW 840 13 (-2 : ℂ) ⊔ eigenW 840 13 (6 : ℂ) ⊔ eigenW 840 13 (-4 : ℂ) ⊔ eigenW 840 13 (2 : ℂ)

theorem thirtyfour_le_finrank_pilot13W : 34 ≤ Module.finrank ℂ pilot13W := by
  rw [Eigen.finrank_eigen_sup4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  have h1 := eight_le_eigen13_neg2
  have h2 := six_le_eigen13_six
  have h3 := twelve_le_eigen13_neg4
  have h4 := eight_le_eigen13_two
  omega

theorem pilot13W_disjoint_ker : Disjoint pilot13W (LinearMap.ker (heckeGamma0 840 13)) :=
  Eigen.disjoint_ker_eigen_sup4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Unconditional pilot (T₁₃)**: `dim(S₂(840,1) ∩ ker T₁₃) + 34 ≤ dim S₂(Γ₀(840))`. -/
theorem pilot13_kernel_add_thirtyfour_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 840 1 ⊓ kernelQ q13 : Submodule ℂ _) + 34 ≤
      Module.finrank ℂ (SH (Gamma0 840)) :=
  le_trans (Nat.add_le_add_left thirtyfour_le_finrank_pilot13W _)
    (CM567.Gamma0Bridge.finrank_kernel_add_le 840 {q13} q13 (Finset.mem_singleton_self _)
      pilot13W pilot13W_disjoint_ker)

/-! ### `T₁₁`: one eigenvalue `-4`, two sources separated by `T₁₃`, 14 dimensions -/

abbrev W15 : Submodule ℂ (SH (Gamma0 840)) := eigenW 840 11 (-4 : ℂ) ⊓ eigenW 840 13 (-2 : ℂ)
abbrev W42 : Submodule ℂ (SH (Gamma0 840)) := eigenW 840 11 (-4 : ℂ) ⊓ eigenW 840 13 (6 : ℂ)

theorem eight_le_finrank_W15 : 8 ≤ Module.finrank ℂ W15 := by
  have h := card_le_finrank_eigen2 (N := 840) (by norm_num : 15 ∣ 840) (p := 11) (q := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) CM540.E15_ne_zero CM540.T11_E15
    T13_E15
  rw [card_divisors_840_15] at h
  exact h

theorem six_le_finrank_W42 : 6 ≤ Module.finrank ℂ W42 := by
  have h := card_le_finrank_eigen2 (N := 840) (by norm_num : 42 ∣ 840) (p := 11) (q := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Hecke504.F42_ne_zero T11_F42
    Hecke504.T13_F42
  rw [card_divisors_840_42] at h
  exact h

abbrev pilot11W : Submodule ℂ (SH (Gamma0 840)) := W15 ⊔ W42

theorem pilot11W_le : pilot11W ≤ eigenW 840 11 (-4 : ℂ) := sup_le inf_le_left inf_le_left

theorem fourteen_le_finrank_pilot11W : 14 ≤ Module.finrank ℂ pilot11W := by
  rw [Eigen.finrank_sup_of_disjoint 840 (Disjoint.mono inf_le_right inf_le_right
    (Eigen.disjoint_eigen_one (N := 840) (p := 13) (by norm_num : (-2 : ℂ) ≠ 6)))]
  exact le_trans (by norm_num) (Nat.add_le_add eight_le_finrank_W15 six_le_finrank_W42)

theorem pilot11W_disjoint_ker : Disjoint pilot11W (LinearMap.ker (heckeGamma0 840 11)) :=
  Eigen.disjoint_ker_of_le_eigen (by norm_num) pilot11W_le

/-- **Unconditional pilot (T₁₁)**: `dim(S₂(840,1) ∩ ker T₁₁) + 14 ≤ dim S₂(Γ₀(840))`. -/
theorem pilot11_kernel_add_fourteen_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 840 1 ⊓ kernelQ q11 : Submodule ℂ _) + 14 ≤
      Module.finrank ℂ (SH (Gamma0 840)) :=
  le_trans (Nat.add_le_add_left fourteen_le_finrank_pilot11W _)
    (CM567.Gamma0Bridge.finrank_kernel_add_le 840 {q11} q11 (Finset.mem_singleton_self _)
      pilot11W pilot11W_disjoint_ker)

/-! ### Consequences for the CM blocks (unconditional) -/

/-- **Unconditional**: `dim(⨆_{D ∈ {7,8,15,20,24,84,280,840}} CM_D) + 34 ≤ dim S₂(Γ₀(840))`. -/
theorem blocks13_add_thirtyfour_le :
    Module.finrank ℂ (⨆ D ∈ ({7, 8, 15, 20, 24, 84, 280, 840} : Finset ℕ),
        DimensionBridge.cmSubspaceBy 840 1 D : Submodule ℂ S1N) + 34 ≤
      Module.finrank ℂ (SH (Gamma0 840)) :=
  le_trans (Nat.add_le_add_right (Submodule.finrank_mono
    (iSup₂_le fun D hD ↦ block_le_kernelQ q13 D (inert13 D hD))) 34)
    pilot13_kernel_add_thirtyfour_le

/-- **Unconditional**: `dim(⨆_{D ∈ {3,4,15,20,56,168,280,840}} CM_D) + 14 ≤ dim S₂(Γ₀(840))`. -/
theorem blocks11_add_fourteen_le :
    Module.finrank ℂ (⨆ D ∈ ({3, 4, 15, 20, 56, 168, 280, 840} : Finset ℕ),
        DimensionBridge.cmSubspaceBy 840 1 D : Submodule ℂ S1N) + 14 ≤
      Module.finrank ℂ (SH (Gamma0 840)) :=
  le_trans (Nat.add_le_add_right (Submodule.finrank_mono
    (iSup₂_le fun D hD ↦ block_le_kernelQ q11 D (inert11 D hD))) 14)
    pilot11_kernel_add_fourteen_le

/-- **Unconditional**: `dim CM₈ + 34 ≤ dim S₂(Γ₀(840))` and `dim CM₄ + 14 ≤ dim S₂(Γ₀(840))`
(the two route-A blocks). -/
theorem cm8_add_thirtyfour_le :
    Module.finrank ℂ (DimensionBridge.cmSubspaceBy 840 1 8) + 34 ≤
      Module.finrank ℂ (SH (Gamma0 840)) :=
  le_trans (Nat.add_le_add_right (Submodule.finrank_mono
    (block_le_kernelQ q13 8 (inert13 8 (by decide)))) 34) pilot13_kernel_add_thirtyfour_le

theorem cm4_add_fourteen_le :
    Module.finrank ℂ (DimensionBridge.cmSubspaceBy 840 1 4) + 14 ≤
      Module.finrank ℂ (SH (Gamma0 840)) :=
  le_trans (Nat.add_le_add_right (Submodule.finrank_mono
    (block_le_kernelQ q11 4 (inert11 4 (by decide)))) 14) pilot11_kernel_add_fourteen_le

/-- **Route A + both pilots**: `dim S₂(840,1)^CM + 48 ≤ 2 · dim S₂(Γ₀(840))`. -/
theorem finrank_cm_add_fortyeight_le_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 840 1) + 48 ≤
      2 * Module.finrank ℂ (SH (Gamma0 840)) := by
  have h := (Submodule.finrank_mono (cmSubspace_840_le_kernel11_sup_kernel13 hA)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h11 := pilot11_kernel_add_fourteen_le
  have h13 := pilot13_kernel_add_thirtyfour_le
  omega

/-! ## 6. Conditional complement routes (all hypotheses named) -/

/-- **Route A route (one prime, `T₂₃`).** `CMRamifiedSquare`, `dim S₂(Γ₀(840)) ≤ 177` and a
`90`-dimensional subspace of `S₂(Γ₀(840))` meeting `ker T₂₃` trivially give the endpoint. -/
theorem endpoint_of_ramifiedSquare_dim_complement (hA : CM510.CMRamifiedSquare)
    (hdim : CM504.CuspDimLeGenus 840) (W₀ : Submodule ℂ (SH (Gamma0 840)))
    (hd : Disjoint W₀ (LinearMap.ker (heckeGamma0 840 23)))
    (h90 : 90 ≤ Module.finrank ℂ W₀) : Endpoint := by
  have h : Module.finrank ℂ (DimensionBridge.actualSpace 840 1 ⊓ kernelQ q23 : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 840)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 840 {q23} q23 (Finset.mem_singleton_self _) W₀ hd
  have h177 : Module.finrank ℂ (SH (Gamma0 840)) ≤ 177 := genus_840 ▸ hdim
  exact endpoint_of_finrank_le
    ((Submodule.finrank_mono (cmSubspace_840_le_kernel23 hA)).trans (by omega))

/-- **Route A route (two primes, extends both pilots).** Complements `W₁₁`, `W₁₃` for `T₁₁` and
`T₁₃` with `dim W₁₁ + dim W₁₃ ≥ 267` suffice (the pilots give `14 + 34 = 48`). -/
theorem endpoint_of_ramifiedSquare_two_complements (hA : CM510.CMRamifiedSquare)
    (hdim : CM504.CuspDimLeGenus 840) (W₁₁ W₁₃ : Submodule ℂ (SH (Gamma0 840)))
    (hd11 : Disjoint W₁₁ (LinearMap.ker (heckeGamma0 840 11)))
    (hd13 : Disjoint W₁₃ (LinearMap.ker (heckeGamma0 840 13)))
    (h267 : 267 ≤ Module.finrank ℂ W₁₁ + Module.finrank ℂ W₁₃) : Endpoint := by
  have h := (Submodule.finrank_mono (cmSubspace_840_le_kernel11_sup_kernel13 hA)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h11 : Module.finrank ℂ (DimensionBridge.actualSpace 840 1 ⊓ kernelQ q11 : Submodule ℂ _) +
      Module.finrank ℂ W₁₁ ≤ Module.finrank ℂ (SH (Gamma0 840)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 840 {q11} q11 (Finset.mem_singleton_self _) W₁₁ hd11
  have h13 : Module.finrank ℂ (DimensionBridge.actualSpace 840 1 ⊓ kernelQ q13 : Submodule ℂ _) +
      Module.finrank ℂ W₁₃ ≤ Module.finrank ℂ (SH (Gamma0 840)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 840 {q13} q13 (Finset.mem_singleton_self _) W₁₃ hd13
  have h177 : Module.finrank ℂ (SH (Gamma0 840)) ≤ 177 := genus_840 ▸ hdim
  exact endpoint_of_finrank_le (by omega)

/-- **Support route (one prime, `T₃₁₁`).** `Support840`, `dim S₂(Γ₀(840)) ≤ 177` and a
`90`-dimensional subspace meeting `ker T₃₁₁` trivially give the endpoint. -/
theorem endpoint_of_support_dim_complement (hsupp : Support840)
    (hdim : CM504.CuspDimLeGenus 840) (W₀ : Submodule ℂ (SH (Gamma0 840)))
    (hd : Disjoint W₀ (LinearMap.ker (heckeGamma0 840 311)))
    (h90 : 90 ≤ Module.finrank ℂ W₀) : Endpoint := by
  have h : Module.finrank ℂ (DimensionBridge.actualSpace 840 1 ⊓ kernelQ q311 : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 840)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 840 {q311} q311 (Finset.mem_singleton_self _) W₀ hd
  have h177 : Module.finrank ℂ (SH (Gamma0 840)) ≤ 177 := genus_840 ▸ hdim
  exact endpoint_of_finrank_le
    ((Submodule.finrank_mono (cmSubspace_840_le_kernel311 hsupp)).trans (by omega))

end

end Paper60.CharacterHeckeWork.CM840
