import Paper60.CharacterHeckeWork.CM540.Source15
import Paper60.CharacterHeckeWork.Hecke504.Result
import Paper60.CharacterHeckeWork.CM600.Result

/-! # Stage CM630 (parent C09): the actual trivial-nebentypus CM bound at level 630

Required endpoint (`scripts/character-hecke-510/stages.json`):
`2 * Module.finrank ℂ (cmSubspace 630 1) + 1 < Analytic.genus (Gamma0 630)`.

**This module does NOT state `result`**: the unconditional endpoint is not proved (see
`HANDOFF.md`).  Everything is on the actual objects.

* `genus_630 = 129` (index 1728, no elliptic points, 32 cusps); `endpoint_iff` (↔ `dim CM ≤ 63`).
* `630 = 2·3²·5·7 ∉ exactLevels`.  Score `B(630,1) = 8` (only `D = 3`: local product 8,
  `h(-3) = 1`), so `RibetHeckeCount → dim CM ≤ 8`.
* `discSet 630 = {3, 7, 15, 35}`; `41` is inert in all four fields (support route).
* **Route A alone gives `D = 3`** (no 2-adic input: `4 ∤ 630`, `25 ∤ 630`, `49 ∤ 630`), so
  `CMRamifiedSquare → cmSubspace 630 1 = CM₃ ≤ actual ⊓ ker T₁₁ ⊓ ker T₁₇ ⊓ ker T₂₃ ⊓ ker T₂₉ ⊓ ker T₄₁`.
  The CM-free form `CM570.TwistLevelRamified` gives the same.
* **Unconditional pilot on actual forms (18 dims against `ker T₁₁ ⊓ ker T₁₇`)**:
  15a images (`d ∣ 42`, 8; `T₁₁ = -4`, `T₁₃ = -2`), 42a images (`d ∣ 15`, 4; `T₁₁ = -4`,
  `T₁₃ = 6`) and 14a images (`d ∣ 45`, 6; `T₁₁ = 0`, `T₁₇ = 6`).  Hence
  `dim CM₃ + 18 ≤ dim S₂(Γ₀(630))` unconditionally. -/

/-! ## 0. New Hecke eigen-certificates on existing level-14/15/42 sources

All forms are the **actual** elements of `S₂(Γ₀(M))` already built elsewhere (nothing there is
modified); only new eigen-relations are proved here, each by the Sturm bound of `Γ₀(M)` and a
kernel check (`decide +kernel`) of the Hecke relation `a_{ℓn} + [ℓ ∣ n]·ℓ·a_{n/ℓ} = λ aₙ` on the
certified jet.

* `T13_E15 : T₁₃ E15 = -2 E15` (15a; Sturm bound `4`, coefficients through `q⁵²`).
* `T11_E14 : T₁₁ E14 = 0 • E14` and `T17_E14 : T₁₇ E14 = 6 E14` (14a; bound `4`, through `q⁶⁸`).
* `T11_F42 : T₁₁ F42 = -4 F42` (42a; bound `16`, through `q¹⁷⁶ < q²¹⁰`).

`11` and `17` are inert in `ℚ(√-3)`; `13` splits there and is used only to separate the
`T₁₁ = -4` images of 15a (`a₁₃ = -2`) from those of 42a (`a₁₃ = 6`).

* `card_le_finrank_eigen2` (any level): a nonzero simultaneous eigenform at level `M ∣ N` gives
  `τ(N/M)` independent degeneracy images in the **joint** eigenspace `eigenW N p a ⊓ eigenW N q b`
  (strictly ordered leading exponents, `Hecke720.linearIndependent_V`). This is the
  equal-eigenvalue separation that the CM540 handoff listed as missing. -/

namespace Paper60.CharacterHeckeWork.CM630

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeff_hecke coeffLin coeffLin_apply)
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW V hecke_V linearIndependent_V
  dvd_of_mem_divisors_div)
open scoped MatrixGroups ModularForm UpperHalfPlane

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

theorem hecke11_jet14 : HeckeRel 11 4 0 Hecke784.jet14 := by decide +kernel

theorem hecke17_jet14 : HeckeRel 17 4 6 Hecke784.jet14 := by decide +kernel

theorem hecke11_jet42 : HeckeRel2 11 16 (-4) Hecke504.jetA Hecke504.jetB := by decide +kernel

/-- **`T₁₃ E15 = -2 E15`** on the actual `S₂(Γ₀(15))`. -/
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

/-- **`T₁₁ E14 = 0`** on the actual `S₂(Γ₀(14))` (`a₁₁(14a) = 0`). -/
theorem T11_E14 : heckeGamma0 14 11 Hecke784.E14 = (0 : ℂ) • Hecke784.E14 := by
  apply Hecke784.eq_of_coeff14
  intro n hn
  rw [← coeffLin_apply 14 n ((0 : ℂ) • Hecke784.E14), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), Hecke784.coeff_E14 (n := 11 * n) (by omega),
    Hecke784.coeff_E14 (n := n) (by omega), Hecke784.coeff_E14 (n := n / 11) (by omega)]
  have hk := hecke11_jet14 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h11
  · simp only [h11, ite_true] at hk
    exact_mod_cast hk
  · simp only [h11, ite_false] at hk
    exact_mod_cast hk

/-- **`T₁₇ E14 = 6 E14`** on the actual `S₂(Γ₀(14))`. -/
theorem T17_E14 : heckeGamma0 14 17 Hecke784.E14 = (6 : ℂ) • Hecke784.E14 := by
  apply Hecke784.eq_of_coeff14
  intro n hn
  rw [← coeffLin_apply 14 n ((6 : ℂ) • Hecke784.E14), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), Hecke784.coeff_E14 (n := 17 * n) (by omega),
    Hecke784.coeff_E14 (n := n) (by omega), Hecke784.coeff_E14 (n := n / 17) (by omega)]
  have hk := hecke17_jet14 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h17
  · simp only [h17, ite_true] at hk
    exact_mod_cast hk
  · simp only [h17, ite_false] at hk
    exact_mod_cast hk

/-- **`T₁₁ F42 = -4 F42`** on the actual `S₂(Γ₀(42))`. -/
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

noncomputable section

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- **Joint degeneracy multiplicity (any level).** If `f ∈ S₂(Γ₀(M))` is nonzero with
`Tₚ f = a f` and `T_q f = b f` (`p, q ∤ N` prime), then
`dim(eigenW N p a ⊓ eigenW N q b) ≥ τ(N/M)`. -/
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

end Paper60.CharacterHeckeWork.CM630

namespace Paper60.CharacterHeckeWork.CM630

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork Paper60.FullScanSpec
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW)

noncomputable section

/-- The stage endpoint, as a proposition (exact `stages.json` type). -/
abbrev Endpoint : Prop :=
  2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 630 1) + 1 <
    Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 630)

/-! ## 1. Genus and numerical reduction -/

theorem threshold12_630 : threshold12 630 = 1536 := by decide +kernel

/-- **`g(X₀(630)) = 129`** for the actual compact analytic curve. -/
theorem genus_630 : Analytic.genus (Gamma0 630) = 129 := by
  have h := Paper60.FullScanWork.Genus69.twelve_genus 630
  rw [threshold12_630] at h
  omega

theorem endpoint_iff :
    Endpoint ↔ Module.finrank ℂ (DimensionBridge.cmSubspace 630 1) ≤ 63 := by
  unfold Endpoint
  rw [genus_630]
  omega

theorem endpoint_of_finrank_le (h : Module.finrank ℂ (DimensionBridge.cmSubspace 630 1) ≤ 63) :
    Endpoint :=
  endpoint_iff.mpr h

theorem endpoint_of_eq_bot (h : DimensionBridge.cmSubspace 630 1 = ⊥) : Endpoint :=
  endpoint_of_finrank_le (by rw [h, finrank_bot]; norm_num)

/-! ## 2. The score `B(630, 1) = 8` and the Ribet-conditional endpoint -/

theorem not_mem_exactLevels_630 : (630 : ℕ) ∉ Paper60.Levels.exactLevels := by decide

theorem primeFactors_630 : (630 : ℕ).primeFactors = {2, 3, 5, 7} := by decide +kernel

/-- The local product of the scan at level 630 for the trivial code. -/
def prod630 (D : ℕ) : ℤ :=
  ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), localWeighted p ((630 : ℕ).factorization p) D 0 false

theorem divisors_630_cert :
    ∀ D ∈ (630 : ℕ).divisors, D ≠ 3 → ¬ Int.IsFundamentalDiscr (-(D : ℤ)) ∨ prod630 D = 0 := by
  decide +kernel

theorem prod630_three : prod630 3 = 8 := by decide +kernel

/-- **`paperScore 630 0 = 8`** (the trivial code). -/
theorem paperScore_630_zero : paperScore 630 (fun _ => 0) = 8 := by
  classical
  unfold paperScore
  rw [Finset.sum_eq_single_of_mem 3]
  · have h : (∏ p ∈ (630 : ℕ).primeFactors,
        localWeighted p ((630 : ℕ).factorization p) 3 ((fun _ => 0 : ℕ → ℕ) p) false) = 8 := by
      rw [primeFactors_630]; exact prod630_three
    rw [h, CMScore504.classNum_three]
    norm_num
  · simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨by norm_num, by norm_num⟩, CMScore504.fund_three⟩
  · intro D hD hD3
    rw [Finset.mem_filter] at hD
    rcases divisors_630_cert D hD.1 hD3 with h | h
    · exact absurd hD.2 h
    · have h' : (∏ p ∈ (630 : ℕ).primeFactors,
          localWeighted p ((630 : ℕ).factorization p) D ((fun _ => 0 : ℕ → ℕ) p) false) = 0 := by
        rw [primeFactors_630]; exact h
      rw [h', mul_zero]

/-- **`B(630, 1) = 8`** (manuscript Prop. 6.3 score), unconditional. -/
theorem B_630_one : DimensionBridge.B 630 1 = 8 := by
  rw [EpsLocalId.DB_B_eq_paperScore, CMScore504.code_one, paperScore_630_zero]

theorem isEvenChar_one : DimensionBridge.IsEvenChar (1 : (ZMod 630)ˣ →* ℂˣ) :=
  MonoidHom.one_apply _

/-- **Conditional (named Ribet hypothesis).** `dim S₂(630,1)^CM ≤ 8`. -/
theorem finrank_cm_le_8_of_ribet (HR : DimensionBridge.RibetHeckeCount) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 630 1) ≤ 8 := by
  have h := EpsLocalId.finrank_cm_le_paperScore HR 630 1 isEvenChar_one
  rw [CMScore504.code_one, paperScore_630_zero] at h
  omega

/-- **Conditional (named Ribet hypothesis).** The endpoint (`17 < 129`). -/
theorem endpoint_of_ribet (HR : DimensionBridge.RibetHeckeCount) : Endpoint :=
  endpoint_of_finrank_le ((finrank_cm_le_8_of_ribet HR).trans (by norm_num))

/-! ## 3. Discriminants at 630; route A gives `D = 3` -/

theorem discSet_630 : DimensionBridge.discSet 630 = {3, 7, 15, 35} := by
  have h : (630 : ℕ).divisors.filter (fun D : ℕ ↦ Int.IsFundamentalDiscr (-(D : ℤ))) =
      {3, 7, 15, 35} := by decide +kernel
  rw [← h]
  ext D
  simp [DimensionBridge.mem_discSet]

theorem prime_sq_dvd_630 {p : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ 630) : p = 3 := by
  have hp630 : p ∈ (630 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans h, by norm_num⟩
  rw [primeFactors_630] at hp630
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp630
  rcases hp630 with rfl | rfl | rfl | rfl
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- **Route A at 630.** A trivial-nebentypus CM newform of level `M ∣ 630` has CM by `ℚ(√-3)`
(given `CM510.CMRamifiedSquare`; no 2-adic input, since `4 ∤ 630`). -/
theorem disc_eq_three_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) {M : ℕ} [NeZero M]
    (g : Newform M 2) (hM : M ∣ 630) (hχ : g.χ = 1) {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hcm : DimensionBridge.HasCMBy g D) : D = 3 :=
  CM567.eq_three_of_fundamental hD fun p hp hpD ↦
    prime_sq_dvd_630 hp ((hA M g D hD hχ hcm p hp hpD).trans hM)

theorem cmIndex_630_eq (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmIndex 630 1 = DimensionBridge.cmIndexBy 630 1 3 := by
  ext ⟨⟨⟨M, d⟩, hdM⟩, g⟩
  constructor
  · rintro ⟨hind, D, hD, hcm⟩
    have hMN : (M : ℕ) ∣ 630 := dvd_of_mul_left_dvd hdM
    obtain rfl :=
      disc_eq_three_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm
    exact ⟨hind, hcm⟩
  · rintro ⟨hind, hcm⟩
    exact ⟨hind, 3, CMScore504.fund_three, hcm⟩

/-- **Route A alone**: `S₂(630,1)^CM = S₂(630,1)^{CM by -3}`. -/
theorem cmSubspace_630_eq (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmSubspace 630 1 = DimensionBridge.cmSubspaceBy 630 1 3 := by
  rw [DimensionBridge.cmSubspace, DimensionBridge.cmSubspaceBy, cmIndex_630_eq hA]

/-- The CM-free local input of CM570 gives the same reduction. -/
theorem cmSubspace_630_eq_of_twistLevel (hT : CM570.TwistLevelRamified) :
    DimensionBridge.cmSubspace 630 1 = DimensionBridge.cmSubspaceBy 630 1 3 :=
  cmSubspace_630_eq (CM570.ramifiedSquare_of_twistLevel hT)

/-- **Named residual input at 630 (NOT proved).** No trivial-nebentypus weight-2 newform of level
`M ∣ 630` has CM by `ℚ(√-3)` (`HasCMBy g 3`).  Expected true: for a Hecke character `ψ` of
`ℚ(√-3)` of conductor `𝔪` with `3·N(𝔪) ∣ 630`, `𝔪 ∣ (√-3)·𝔭₇` (2 and 5 are inert, so their norms
4, 25 do not divide 70); the unit condition `ψ_f(ω) = ω⁻¹` with `ω ≡ 1 mod √-3` forces the
`𝔭₇`-component to be nontrivial on `(O/𝔭₇)ˣ = (ℤ/7)ˣ`, so the nebentypus is nontrivial at 7. -/
def NoCM3Below630 : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2), M ∣ 630 → g.χ = 1 → ¬ DimensionBridge.HasCMBy g 3

theorem cmSubspaceBy3_eq_bot_of_noCM3 (h : NoCM3Below630) :
    DimensionBridge.cmSubspaceBy 630 1 3 = ⊥ := by
  have hE : DimensionBridge.cmIndexBy 630 1 3 = ∅ := by
    ext ⟨⟨⟨M, d⟩, hdM⟩, g⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hind, hcm⟩
    have hMN : (M : ℕ) ∣ 630 := dvd_of_mul_left_dvd hdM
    exact h M g hMN (CM510.trivChar_of_induces g hMN hind) hcm
  rw [DimensionBridge.cmSubspaceBy, hE, Set.image_empty, Submodule.span_empty]

/-- **Route A + `NoCM3Below630` → endpoint** (no dimension input needed: `dim CM = 0`). -/
theorem endpoint_of_ramifiedSquare_noCM3 (hA : CM510.CMRamifiedSquare) (h : NoCM3Below630) :
    Endpoint :=
  endpoint_of_eq_bot ((cmSubspace_630_eq hA).trans (cmSubspaceBy3_eq_bot_of_noCM3 h))

/-- The CM-free variant: `TwistLevelRamified + NoCM3Below630 → endpoint`. -/
theorem endpoint_of_twistLevel_noCM3 (hT : CM570.TwistLevelRamified) (h : NoCM3Below630) :
    Endpoint :=
  endpoint_of_ramifiedSquare_noCM3 (CM570.ramifiedSquare_of_twistLevel hT) h

/-! ## 4. Inert primes and the inert-kernel containments -/

abbrev GoodQ := {q : ℕ // q.Prime ∧ Nat.Coprime q 630}

def q11 : GoodQ := ⟨11, by norm_num, by norm_num⟩
def q17 : GoodQ := ⟨17, by norm_num, by norm_num⟩
def q23 : GoodQ := ⟨23, by norm_num, by norm_num⟩
def q29 : GoodQ := ⟨29, by norm_num, by norm_num⟩
def q41 : GoodQ := ⟨41, by norm_num, by norm_num⟩

abbrev S1N := CuspForm ((Gamma1 630).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2

/-- The joint kernel of the actual operators `T_q`, `q ∈ Q`, on `S₂(Γ₁(630))`. -/
abbrev kernelQ (Q : Finset GoodQ) : Submodule ℂ S1N :=
  ⨅ q ∈ Q, LinearMap.ker (DimensionBridge.lrEndFamily 630 2 (Sum.inr q))

/-- Good primes `< 42` inert in `ℚ(√-3)`: `11, 17, 23, 29, 41`. -/
def inertQ3 : Finset GoodQ := {q11, q17, q23, q29, q41}

theorem inertQ3_inert : ∀ q ∈ inertQ3, kroneckerSym (-((3 : ℕ) : ℤ)) q.val = -1 := by
  intro q hq
  simp only [inertQ3, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 11 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 17 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 23 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 29 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 41 = -1
    decide +kernel

/-- `CM₃ ⊆ S₂(630,1) ∩ ker T₁₁ ∩ ker T₁₇ ∩ ker T₂₃ ∩ ker T₂₉ ∩ ker T₄₁` (unconditional). -/
theorem cmSubspaceBy3_le_kernel :
    DimensionBridge.cmSubspaceBy 630 1 3 ≤ DimensionBridge.actualSpace 630 1 ⊓ kernelQ inertQ3 :=
  CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 630 1 3 inertQ3 inertQ3_inert

theorem cmSubspace_630_le_kernel (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmSubspace 630 1 ≤ DimensionBridge.actualSpace 630 1 ⊓ kernelQ inertQ3 := by
  rw [cmSubspace_630_eq hA]
  exact cmSubspaceBy3_le_kernel

/-- The pilot pair `{T₁₁, T₁₇}`. -/
def Q1117 : Finset GoodQ := {q11, q17}

theorem Q1117_inert : ∀ q ∈ Q1117, kroneckerSym (-((3 : ℕ) : ℤ)) q.val = -1 := by
  intro q hq
  exact inertQ3_inert q (by
    simp only [Q1117, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [inertQ3])

/-- `CM₃ ⊆ S₂(630,1) ∩ ker T₁₁ ∩ ker T₁₇` (unconditional). -/
theorem cmSubspaceBy3_le_kernel1117 :
    DimensionBridge.cmSubspaceBy 630 1 3 ≤ DimensionBridge.actualSpace 630 1 ⊓ kernelQ Q1117 :=
  CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 630 1 3 Q1117 Q1117_inert

theorem cmSubspace_630_le_kernel1117 (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmSubspace 630 1 ≤ DimensionBridge.actualSpace 630 1 ⊓ kernelQ Q1117 := by
  rw [cmSubspace_630_eq hA]
  exact cmSubspaceBy3_le_kernel1117

/-! ### Support route: `Support630` (CMResidualSupport at 630), one prime `41` -/

abbrev Support630 : Prop :=
  ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) →
    ∀ x ∈ DimensionBridge.cmIndexBy 630 1 D, D ∣ 630

theorem support630_of_cmSupport (hS : CM510.CMSupport) : Support630 := by
  rintro D hD ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, hcm⟩
  have hMN : (M : ℕ) ∣ 630 := dvd_of_mul_left_dvd hdM
  exact (hS M g D hD (CM510.trivChar_of_induces g hMN hind) hcm).trans hMN

theorem support630_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) : Support630 := by
  rintro D hD ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, hcm⟩
  have hMN : (M : ℕ) ∣ 630 := dvd_of_mul_left_dvd hdM
  rw [disc_eq_three_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm]
  norm_num

/-- `41` is inert in `ℚ(√-3)`, `ℚ(√-7)`, `ℚ(√-15)`, `ℚ(√-35)`. -/
theorem inert41 : ∀ D ∈ ({3, 7, 15, 35} : Finset ℕ), kroneckerSym (-((D : ℕ) : ℤ)) 41 = -1 := by
  decide +kernel

/-- **Support alone**: `S₂(630,1)^CM ⊆ S₂(630,1) ∩ ker T₄₁`. -/
theorem cmSubspace_630_le_kernel41 (hsupp : Support630) :
    DimensionBridge.cmSubspace 630 1 ≤ DimensionBridge.actualSpace 630 1 ⊓ kernelQ {q41} := by
  refine (CMResidualKernelBound.cmSubspace_le_biSup 630 1 hsupp).trans (iSup₂_le ?_)
  intro D hD
  rw [discSet_630] at hD
  refine CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 630 1 D {q41} ?_
  intro q hq
  rw [Finset.mem_singleton.mp hq]
  exact inert41 D hD

end

end Paper60.CharacterHeckeWork.CM630

/-! ## 5. Reusable complement lemmas (any `N`) -/

namespace Paper60.CharacterHeckeWork.CM630.Complement

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW)

noncomputable section

variable (N : ℕ) [NeZero N]

/-- **Two-prime Γ₀-side complement bound.** If `W₀ ≤ S₂(Γ₀(N))` meets
`ker T_q ⊓ ker T_{q'}` trivially for `q, q' ∈ Q`, then
`dim(S₂(N,1) ∩ ⋂_{q∈Q} ker T_q) + dim W₀ ≤ dim S₂(Γ₀(N))`. -/
theorem finrank_kernel_add_le_two (Q : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q N})
    (q q' : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) (hq : q ∈ Q) (hq' : q' ∈ Q)
    (W₀ : Submodule ℂ (SH (Gamma0 N)))
    (hd : haveI : NeZero q.val := ⟨q.2.1.ne_zero⟩
      haveI : NeZero q'.val := ⟨q'.2.1.ne_zero⟩
      Disjoint W₀ (LinearMap.ker (heckeGamma0 N q.val) ⊓ LinearMap.ker (heckeGamma0 N q'.val))) :
    Module.finrank ℂ (DimensionBridge.actualSpace N 1 ⊓
        ⨅ q ∈ Q, LinearMap.ker (DimensionBridge.lrEndFamily N 2 (Sum.inr q)) : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 N)) := by
  have : NeZero q.val := ⟨q.2.1.ne_zero⟩
  have : NeZero q'.val := ⟨q'.2.1.ne_zero⟩
  set K := ⨅ q ∈ Q, LinearMap.ker (DimensionBridge.lrEndFamily N 2 (Sum.inr q))
  set W := W₀.map (resH (Gamma1_le_Gamma0 N))
  have hWle : W ≤ DimensionBridge.actualSpace N 1 := by
    rintro _ ⟨f, -, rfl⟩
    exact CM567.Gamma0Bridge.resH_mem_actualSpace N f
  have hker : ∀ r ∈ Q, ∀ f : SH (Gamma0 N), resH (Gamma1_le_Gamma0 N) f ∈ K →
      haveI : NeZero r.val := ⟨r.2.1.ne_zero⟩
      heckeGamma0 N r.val f = 0 := by
    intro r hr f hK
    have : NeZero r.val := ⟨r.2.1.ne_zero⟩
    have h0 : DimensionBridge.lrEndFamily N 2 (Sum.inr r) (resH (Gamma1_le_Gamma0 N) f) = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hK r) hr)
    rw [CM567.Gamma0Bridge.lrEnd_resH] at h0
    exact resH_injective (Gamma1_le_Gamma0 N) (by rw [h0, map_zero])
  have hWK : Disjoint W K := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨f, hf, rfl⟩ hK
    have hf0 : f = 0 := (Submodule.disjoint_def.mp hd) f hf
      ⟨LinearMap.mem_ker.mpr (hker q hq f hK), LinearMap.mem_ker.mpr (hker q' hq' f hK)⟩
    rw [hf0, map_zero]
  have hWfin : Module.finrank ℂ W = Module.finrank ℂ W₀ :=
    (Submodule.equivMapOfInjective _ (resH_injective (Gamma1_le_Gamma0 N)) W₀).finrank_eq.symm
  have hsum := CM504.finrank_add_le_of_disjoint (S := DimensionBridge.actualSpace N 1)
    inf_le_left hWle (hWK.symm.mono_left inf_le_right)
  rw [hWfin, CM510.finrank_actualSpace_one_eq] at hsum
  exact hsum

/-- Subspaces of two different eigenspaces of one `Tₚ` are disjoint. -/
theorem disjoint_of_le_eigen (p : ℕ) [NeZero p] {a b : ℂ} (hab : a ≠ b)
    {X Y : Submodule ℂ (SH (Gamma0 N))} (hX : X ≤ eigenW N p a) (hY : Y ≤ eigenW N p b) :
    Disjoint X Y := by
  rw [Submodule.disjoint_def]
  intro y h1 h2
  have h1' := mem_eigenW.mp (hX h1)
  have h2' := mem_eigenW.mp (hY h2)
  have : (a - b) • y = 0 := by rw [sub_smul, ← h1', ← h2', sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)

theorem finrank_sup_of_disjoint {X Y : Submodule ℂ (SH (Gamma0 N))} (h : Disjoint X Y) :
    Module.finrank ℂ (X ⊔ Y : Submodule ℂ _) = Module.finrank ℂ X + Module.finrank ℂ Y := by
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, h.eq_bot, finrank_bot, add_zero]

/-- **Two-operator complement.** If `X ≤ eigenW N p a` with `a ≠ 0`, and
`Y ≤ eigenW N p 0 ⊓ eigenW N q b` with `b ≠ 0`, then `X ⊔ Y` meets `ker Tₚ ⊓ ker T_q` trivially. -/
theorem disjoint_ker_two (p q : ℕ) [NeZero p] [NeZero q] {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {X Y : Submodule ℂ (SH (Gamma0 N))} (hX : X ≤ eigenW N p a)
    (hY : Y ≤ eigenW N p 0 ⊓ eigenW N q b) :
    Disjoint (X ⊔ Y) (LinearMap.ker (heckeGamma0 N p) ⊓ LinearMap.ker (heckeGamma0 N q)) := by
  rw [Submodule.disjoint_def]
  intro v hv hK
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  have hxT := mem_eigenW.mp (hX hx)
  have hyT := mem_eigenW.mp (hY hy).1
  have hyS := mem_eigenW.mp (hY hy).2
  have hp0 : heckeGamma0 N p (x + y) = 0 := LinearMap.mem_ker.mp hK.1
  rw [map_add, hxT, hyT, zero_smul, add_zero] at hp0
  have hx0 : x = 0 := (smul_eq_zero.mp hp0).resolve_left ha
  subst hx0
  have hq0 : heckeGamma0 N q (0 + y) = 0 := LinearMap.mem_ker.mp hK.2
  rw [zero_add, hyS] at hq0
  rw [zero_add]
  exact (smul_eq_zero.mp hq0).resolve_left hb

theorem disjoint_ker_of_le_eigen (p : ℕ) [NeZero p] {a : ℂ} (ha : a ≠ 0)
    {X : Submodule ℂ (SH (Gamma0 N))} (hX : X ≤ eigenW N p a) :
    Disjoint X (LinearMap.ker (heckeGamma0 N p)) := by
  rw [Submodule.disjoint_def]
  intro v hv hK
  have h := mem_eigenW.mp (hX hv)
  rw [LinearMap.mem_ker.mp hK] at h
  exact (smul_eq_zero.mp h.symm).resolve_left ha

end

end Paper60.CharacterHeckeWork.CM630.Complement

/-! ## 6. The unconditional pilot at 630 and the conditional complement routes -/

namespace Paper60.CharacterHeckeWork.CM630

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW mem_eigenW)

noncomputable section

/-- 15a images: `T₁₁ = -4`, `T₁₃ = -2`. -/
abbrev W15 : Submodule ℂ (SH (Gamma0 630)) := eigenW 630 11 (-4 : ℂ) ⊓ eigenW 630 13 (-2 : ℂ)

/-- 42a images: `T₁₁ = -4`, `T₁₃ = 6`. -/
abbrev W42 : Submodule ℂ (SH (Gamma0 630)) := eigenW 630 11 (-4 : ℂ) ⊓ eigenW 630 13 (6 : ℂ)

/-- 14a images: `T₁₁ = 0`, `T₁₇ = 6`. -/
abbrev W14 : Submodule ℂ (SH (Gamma0 630)) := eigenW 630 11 (0 : ℂ) ⊓ eigenW 630 17 (6 : ℂ)

theorem card_divisors_630_15 : (630 / 15 : ℕ).divisors.card = 8 := by decide
theorem card_divisors_630_42 : (630 / 42 : ℕ).divisors.card = 4 := by decide
theorem card_divisors_630_14 : (630 / 14 : ℕ).divisors.card = 6 := by decide

theorem eight_le_finrank_W15 : 8 ≤ Module.finrank ℂ W15 := by
  have h := card_le_finrank_eigen2 (N := 630) (by norm_num : 15 ∣ 630) (p := 11) (q := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) CM540.E15_ne_zero CM540.T11_E15
    T13_E15
  rw [card_divisors_630_15] at h
  exact h

theorem four_le_finrank_W42 : 4 ≤ Module.finrank ℂ W42 := by
  have h := card_le_finrank_eigen2 (N := 630) (by norm_num : 42 ∣ 630) (p := 11) (q := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Hecke504.F42_ne_zero T11_F42
    Hecke504.T13_F42
  rw [card_divisors_630_42] at h
  exact h

theorem six_le_finrank_W14 : 6 ≤ Module.finrank ℂ W14 := by
  have h := card_le_finrank_eigen2 (N := 630) (by norm_num : 14 ∣ 630) (p := 11) (q := 17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Hecke784.E14_ne_zero T11_E14
    T17_E14
  rw [card_divisors_630_14] at h
  exact h

/-- The `T₁₁`-pilot: `W15 ⊔ W42 ≤ eigenW 630 11 (-4)`. -/
abbrev pilot11W : Submodule ℂ (SH (Gamma0 630)) := W15 ⊔ W42

theorem pilot11W_le : pilot11W ≤ eigenW 630 11 (-4 : ℂ) := sup_le inf_le_left inf_le_left

theorem twelve_le_finrank_pilot11W : 12 ≤ Module.finrank ℂ pilot11W := by
  rw [Complement.finrank_sup_of_disjoint 630
    (Complement.disjoint_of_le_eigen 630 13 (by norm_num : (-2 : ℂ) ≠ 6) inf_le_right inf_le_right)]
  exact le_trans (by norm_num) (Nat.add_le_add eight_le_finrank_W15 four_le_finrank_W42)

theorem pilot11W_disjoint_ker : Disjoint pilot11W (LinearMap.ker (heckeGamma0 630 11)) :=
  Complement.disjoint_ker_of_le_eigen 630 11 (by norm_num) pilot11W_le

/-- **Unconditional pilot (T₁₁)**: `dim(S₂(630,1) ∩ ker T₁₁) + 12 ≤ dim S₂(Γ₀(630))`. -/
theorem pilot11_kernel_add_twelve_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 630 1 ⊓ kernelQ {q11} : Submodule ℂ _) + 12 ≤
      Module.finrank ℂ (SH (Gamma0 630)) :=
  le_trans (Nat.add_le_add_left twelve_le_finrank_pilot11W _)
    (CM567.Gamma0Bridge.finrank_kernel_add_le 630 {q11} q11 (Finset.mem_singleton_self _)
      pilot11W pilot11W_disjoint_ker)

/-- The full pilot: `W15 ⊔ W42 ⊔ W14`, 18 dims meeting `ker T₁₁ ⊓ ker T₁₇` trivially. -/
abbrev pilotW : Submodule ℂ (SH (Gamma0 630)) := pilot11W ⊔ W14

theorem eighteen_le_finrank_pilotW : 18 ≤ Module.finrank ℂ pilotW := by
  rw [Complement.finrank_sup_of_disjoint 630
    (Complement.disjoint_of_le_eigen 630 11 (by norm_num : (-4 : ℂ) ≠ 0) pilot11W_le
      inf_le_left)]
  exact le_trans (by norm_num) (Nat.add_le_add twelve_le_finrank_pilot11W six_le_finrank_W14)

theorem pilotW_disjoint_ker :
    Disjoint pilotW (LinearMap.ker (heckeGamma0 630 11) ⊓ LinearMap.ker (heckeGamma0 630 17)) :=
  Complement.disjoint_ker_two 630 11 17 (by norm_num) (by norm_num) pilot11W_le le_rfl

theorem q11_mem : q11 ∈ Q1117 := by simp [Q1117]
theorem q17_mem : q17 ∈ Q1117 := by simp [Q1117]

/-- **Unconditional pilot (T₁₁, T₁₇)**:
`dim(S₂(630,1) ∩ ker T₁₁ ∩ ker T₁₇) + 18 ≤ dim S₂(Γ₀(630))`. -/
theorem pilot_kernel_add_eighteen_le :
    Module.finrank ℂ (DimensionBridge.actualSpace 630 1 ⊓ kernelQ Q1117 : Submodule ℂ _) + 18 ≤
      Module.finrank ℂ (SH (Gamma0 630)) :=
  le_trans (Nat.add_le_add_left eighteen_le_finrank_pilotW _)
    (Complement.finrank_kernel_add_le_two 630 Q1117 q11 q17 q11_mem q17_mem pilotW
      pilotW_disjoint_ker)

/-- **Unconditional**: `dim CM₃ + 18 ≤ dim S₂(Γ₀(630))`. -/
theorem cm3_add_eighteen_le :
    Module.finrank ℂ (DimensionBridge.cmSubspaceBy 630 1 3) + 18 ≤
      Module.finrank ℂ (SH (Gamma0 630)) :=
  le_trans (Nat.add_le_add_right (Submodule.finrank_mono cmSubspaceBy3_le_kernel1117) 18)
    pilot_kernel_add_eighteen_le

/-- **Route A + pilot**: `dim S₂(630,1)^CM + 18 ≤ dim S₂(Γ₀(630))`. -/
theorem finrank_cm_add_eighteen_le_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 630 1) + 18 ≤
      Module.finrank ℂ (SH (Gamma0 630)) := by
  rw [cmSubspace_630_eq hA]
  exact cm3_add_eighteen_le

/-- Route A + `dim S₂(Γ₀(630)) ≤ 129` + pilot: `dim CM ≤ 111` (the endpoint needs `≤ 63`). -/
theorem finrank_cm_le_111_of_dim (hA : CM510.CMRamifiedSquare)
    (hdim : CM504.CuspDimLeGenus 630) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 630 1) ≤ 111 := by
  have h := finrank_cm_add_eighteen_le_of_ramifiedSquare hA
  have h129 : Module.finrank ℂ (SH (Gamma0 630)) ≤ 129 := genus_630 ▸ hdim
  omega

/-- **Route A route.** `CMRamifiedSquare`, `dim S₂(Γ₀(630)) ≤ 129` and a 66-dimensional
`W₀ ≤ S₂(Γ₀(630))` meeting `ker T₁₁ ⊓ ker T₁₇` trivially give the endpoint. -/
theorem endpoint_of_local_dim_complement (hA : CM510.CMRamifiedSquare)
    (hdim : CM504.CuspDimLeGenus 630) (W₀ : Submodule ℂ (SH (Gamma0 630)))
    (hd : Disjoint W₀ (LinearMap.ker (heckeGamma0 630 11) ⊓ LinearMap.ker (heckeGamma0 630 17)))
    (h66 : 66 ≤ Module.finrank ℂ W₀) : Endpoint := by
  have h : Module.finrank ℂ (DimensionBridge.actualSpace 630 1 ⊓ kernelQ Q1117 : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 630)) :=
    Complement.finrank_kernel_add_le_two 630 Q1117 q11 q17 q11_mem q17_mem W₀ hd
  have h129 : Module.finrank ℂ (SH (Gamma0 630)) ≤ 129 := genus_630 ▸ hdim
  exact endpoint_of_finrank_le
    ((Submodule.finrank_mono (cmSubspace_630_le_kernel1117 hA)).trans (by omega))

/-- **Route A route, extending the pilot.** It suffices to find `W₁` with `pilotW ⊔ W₁` still
meeting `ker T₁₁ ⊓ ker T₁₇` trivially and of dimension `≥ 66`. -/
theorem endpoint_of_pilot_extension (hA : CM510.CMRamifiedSquare)
    (hdim : CM504.CuspDimLeGenus 630) (W₁ : Submodule ℂ (SH (Gamma0 630)))
    (hd : Disjoint (pilotW ⊔ W₁)
      (LinearMap.ker (heckeGamma0 630 11) ⊓ LinearMap.ker (heckeGamma0 630 17)))
    (h66 : 66 ≤ Module.finrank ℂ (pilotW ⊔ W₁ : Submodule ℂ _)) : Endpoint :=
  endpoint_of_local_dim_complement hA hdim _ hd h66

/-- **Route A, inert-kernel rank form** (any of the five inert primes). -/
theorem endpoint_of_local_kernel (hA : CM510.CMRamifiedSquare)
    (hK : Module.finrank ℂ (DimensionBridge.actualSpace 630 1 ⊓ kernelQ inertQ3 :
      Submodule ℂ _) ≤ 63) : Endpoint :=
  endpoint_of_finrank_le ((Submodule.finrank_mono (cmSubspace_630_le_kernel hA)).trans hK)

/-- **CM-free local input.** `TwistLevelRamified` + dimension + 66-dim complement. -/
theorem endpoint_of_twistLevel_dim_complement (hT : CM570.TwistLevelRamified)
    (hdim : CM504.CuspDimLeGenus 630) (W₀ : Submodule ℂ (SH (Gamma0 630)))
    (hd : Disjoint W₀ (LinearMap.ker (heckeGamma0 630 11) ⊓ LinearMap.ker (heckeGamma0 630 17)))
    (h66 : 66 ≤ Module.finrank ℂ W₀) : Endpoint :=
  endpoint_of_local_dim_complement (CM570.ramifiedSquare_of_twistLevel hT) hdim W₀ hd h66

/-- **Support route (one prime, `T₄₁`).** -/
theorem endpoint_of_support_dim_complement (hsupp : Support630)
    (hdim : CM504.CuspDimLeGenus 630) (W₀ : Submodule ℂ (SH (Gamma0 630)))
    (hd : Disjoint W₀ (LinearMap.ker (heckeGamma0 630 41)))
    (h66 : 66 ≤ Module.finrank ℂ W₀) : Endpoint := by
  have h : Module.finrank ℂ (DimensionBridge.actualSpace 630 1 ⊓ kernelQ {q41} : Submodule ℂ _) +
      Module.finrank ℂ W₀ ≤ Module.finrank ℂ (SH (Gamma0 630)) :=
    CM567.Gamma0Bridge.finrank_kernel_add_le 630 {q41} q41 (Finset.mem_singleton_self _) W₀ hd
  have h129 : Module.finrank ℂ (SH (Gamma0 630)) ≤ 129 := genus_630 ▸ hdim
  exact endpoint_of_finrank_le
    ((Submodule.finrank_mono (cmSubspace_630_le_kernel41 hsupp)).trans (by omega))

end

end Paper60.CharacterHeckeWork.CM630
