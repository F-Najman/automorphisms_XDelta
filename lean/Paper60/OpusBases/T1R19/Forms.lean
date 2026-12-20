import Paper60.OpusBases.T1R19.MinusData
import Paper60.OpusBases.X44.Forms
import Paper60.EtaQuotientForms
import Paper60.OpusFour.Ramified44
import Paper60.IndependentWork.HeckeInclusion.Result
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # Eight weight-two cusp forms on Γ_Δ(44), Table 1 row 19

Zero-based Table 1 row 19 is X = X_Δ(44), Δ = ⟨−1, 7⟩ = {1, 5, 7, 9, 19, 25, 35, 37, 39, 43}, of
genus 8 (`Ramified44.genus_H`). `SX` is the space of weight-two cusp forms on Γ_Δ(44) and
`delta` = ⟨3⟩ is the relative diamond operator on it (`diamondH` of
`IndependentWork.HeckeInclusion`, the restriction of Tau Ceti's diamond operator on S₂(Γ₁(44))).

* **Plus family.** `plusPiece i` is the restriction to Γ_Δ(44) of the basis
  `X44.base = (η₁²η₁₁², η₂²η₂₂², η₄²η₄₄², 44a)` of S₂(Γ₀(44)) (`OpusBases.X44.Forms`, where
  `44a = η(2τ)η(22τ)·2E₁^{1,(·/11)}(2τ)`). Every diamond fixes it, since it is Γ₀(44)-invariant
  (`delta_plusPiece`). Its coefficients are the table `X44.jb` (`coeff_plusPiece`).
* **Minus family.** `minusPiece i` is one of the four eta quotients of `MinusData`, checked
  directly as a weight-two cusp form on Γ_Δ(44): its nebentypus (44/·) is trivial on the
  generators −1, 7 of Δ and takes the value −1 at 3, so δ acts by −1 (`delta_minusPiece`). -/

namespace Paper60.OpusBases.T1R19

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm UpperHalfPlane Paper60.IndependentWork.HeckeInclusion
open scoped BigOperators MatrixGroups ModularForm UpperHalfPlane

abbrev Da : Subgroup (ZMod 44)ˣ := Paper60.OpusFour.Ramified44.Da

theorem gamma1_le_r19 : Gamma1 44 ≤ gammaDelta 44 Da := gamma1_le_gammaDelta 44 Da
theorem r19_le_gamma0 : gammaDelta 44 Da ≤ Gamma0 44 := gammaDelta_le_gamma0 44 Da

/-- Weight-two cusp forms on X_Δ(44). -/
abbrev SX := SH (gammaDelta 44 Da)

/-- The class of 3 modulo 44, outside Δ. -/
def d3 : (ZMod 44)ˣ := ZMod.unitOfCoprime 3 (by decide)

/-- The relative diamond δ = ⟨3⟩ on S₂(Γ_Δ(44)). -/
noncomputable def delta : Module.End ℂ SX := diamondH gamma1_le_r19 r19_le_gamma0 d3

private theorem kroneckerSym_zpow_reduce {d b : ℤ} (h : d.gcd b = 1) (r : ℤ) :
    (kroneckerSym d b : ℂ) ^ r = ((kroneckerSym d b ^ (r % 2).toNat : ℤ) : ℂ) := by
  have hsq : (kroneckerSym d b : ℂ) ^ (2 : ℕ) = 1 := sq_intCast_kroneckerSym_eq_one h
  have hn : (kroneckerSym d b : ℂ) ≠ 0 := by
    intro hz
    simp [hz] at hsq
  calc
    _ = (kroneckerSym d b : ℂ) ^ (r % 2 + 2 * (r / 2)) := by
      congr 1
      omega
    _ = _ := by
      rw [zpow_add₀ hn, zpow_mul, zpow_ofNat, hsq, one_zpow, mul_one, Int.cast_pow,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

private theorem gcd_small :
    ∀ (j : Fin 5) (δ : ℕ), δ ∈ (44 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 7, 1, 1, 3] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 44)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 19).unit₁, (NormalizerLean.Table1.entries 19).unit₂,
    (NormalizerLean.Table1.entries 19).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 7, 1, 1, 3] j.castSucc : ℤ) : ZMod 44)) =
      (generator j : ZMod 44) := by
  decide +kernel

private theorem coe_d3 : (((![(-1 : ℤ), 7, 1, 1, 3] 4 : ℤ) : ZMod 44)) = (d3 : ZMod 44) := by
  decide +kernel

/-! ### The minus family -/

theorem minus_weight :
    ∀ i : Fin 4, (∑ δ ∈ (44 : ℕ).divisors, minusExponent i δ) = 2 * 2 := by decide +kernel

theorem minus_first_congruence (i : Fin 4) :
    (24 : ℤ) ∣ ∑ δ ∈ (44 : ℕ).divisors, (δ : ℤ) * minusExponent i δ :=
  ⟨_, minus_order_infinity i⟩

theorem minus_second_congruence :
    ∀ i : Fin 4, (24 : ℤ) ∣ ∑ δ ∈ (44 : ℕ).divisors, ((44 / δ : ℕ) : ℤ) * minusExponent i δ := by
  decide +kernel

theorem minus_positive_orders :
    ∀ (i : Fin 4) (d : ℕ), d ∈ (44 : ℕ).divisors → 0 < etaQuotientOrder 44 (minusExponent i) d := by
  decide +kernel

/-- The minus character, as a unit-valued character. -/
noncomputable abbrev minusChar (i : Fin 4) :=
  etaQuotientChar 44 (minusExponent i) 2 (minus_weight i) (minus_first_congruence i)
    (minus_second_congruence i)

private theorem minus_product_small :
    ∀ (i : Fin 4) (j : Fin 5),
      (∏ δ ∈ (44 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 7, 1, 1, 3] j) ^ (minusExponent i δ % 2).toNat) =
          ![1, 1, 1, 1, -1] j := by
  decide +kernel

private theorem minus_char_value (i : Fin 4) (j : Fin 5) (u : (ZMod 44)ˣ)
    (hu : (((![(-1 : ℤ), 7, 1, 1, 3] j : ℤ) : ZMod 44)) = (u : ZMod 44)) :
    (minusChar i u : ℂ) = ((![1, 1, 1, 1, -1] j : ℤ) : ℂ) := by
  rw [etaQuotientChar_apply (minus_weight i) (minus_first_congruence i) (minus_second_congruence i)
    u hu]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (minus_product_small i j)
  simp only [Int.cast_prod, Int.cast_pow] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (gcd_small j δ hδ) (minusExponent i δ)

theorem minus_char_one_on_delta (i : Fin 4) : Da ≤ (minusChar i).ker := by
  change NormalizerLean.Table1.delta _ _ _ ≤ _
  have h (j : Fin 4) : minusChar i (generator j) = 1 := by
    apply Units.ext
    rw [minus_char_value i j.castSucc _ (coe_generator j), Units.val_one]
    fin_cases j <;> rfl
  refine sup_le (sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    (Subgroup.zpowers_le.mpr ?_)) (Subgroup.zpowers_le.mpr ?_)
  · exact MonoidHom.mem_ker.mpr (h 0)
  · exact MonoidHom.mem_ker.mpr (h 1)
  · exact MonoidHom.mem_ker.mpr (h 2)
  · exact MonoidHom.mem_ker.mpr (h 3)

/-- The minus eta quotients as cusp forms on Γ_Δ(44). -/
noncomputable def minusPiece (i : Fin 4) : SX :=
  etaQuotientCuspFormGammaDelta 44 Da (minusExponent i) 2 (minus_weight i)
    (minus_first_congruence i) (minus_second_congruence i) (minus_positive_orders i)
    (minus_char_one_on_delta i)

theorem minusPiece_ne_zero (i : Fin 4) (z : ℍ) : minusPiece i z ≠ 0 :=
  etaQuotient_ne_zero 44 (minusExponent i) z.im_pos

theorem minusPiece_ne_zero' (i : Fin 4) : minusPiece i ≠ 0 := fun h ↦
  minusPiece_ne_zero i UpperHalfPlane.I (by rw [h]; rfl)

theorem qExpansion_minusPiece (i : Fin 4) :
    UpperHalfPlane.qExpansion 1 (minusPiece i) = (minusSeries i).map (Int.castRingHom ℂ) :=
  qExpansion_etaQuotient_eq_etaEulerSeries 44 (minusExponent i) _ (minus_order_infinity i)

/-- **The diamond δ = ⟨3⟩ acts on the minus forms by −1.** -/
theorem delta_minusPiece (i : Fin 4) : delta (minusPiece i) = (-1 : ℂ) • minusPiece i := by
  apply resH_injective gamma1_le_r19
  rw [delta, resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective d3
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 d3 b hb, FunLike.coe_smul, coe_resH]
  have hmem := etaQuotient_mem_functionCharSpace (N := 44) (minus_weight i)
    (minus_first_congruence i) (minus_second_congruence i)
  have hs := (mem_functionCharSpace_iff _ _ _).mp hmem b
  change (fun τ : ℍ ↦ etaQuotient 44 (minusExponent i) τ) ∣[(2 : ℤ)] mapGL ℝ (b : SL(2, ℤ)) =
    (-1 : ℂ) • (fun τ : ℍ ↦ etaQuotient 44 (minusExponent i) τ)
  rw [hs, hb, minus_char_value i 4 d3 coe_d3]
  norm_num

/-! ### The plus family: S₂(Γ₀(44)) -/

theorem r19_le_top : gammaDelta 44 Da ≤ gammaDelta 44 ⊤ :=
  Subgroup.map_mono (Subgroup.comap_mono le_top)

/-- The basis `X44.base` of S₂(Γ₀(44)), restricted to Γ_Δ(44). -/
noncomputable def plusPiece (i : Fin 4) : SX :=
  CuspForm.restrict (Subgroup.map_mono r19_le_top) (X44.base i)

theorem coe_plusPiece (i : Fin 4) : ⇑(plusPiece i) = ⇑(X44.base i) := rfl

/-- The coefficients of the plus forms below `q³⁷` are the table `X44.jb`. -/
theorem coeff_plusPiece (i : Fin 4) (n : ℕ) (hn : n < 37) :
    (UpperHalfPlane.qExpansion 1 (plusPiece i)).coeff n = (X44.jb i n : ℂ) :=
  X44.tab_base i n hn

/-- **Every diamond fixes the plus forms**, which are Γ₀(44)-invariant. -/
theorem diamondH_plusPiece (e : (ZMod 44)ˣ) (i : Fin 4) :
    diamondH gamma1_le_r19 r19_le_gamma0 e (plusPiece i) = plusPiece i := by
  apply resH_injective gamma1_le_r19
  rw [resH_diamondH]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective e
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 e b hb, coe_resH, coe_plusPiece]
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta 44 ⊤ :=
    Subgroup.mem_map_of_mem _
      (show b ∈ (⊤ : Subgroup (ZMod 44)ˣ).comap (gamma0UnitMap 44) from Subgroup.mem_top _)
  exact (X44.base i).slash_action_eq' _ (Subgroup.mem_map_of_mem _ hbH)

/-- **The diamond δ = ⟨3⟩ acts on the plus forms by 1.** -/
theorem delta_plusPiece (i : Fin 4) : delta (plusPiece i) = (1 : ℂ) • plusPiece i := by
  rw [delta, diamondH_plusPiece, one_smul]

end Paper60.OpusBases.T1R19

#print axioms Paper60.OpusBases.T1R19.delta_minusPiece
#print axioms Paper60.OpusBases.T1R19.delta_plusPiece
#print axioms Paper60.OpusBases.T1R19.coeff_plusPiece
