import Paper60.NextCountsWork.L24BJets
import Paper60.NextCountsWork.L21Genus
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # The quartic relation among `f₀, h₁, h₂` on the actual curve `X_Δ(24)`

`X⁴ − X²Y² − 2X²YZ + 2X²Z² + 2Y³Z − 2Y²Z² − 4YZ³ = 0` for `X = f₀`, `Y = h₁`, `Z = h₂`,
as an identity of weight-eight forms on `Γ_Δ(24)` (Sturm length `8 · 96 / 12 + 1 = 65`),
hence pointwise on `ℍ` (`relation_values`). -/

namespace Paper60.L24B

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

abbrev H24 : Subgroup SL(2, ℤ) := gammaDelta 24 D24
abbrev G24 : Subgroup (GL (Fin 2) ℝ) := H24.map (mapGL ℝ)

theorem width_one : G24.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem D24_index : D24.index = 2 := (NormalizerLean.Table1.indices 2).1

theorem relIndex_H24 : H24.relIndex (Gamma0 24) = 2 := by
  rw [Subgroup.relIndex, Level37.gammaDelta_subgroupOf 24 D24,
    Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 24) from
      Gamma0Map_toHomUnits_surjective (N := 24)), D24_index]

theorem gamma0_24_index : (Gamma0 24).index = 48 := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by decide, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_power_index 2 (by decide) 3 (by decide), Gamma0_prime_index 3 (by decide)]
  norm_num

theorem H24_index : H24.index = 96 := by
  rw [← Subgroup.relIndex_mul_index (gammaDelta_le_gamma0 24 D24), relIndex_H24, gamma0_24_index]

theorem weightEight_sturmLength : sturmLength G24 8 = 65 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H24_index]
  decide

/-- The three weight-two forms. -/
abbrev F (i : Fin 3) : ModularForm G24 2 := CuspForm.toModularFormₗ (etaCuspForm i)

/-- Cauchy product of coefficient tables. -/
def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

/-- `f` has coefficient table `a` below `65`. -/
def Tab {k : ℤ} (f : ModularForm G24 k) (a : ℕ → ℤ) : Prop :=
  ∀ n, n < 65 → PowerSeries.coeff n (qExpansion G24.strictWidthInfty (f : ℍ → ℂ)) = (a n : ℂ)

theorem tab_F (i : Fin 3) : Tab (F i) (jets i) := by
  intro n hn
  change PowerSeries.coeff n (qExpansion G24.strictWidthInfty (etaCuspForm i : ℍ → ℂ)) = _
  rw [width_one]
  exact etaCuspForm_coeff i n hn

theorem Tab.mul {k₁ k₂ : ℤ} {f : ModularForm G24 k₁} {g : ModularForm G24 k₂} {a b : ℕ → ℤ}
    (hf : Tab f a) (hg : Tab g b) : Tab (f.mul g) (conv a b) := by
  intro n hn
  have hpos := TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G24)
  have hperiod := G24.strictWidthInfty_mem_strictPeriods
  rw [ModularForm.qExpansion_mul hpos hperiod, PowerSeries.coeff_mul, conv]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

/-! ### The weight-eight relation -/

def X2 : ModularForm G24 4 := (F 0).mul (F 0)
def Y2 : ModularForm G24 4 := (F 1).mul (F 1)
def Z2 : ModularForm G24 4 := (F 2).mul (F 2)
def YZ : ModularForm G24 4 := (F 1).mul (F 2)

def relForm : ModularForm G24 8 :=
  X2.mul X2 - X2.mul Y2 - (2 : ℂ) • X2.mul YZ + (2 : ℂ) • X2.mul Z2 + (2 : ℂ) • Y2.mul YZ -
    (2 : ℂ) • Y2.mul Z2 - (4 : ℂ) • YZ.mul Z2

/-- Weight-four jets `x², y², z², yz` (data from `level24b/Gen.lean`, checked below). -/
def w4Data : Fin 4 → Array ℤ := ![
  #[0, 0, 1, 0, -2, 0, -3, 0, 4, 0, 6, 0, 6, 0, -16, 0, -8, 0, 9, 0, -12, 0, 12, 0, -12, 0, 38, 0, 32, 0, -18, 0, 16, 0, -126, 0, -18, 0, 20, 0, 24, 0, 48, 0, -24, 0, 168, 0, 24, 0, -89, 0, -76, 0, -27, 0, -64, 0, 30, 0, 36, 0, -88, 0, -32],
  #[0, 0, 1, 0, -2, -4, 1, 8, 4, -4, -10, 0, 6, 8, 0, -8, -8, 8, 9, -16, -12, 4, 28, -16, -12, 0, 6, 16, 32, 20, -42, -24, 16, 28, -30, 32, -18, -64, -60, 32, 24, -56, 32, 48, -24, -28, 104, 80, 24, -16, 103, -64, -76, 4, 9, 0, -64, -60, -146, -160, 36, 176, -40, -24, -32],
  #[0, 0, 0, 0, 1, -2, 1, 0, -2, 2, -4, 8, -3, 4, 4, -8, 4, -12, 0, -16, 6, 10, 4, 16, 6, 16, -8, -8, -16, -22, -6, 0, -8, 10, 24, 8, 9, 0, -20, 8, -12, 4, -4, 32, 12, -22, -16, -16, -12, -56, 48, 8, 38, 66, 9, -32, 32, -42, -44, -80, -18, -8, 12, 48, 16],
  #[0, 0, 0, 1, -1, -1, -1, 1, 2, -3, 4, 1, 3, -2, -4, -3, -4, 6, 0, -5, -6, 17, -4, -4, -6, 12, 8, -6, 16, -11, 6, 3, 8, -27, -24, -2, -9, -20, 20, 20, 12, 2, 4, 21, -12, -3, 16, 22, 12, -8, -48, 24, -38, 9, -9, -30, -32, 23, 44, -1, 18, 40, -12, -63, -16]]
def w4 (j : Fin 4) (n : ℕ) : ℤ := (w4Data j)[n]?.getD 0

def jx2 : ℕ → ℤ := w4 0
def jy2 : ℕ → ℤ := w4 1
def jz2 : ℕ → ℤ := w4 2
def jyz : ℕ → ℤ := w4 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w4_check : ∀ n : Fin 65,
    conv (jets 0) (jets 0) n = jx2 n ∧ conv (jets 1) (jets 1) n = jy2 n ∧
      conv (jets 2) (jets 2) n = jz2 n ∧ conv (jets 1) (jets 2) n = jyz n := by
  decide +kernel

def relJet (n : ℕ) : ℤ :=
  conv jx2 jx2 n - conv jx2 jy2 n - 2 * conv jx2 jyz n + 2 * conv jx2 jz2 n +
    2 * conv jy2 jyz n - 2 * conv jy2 jz2 n - 4 * conv jyz jz2 n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem relJet_zero : ∀ n : Fin 65, relJet n = 0 := by
  decide +kernel

theorem Tab.congr {k : ℤ} {f : ModularForm G24 k} {a b : ℕ → ℤ} (hf : Tab f a)
    (h : ∀ n : Fin 65, a n = b n) : Tab f b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

attribute [local irreducible] jx2 jy2 jz2 jyz conv jets w4 w4Data finalJets

theorem relForm_eq_zero : relForm = 0 := by
  have hpos := TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G24)
  have hperiod := G24.strictWidthInfty_mem_strictPeriods
  have tX2 : Tab X2 jx2 := ((tab_F 0).mul (tab_F 0)).congr fun n => (w4_check n).1
  have tY2 : Tab Y2 jy2 := ((tab_F 1).mul (tab_F 1)).congr fun n => (w4_check n).2.1
  have tZ2 : Tab Z2 jz2 := ((tab_F 2).mul (tab_F 2)).congr fun n => (w4_check n).2.2.1
  have tYZ : Tab YZ jyz := ((tab_F 1).mul (tab_F 2)).congr fun n => (w4_check n).2.2.2
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [weightEight_sturmLength] at hn
  let Q := TauCeti.ModularForm.qExpansionLinearMap hpos hperiod (8 : ℤ)
  change PowerSeries.coeff n (Q relForm) = PowerSeries.coeff n (Q 0)
  rw [map_zero, map_zero]
  have hz : relJet n = 0 := relJet_zero ⟨n, hn⟩
  unfold relJet at hz
  have h := congrArg (Int.cast : ℤ → ℂ) hz
  push_cast at h
  simp only [relForm, map_sub, map_add, map_smul, smul_eq_mul]
  have e1 : PowerSeries.coeff n (Q (X2.mul X2)) = (conv jx2 jx2 n : ℂ) := (tX2.mul tX2) n hn
  have e2 : PowerSeries.coeff n (Q (X2.mul Y2)) = (conv jx2 jy2 n : ℂ) := (tX2.mul tY2) n hn
  have e3 : PowerSeries.coeff n (Q (X2.mul YZ)) = (conv jx2 jyz n : ℂ) := (tX2.mul tYZ) n hn
  have e4 : PowerSeries.coeff n (Q (X2.mul Z2)) = (conv jx2 jz2 n : ℂ) := (tX2.mul tZ2) n hn
  have e5 : PowerSeries.coeff n (Q (Y2.mul YZ)) = (conv jy2 jyz n : ℂ) := (tY2.mul tYZ) n hn
  have e6 : PowerSeries.coeff n (Q (Y2.mul Z2)) = (conv jy2 jz2 n : ℂ) := (tY2.mul tZ2) n hn
  have e7 : PowerSeries.coeff n (Q (YZ.mul Z2)) = (conv jyz jz2 n : ℂ) := (tYZ.mul tZ2) n hn
  linear_combination e1 - e2 - 2 * e3 + 2 * e4 + 2 * e5 - 2 * e6 - 4 * e7 + h

/-- **The quartic relation `RB(f₀, h₁, h₂) = 0`, pointwise on `ℍ`.** -/
theorem relation_values (τ : ℍ) :
    let X := etaCuspForm 0 τ
    let Y := etaCuspForm 1 τ
    let Z := etaCuspForm 2 τ
    X ^ 4 - X ^ 2 * Y ^ 2 - 2 * X ^ 2 * Y * Z + 2 * X ^ 2 * Z ^ 2 + 2 * Y ^ 3 * Z -
      2 * Y ^ 2 * Z ^ 2 - 4 * Y * Z ^ 3 = 0 := by
  intro X Y Z
  have h := congrArg (fun f : ModularForm G24 8 => f τ) relForm_eq_zero
  change (X * X) * (X * X) - (X * X) * (Y * Y) - 2 * ((X * X) * (Y * Z)) +
    2 * ((X * X) * (Z * Z)) + 2 * ((Y * Y) * (Y * Z)) - 2 * ((Y * Y) * (Z * Z)) -
    4 * ((Y * Z) * (Z * Z)) = 0 at h
  linear_combination h

end

end Paper60.L24B

#print axioms Paper60.L24B.relForm_eq_zero
#print axioms Paper60.L24B.relation_values
