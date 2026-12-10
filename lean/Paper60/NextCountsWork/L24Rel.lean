import Paper60.NextCountsWork.L24Jets
import Paper60.NextCountsWork.L24Poly
import Paper60.NextCountsWork.L21Genus
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # The quartic relation among `f₀, g₁, g₂` on the actual curve `X_Δ(24)`

`X⁴ − X²Y² − 2X²YZ − 2X²Z² − 2Y³Z − 6Y²Z² − 4YZ³ = 0` for `X = f₀`, `Y = g₁`, `Z = g₂`,
as an identity of weight-eight forms on `Γ_Δ(24)` (Sturm length `8 · 96 / 12 + 1 = 65`),
hence pointwise on `ℍ` (`relation_values`).  In the coordinates
`(X : g₁ + (1+i)g₂ : g₁ + (1−i)g₂)` this is `L24Poly.GP = 0` (`GP_values`). -/

namespace Paper60.L24

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

abbrev H24 : Subgroup SL(2, ℤ) := gammaDelta 24 D24
abbrev G24 : Subgroup (GL (Fin 2) ℝ) := H24.map (mapGL ℝ)

theorem width_one : G24.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem D24_index : D24.index = 2 := (NormalizerLean.Table1.indices 1).1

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
  X2.mul X2 - X2.mul Y2 - (2 : ℂ) • X2.mul YZ - (2 : ℂ) • X2.mul Z2 - (2 : ℂ) • Y2.mul YZ -
    (6 : ℂ) • Y2.mul Z2 - (4 : ℂ) • YZ.mul Z2

/-- Weight-four jets `x², y², z², yz` (data from `level24/GenW4.lean`, checked below). -/
def w4Data : Fin 4 → Array ℤ := ![
  #[0, 0, 1, 0, -2, 0, -3, 0, 4, 0, 6, 0, 6, 0, -16, 0, -8, 0, 9, 0, -12, 0, 12, 0, -12, 0, 38, 0, 32, 0, -18, 0, 16, 0, -126, 0, -18, 0, 20, 0, 24, 0, 48, 0, -24, 0, 168, 0, 24, 0, -89, 0, -76, 0, -27, 0, -64, 0, 30, 0, 36, 0, -88, 0, -32],
  #[0, 0, 1, -4, 2, 8, -3, -12, -4, 16, 6, -4, -6, 0, -16, 20, 8, -32, 9, 36, 12, -72, 12, 32, 12, -48, 38, 8, -32, 24, -18, 12, -16, 80, -126, -24, 18, 144, 20, -112, -24, 48, 48, -132, 24, 40, 168, -168, -24, 48, -89, -32, 76, -40, -27, 120, 64, -32, 30, 164, -36, -336, -88, 276, 32],
  #[0, 0, 0, 0, 1, 2, -3, -8, -2, 6, 12, 8, -3, -4, -12, 0, 4, -20, 0, 0, 6, 6, -12, 32, 6, 16, 24, -24, -16, -42, 18, 24, -8, -18, -72, -24, 9, 64, 60, -24, -12, 60, 12, -16, 12, 6, 48, -96, -12, -40, -144, 72, 38, 62, -27, -32, 32, 18, 132, 80, -18, -184, -36, 72, 16],
  #[0, 0, 0, 1, -1, -5, 3, 9, 2, -7, -12, 1, 3, 6, 12, -11, -4, 14, 0, -21, -6, 21, 12, -20, -6, 12, -24, 10, 16, 9, -18, -21, 8, 1, 72, 30, -9, -84, -60, 52, 12, -54, -12, 69, -12, -31, -48, 102, 12, -24, 144, -40, -38, 13, 27, -30, -32, -37, -132, -161, 18, 216, 36, -87, -16]]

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
  conv jx2 jx2 n - conv jx2 jy2 n - 2 * conv jx2 jyz n - 2 * conv jx2 jz2 n -
    2 * conv jy2 jyz n - 6 * conv jy2 jz2 n - 4 * conv jyz jz2 n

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
  have hQ : ∀ {f : ModularForm G24 8} {a : ℕ → ℤ}, Tab f a →
      PowerSeries.coeff n (Q f) = (a n : ℂ) := fun h => h n hn
  have hz : relJet n = 0 := relJet_zero ⟨n, hn⟩
  unfold relJet at hz
  have h := congrArg (Int.cast : ℤ → ℂ) hz
  push_cast at h
  simp only [relForm, map_sub, map_smul, smul_eq_mul]
  have e1 : PowerSeries.coeff n (Q (X2.mul X2)) = (conv jx2 jx2 n : ℂ) := (tX2.mul tX2) n hn
  have e2 : PowerSeries.coeff n (Q (X2.mul Y2)) = (conv jx2 jy2 n : ℂ) := (tX2.mul tY2) n hn
  have e3 : PowerSeries.coeff n (Q (X2.mul YZ)) = (conv jx2 jyz n : ℂ) := (tX2.mul tYZ) n hn
  have e4 : PowerSeries.coeff n (Q (X2.mul Z2)) = (conv jx2 jz2 n : ℂ) := (tX2.mul tZ2) n hn
  have e5 : PowerSeries.coeff n (Q (Y2.mul YZ)) = (conv jy2 jyz n : ℂ) := (tY2.mul tYZ) n hn
  have e6 : PowerSeries.coeff n (Q (Y2.mul Z2)) = (conv jy2 jz2 n : ℂ) := (tY2.mul tZ2) n hn
  have e7 : PowerSeries.coeff n (Q (YZ.mul Z2)) = (conv jyz jz2 n : ℂ) := (tYZ.mul tZ2) n hn
  linear_combination e1 - e2 - 2 * e3 - 2 * e4 - 2 * e5 - 6 * e6 - 4 * e7 + h

/-- **The quartic relation, pointwise on `ℍ`.** -/
theorem relation_values (τ : ℍ) :
    let X := etaCuspForm 0 τ
    let Y := etaCuspForm 1 τ
    let Z := etaCuspForm 2 τ
    X ^ 4 - X ^ 2 * Y ^ 2 - 2 * X ^ 2 * Y * Z - 2 * X ^ 2 * Z ^ 2 - 2 * Y ^ 3 * Z -
      6 * Y ^ 2 * Z ^ 2 - 4 * Y * Z ^ 3 = 0 := by
  intro X Y Z
  have h := congrArg (fun f : ModularForm G24 8 => f τ) relForm_eq_zero
  change (X * X) * (X * X) - (X * X) * (Y * Y) - 2 * ((X * X) * (Y * Z)) -
    2 * ((X * X) * (Z * Z)) - 2 * ((Y * Y) * (Y * Z)) - 6 * ((Y * Y) * (Z * Z)) -
    4 * ((Y * Z) * (Z * Z)) = 0 at h
  linear_combination h

/-- In the coordinates `(f₀ : g₁ + (1+i)g₂ : g₁ + (1−i)g₂)` the relation is `Gq = 0`. -/
theorem Gq_values (τ : ℍ) :
    Gq ![etaCuspForm 0 τ, etaCuspForm 1 τ + (1 + Complex.I) * etaCuspForm 2 τ,
      etaCuspForm 1 τ + (1 - Complex.I) * etaCuspForm 2 τ] = 0 := by
  have h := relation_values τ
  simp only at h
  simp only [Gq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hI := Complex.I_sq
  generalize etaCuspForm 0 τ = X at h ⊢
  generalize etaCuspForm 1 τ = Y at h ⊢
  generalize etaCuspForm 2 τ = Z at h ⊢
  linear_combination 4 * h + (8 * (Y + Z) ^ 3 * Z + 8 * (Y + Z) * Z ^ 3 * (Complex.I ^ 2 - 1) +
    4 * X ^ 2 * Z ^ 2) * hI

end

end Paper60.L24

#print axioms Paper60.L24.relForm_eq_zero
#print axioms Paper60.L24.relation_values
#print axioms Paper60.L24.Gq_values
