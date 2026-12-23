import Paper60.OpusBases.T1R3.RankData
import Paper60.Exceptional37Work.Cover
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm

/-! # Table 1 row 3 (`N = 25`, `Δ = {1, 7, 18, 24}`): four cusp forms, the quadric, the cubic

`H = Γ_Δ(25)` has index `150` and `X_Δ(25)` has genus four. The four products
`P_k = E (ej k) · A (aa (pa k))` of the weight-one series of `T1R3.Char` have the characters
`ψ^{j} εᵃ ε²` with `4 ∣ j + 5a + 10`, trivial on `Δ` (`prod_check`), so they are `H`-invariant.

**Cuspidality** (`ct_P_zero`, as in `Row40Hecke.MinusForms`). By Tau Ceti's
`constantTermAt_charE1MF`, at a cusp with lower-left entry `c` the constant term of
`E₁^{1,ψʲ}` vanishes when `5 ∣ c` and `25 ∤ c` (then `ψʲ(c) = 0`), and that of `E₁^{εᵃ,ε²}`
vanishes when `5 ∤ c` (no term) or `25 ∣ c` (then `εᵃ(−c/5) = ε²(c/5) = 0`). Constant terms are
multiplicative, so every constant term of `P_k` vanishes.

The coordinates `x_i = Σₖ (cnum_ik / cden_i) P_k` (Sage's echelon basis of `S₂(Γ_H(25))`) are cusp
forms with integral coefficient tables `jx i`; the quadric `Q` and the cubic `C` of
`T1R3.Data` hold by the Sturm bounds 51 and 76. The four forms, the nine products in `pairs` and
the fifteen in `triples` are linearly independent. -/

namespace Paper60.OpusBases.T1R3

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open TauCeti.EisensteinSeries
open UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `Γ_Δ(25)`, Table 1 row 3. -/
abbrev H : Subgroup SL(2, ℤ) := OpusFour.Table1Mask.T1Row3.H

abbrev Da : Subgroup (ZMod 25)ˣ := OpusFour.Table1Mask.T1Row3.Da

theorem H_le : H ≤ Gamma0 25 := gammaDelta_le_gamma0 25 Da

theorem H_index : H.index = 150 := by
  have hrel : H.relIndex (Gamma0 25) = 5 := by
    rw [Subgroup.relIndex, Level37.gammaDelta_subgroupOf 25 Da,
      Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 25) from
        Gamma0Map_toHomUnits_surjective (N := 25)),
      OpusFour.Table1Mask.T1Row3.Da_index]
  rw [← Subgroup.relIndex_mul_index H_le, hrel, OpusFour.Table1Mask.T1Row3.gamma0_index]

/-- `Γ_Δ(25)` inside `GL₂(ℝ)`. -/
abbrev HG : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

/-! ### Widths and Sturm lengths -/

theorem one_mem_G1 : (1 : ℝ) ∈ G1.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 25

theorem width_HG : HG.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_HG : (1 : ℝ) ∈ HG.strictPeriods := by
  have h := HG.strictWidthInfty_mem_strictPeriods
  rwa [width_HG] at h

theorem sturm4 : sturmLength HG 4 = 51 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

theorem sturm6 : sturmLength HG 6 = 76 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficients of sums and products (width one) -/

/-- The `n`-th `q`-expansion coefficient at width one. -/
abbrev Q1 (F : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion 1 F).coeff n

/-- A form whose first `76` coefficients are given by an integer table. -/
def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 76, Q1 F n = (a n : ℂ)

/-- A form whose first `76` coefficients are given by a table in `ℤ[ζ]`. -/
def TabZ (F : ℍ → ℂ) (a : ℕ → Z20) : Prop := ∀ n < 76, Q1 F n = toC20 (a n)

section Coefficients

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
include hΓ

theorem Q1_mul {k₁ k₂ : ℤ} (f : ModularForm Γ k₁) (g : ModularForm Γ k₂) (n : ℕ) :
    Q1 ⇑(f.mul g) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q1 f p.1 * Q1 g p.2 := by
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos hΓ, PowerSeries.coeff_mul]

theorem tabZ_mul {k₁ k₂ : ℤ} {f : ModularForm Γ k₁} {g : ModularForm Γ k₂}
    {a b c : ℕ → Z20} (hf : TabZ f a) (hg : TabZ g b) (hc : ∀ n < 76, zconv a b n = c n) :
    TabZ (f.mul g) c := by
  intro n hn
  rw [Q1_mul hΓ, ← hc n hn, zconv, toC20_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [toC20_mul20, hf p.1 (by omega), hg p.2 (by omega)]

theorem tab_mul {k₁ k₂ : ℤ} {f : ModularForm Γ k₁} {g : ModularForm Γ k₂} {a b : ℕ → ℤ}
    (hf : Tab f a) (hg : Tab g b) : Tab (f.mul g) (conv a b) := by
  intro n hn
  rw [Q1_mul hΓ, conv]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

end Coefficients

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 76, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

/-- The `n`-th coefficient as a linear functional on `M_k(Γ_Δ(25))`. -/
def cf (k : ℤ) (n : ℕ) : ModularForm HG k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_HG k)

theorem cf_apply {k : ℤ} (n : ℕ) (f : ModularForm HG k) : cf k n f = Q1 f n := rfl

/-! ### The weight-one series and their products on `Γ₁(25)` -/

theorem hodd_e : ∀ k : Fin 4, ej k % 2 = 1 := by decide

theorem hgcd_e : ∀ k : Fin 4, Nat.gcd (8 * ej k) 20 = 4 := by decide

theorem hodd_a : ∀ k : Fin 2, aa k % 2 = 1 := by decide

theorem prim_e (k : Fin 4) : (ψ ^ ej k).IsPrimitive := ψpow_isPrimitive _ (hgcd_e k)

theorem prim_a (k : Fin 2) : (ε ^ aa k).IsPrimitive := by
  fin_cases k
  · exact ε_isPrimitive
  · exact ε3_isPrimitive

/-- `E'_k = E (ej k)`. -/
def E' (k : Fin 4) : ModularForm G1 1 := E (ej k)

/-- `A'_k = A (aa k)`. -/
def A' (k : Fin 2) : ModularForm G1 1 := A (aa k)

theorem tab_E' (k : Fin 4) : TabZ (E' k) (gdz20 (le k)) := by
  intro n hn
  rw [← chk_e k n hn]
  exact coeff_E (ej k) (hodd_e k) (prim_e k) n

theorem tab_A' (k : Fin 2) : TabZ (A' k) (gdz20 (la k)) := by
  intro n hn
  rw [← chk_a k n hn]
  exact coeff_A (aa k) (hodd_a k) (prim_a k) n

/-- The products `P_k = E'_k · A'_{pa k}`. -/
def P (k : Fin 4) : ModularForm G1 2 := (E' k).mul (A' (pa k))

theorem tab_P (k : Fin 4) : TabZ (P k) (gdz20 (lp k)) :=
  tabZ_mul one_mem_G1 (tab_E' _) (tab_A' _) (chk_p k)

/-! ### Cuspidality of the products -/

theorem not_isUnit_of_dvd (c : ℤ) (h5 : (5 : ℤ) ∣ c) : ¬ IsUnit ((c : ℤ) : ZMod 25) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  intro hu
  have := hu.isUnit_of_dvd' (show (5 : ℤ) ∣ ((25 : ℕ) : ℤ) by norm_num) h5
  norm_num [Int.isUnit_iff] at this

theorem ct_E_zero (k : Fin 4) (γ : SL(2, ℤ)) (h5 : (5 : ℤ) ∣ γ 1 0)
    (h25 : ¬ (25 : ℤ) ∣ γ 1 0) : constantTermAt γ (E' k) = 0 := by
  have hu := not_isUnit_of_dvd (γ 1 0) h5
  rw [E', E, map_smul, normalizedCharE1MF_def, map_smul,
    constantTermAt_charE1MF _ _ DirichletCharacter.isPrimitive_one_level_one (prim_e k) γ]
  simp only [Nat.cast_ofNat, h25, ite_false, zero_mul, Int.ediv_one, Nat.cast_one, one_dvd,
    ite_true, MulChar.map_nonunit _ hu, sub_zero, smul_zero]

theorem ct_A_zero (k : Fin 2) (γ : SL(2, ℤ)) (h : ¬ (5 : ℤ) ∣ γ 1 0 ∨ (25 : ℤ) ∣ γ 1 0) :
    constantTermAt γ (A' k) = 0 := by
  rw [A', A, normalizedCharE1MF_def, map_smul,
    constantTermAt_charE1MF _ _ (prim_a k) ε2_isPrimitive γ]
  rcases h with h5 | ⟨m, hm⟩
  · simp only [Nat.cast_ofNat, h5, ite_false, zero_mul, sub_zero, smul_zero]
  · have h1 : ((-(γ 1 0 / 5) : ℤ) : ZMod 5) = 0 := by
      rw [hm, show 25 * m / 5 = 5 * m by omega]
      push_cast
      rw [show (5 : ZMod 5) = 0 from rfl]
      ring
    have h2 : ((γ 1 0 / 5 : ℤ) : ZMod 5) = 0 := by
      rw [hm, show 25 * m / 5 = 5 * m by omega]
      push_cast
      rw [show (5 : ZMod 5) = 0 from rfl]
      ring
    simp only [Nat.cast_ofNat, h1, h2, MulChar.map_zero, zero_mul, ite_self, sub_zero, smul_zero]

/-- **Every constant term of `P_k` vanishes.** -/
theorem ct_P_zero (k : Fin 4) (γ : SL(2, ℤ)) : constantTermAt γ (P k) = 0 := by
  change constantTermAt γ ((E' k).mul (A' (pa k))) = 0
  rw [constantTermAt_mul]
  by_cases h : (5 : ℤ) ∣ γ 1 0 ∧ ¬ (25 : ℤ) ∣ γ 1 0
  · rw [ct_E_zero k γ h.1 h.2, zero_mul]
  · rw [ct_A_zero (pa k) γ (by tauto), mul_zero]

theorem zero_P (k : Fin 4) (s : SL(2, ℤ)) : IsZeroAtImInfty (⇑(P k) ∣[(2 : ℤ)] s) := by
  have hmem : P k ∈ cuspFormSubmodule G1 2 := by
    rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
    exact ct_P_zero k
  obtain ⟨g, hg⟩ := hmem
  have h := CuspFormClass.zero_at_infty_slash g s
  have e : ⇑g = ⇑(P k) := congrArg (fun f : ModularForm G1 2 ↦ ⇑f) hg
  rwa [e] at h

/-! ### Invariance under `Γ_Δ(25)` -/

/-- Weight-`k` invariance under `H = Γ_Δ(25)`. -/
def IsH (k : ℤ) (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[k] γ = f

theorem prod_check :
    ∀ k : Fin 4, ∀ d ∈ ([1, 7, 18, 24] : List ℕ), prodChar (ej k) (aa (pa k)) d = one20 := by
  decide +kernel

theorem isH_P (k : Fin 4) : IsH 2 ⇑(P k) := fun γ hγ ↦ by
  have hγ0 : γ ∈ Gamma0 25 := H_le hγ
  have hj : ej k ≠ 0 := by have := hodd_e k; omega
  have ha : aa (pa k) ≠ 0 := by have := hodd_a (pa k); omega
  have e1 : ⇑(E' k) ∣[(1 : ℤ)] γ = (ψ ^ ej k) (dd γ) • ⇑(E' k) := by
    rw [SL_slash]; exact slash_E _ γ hγ0
  have e2 : ⇑(A' (pa k)) ∣[(1 : ℤ)] γ =
      ((ε ^ aa (pa k)) (dd5 γ) * (ε ^ 2) (dd5 γ)) • ⇑(A' (pa k)) := by
    rw [SL_slash]; exact slash_A _ γ hγ0
  change (⇑(E' k) * ⇑(A' (pa k))) ∣[(1 + 1 : ℤ)] γ = ⇑(E' k) * ⇑(A' (pa k))
  rw [mul_slash_SL2, e1, e2, smul_mul_smul_comm, char_mul _ _ hj ha (prod_check k) γ hγ,
    one_smul]

theorem G1_le_HG : G1 ≤ HG := Subgroup.map_mono (gamma1_le_gammaDelta 25 Da)

instance : G1.IsFiniteRelIndex HG := inferInstance

/-- An `H`-invariant form on `Γ₁(25)` as a form on `Γ_Δ(25)`. -/
def toH {k : ℤ} (f : ModularForm G1 k) (hf : IsH k ⇑f) : ModularForm HG k where
  toFun := f
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    exact hf γ hγ
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' hc.of_isFiniteRelIndex

/-- The products on `Γ_Δ(25)`. -/
def PH (k : Fin 4) : ModularForm HG 2 := toH (P k) (isH_P k)

/-- A modular form on `Γ_Δ(25)` all of whose `SL₂(ℤ)`-slashes vanish at `i∞`, as a cusp form. -/
def cuspOf (f : ModularForm HG 2) (h : ∀ s : SL(2, ℤ), IsZeroAtImInfty (⇑f ∣[(2 : ℤ)] s)) :
    CuspForm HG 2 where
  toSlashInvariantForm := f.toSlashInvariantForm
  holo' := f.holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ h γ

/-- The products as cusp forms on `Γ_Δ(25)`. -/
def PC (k : Fin 4) : CuspForm HG 2 := cuspOf (PH k) (zero_P k)

/-! ### The four coordinates -/

/-- **The four cusp forms** `x_i = Σₖ (cnum_ik / cden_i) P_k` on `Γ_Δ(25)`. -/
def x (i : Fin 4) : CuspForm HG 2 := ∑ k, (toC20 (cnum i k) / cden i) • PC k

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 4) : ModularForm HG 2 := CuspForm.toModularFormₗ (x j)

theorem Y'_eq (j : Fin 4) : Y' j = ∑ k, (toC20 (cnum j k) / cden j) • PH k := by
  simp only [Y', x, map_sum, map_smul]
  rfl

theorem cden_ne (i : Fin 4) : (cden i : ℂ) ≠ 0 := by
  fin_cases i <;> norm_num [cden]

theorem tab_Y' (i : Fin 4) : Tab (Y' i) (jx i) := by
  intro n hn
  rw [← cf_apply, Y'_eq, map_sum]
  simp only [map_smul, smul_eq_mul, cf_apply]
  have hP (k : Fin 4) : Q1 ⇑(PH k) n = toC20 (gdz20 (lp k) n) := tab_P k n hn
  simp only [hP]
  have he := congrArg toC20 (chk_x i n hn)
  rw [toC20_sum, toC20_int] at he
  simp only [toC20_mul20] at he
  push_cast at he
  have hc := cden_ne i
  have key : ∑ k, toC20 (cnum i k) / (cden i : ℂ) * toC20 (gdz20 (lp k) n) =
      (∑ k, toC20 (cnum i k) * toC20 (gdz20 (lp k) n)) / (cden i : ℂ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [key, he, mul_div_cancel_left₀ _ hc]

theorem x_apply (i : Fin 4) (τ : ℍ) : x i τ = Y' i τ := rfl

/-- `x₃ = q⁴ + …` is not zero. -/
theorem x3_ne : x 3 ≠ 0 := by
  intro h
  have e := tab_Y' 3 4 (by norm_num)
  have h0 : Y' 3 = 0 := by rw [Y', h, map_zero]
  rw [h0, ← cf_apply, map_zero] at e
  have : jx 3 4 = 1 := by decide
  rw [this] at e
  norm_num at e

theorem tab2 (a b : Fin 4) : Tab ((Y' a).mul (Y' b)) (jq a b) :=
  (tab_mul one_mem_HG (tab_Y' a) (tab_Y' b)).congr fun n ↦ jq_check a b n

theorem tab3 (a b c : Fin 4) : Tab (((Y' a).mul (Y' b)).mul (Y' c)) (cubeJet a b c) :=
  tab_mul one_mem_HG (tab2 a b) (tab_Y' c)

/-! ### The quadric and the cubic -/

def quadForm : ModularForm HG 4 :=
  -(Y' 0).mul (Y' 2) + (Y' 1).mul (Y' 1) - (Y' 1).mul (Y' 3) + (2 : ℂ) • (Y' 2).mul (Y' 3) -
    (Y' 3).mul (Y' 3)

theorem quadForm_eq_zero : quadForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_HG]
  change cf 4 n quadForm = cf 4 n 0
  have h (a b : Fin 4) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n (by omega)
  simp only [quadForm, map_add, map_sub, map_neg, map_smul, smul_eq_mul, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check ⟨n, by omega⟩)
  push_cast at hz
  linear_combination hz

/-- The cubic monomial `x_a x_b x_c` as a weight-six form. -/
abbrev m3 (a b c : Fin 4) : ModularForm HG 6 := ((Y' a).mul (Y' b)).mul (Y' c)

def cubicForm : ModularForm HG 6 :=
  -m3 0 0 3 + m3 0 1 2 + m3 0 2 3 + m3 0 3 3 - m3 1 1 2 + m3 1 2 3 - m3 1 3 3 - m3 2 2 3

theorem cubicForm_eq_zero : cubicForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm6] at hn
  rw [width_HG]
  change cf 6 n cubicForm = cf 6 n 0
  have h (a b c : Fin 4) : cf 6 n (m3 a b c) = (cubeJet a b c n : ℂ) := tab3 a b c n hn
  simp only [cubicForm, map_add, map_sub, map_neg, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (cubic_check ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The canonical quadric** for the cusp forms. -/
theorem x_quad (τ : ℍ) :
    x 1 τ ^ 2 - x 0 τ * x 2 τ - x 1 τ * x 3 τ + 2 * x 2 τ * x 3 τ - x 3 τ ^ 2 = 0 := by
  have h := congrArg (fun F : ModularForm HG 4 ↦ F τ) quadForm_eq_zero
  simp only [quadForm, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_neg, FunLike.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v (a b : Fin 4) : ((Y' a).mul (Y' b)) τ = x a τ * x b τ := rfl
  simp only [v] at h
  linear_combination h

/-- **The canonical cubic** for the cusp forms. -/
theorem x_cubic (τ : ℍ) :
    x 0 τ * x 1 τ * x 2 τ - x 1 τ ^ 2 * x 2 τ - x 0 τ ^ 2 * x 3 τ + x 0 τ * x 2 τ * x 3 τ +
      x 1 τ * x 2 τ * x 3 τ - x 2 τ ^ 2 * x 3 τ + x 0 τ * x 3 τ ^ 2 - x 1 τ * x 3 τ ^ 2 = 0 := by
  have h := congrArg (fun F : ModularForm HG 6 ↦ F τ) cubicForm_eq_zero
  simp only [cubicForm, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_neg, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, zero_apply] at h
  have v (a b c : Fin 4) : m3 a b c τ = x a τ * x b τ * x c τ := rfl
  simp only [v] at h
  linear_combination h

/-! ### Independence -/

/-- A scaled integral right inverse of a sample matrix of coefficients certifies independence. -/
theorem independent_of_samples {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ}
    (m : ι → ModularForm HG k) (s : ι → ℕ) (V W : ι → ι → ℤ) {D : ℤ} (hD : D ≠ 0)
    (hv : ∀ j t, Q1 (m j) (s t) = (V j t : ℂ))
    (hw : ∀ i j, ∑ t, V i t * W t j = if i = j then D else 0) : LinearIndependent ℂ m := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have hc (t : ι) : ∑ j, c j * (V j t : ℂ) = 0 := by
    have e := congrArg (cf k (s t)) h
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, cf_apply, hv] at e
    exact e
  have hi (j : ι) : ∑ t, (V j t : ℂ) * (W t i : ℂ) = if j = i then (D : ℂ) else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (hw j i)
    push_cast at e
    rw [e]
  have hzero : (∑ t, (∑ j, c j * (V j t : ℂ)) * (W t i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp only [← Finset.mul_sum, hi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (by exact_mod_cast hD)

theorem sections_independent : LinearIndependent ℂ Y' :=
  independent_of_samples Y' secSample (fun j t ↦ jx j (secSample t)) secInv (by norm_num)
    (fun j t ↦ tab_Y' j _ (secSample_lt t)) secCheck

theorem products_independent :
    LinearIndependent ℂ (fun a : Fin 9 ↦ (Y' (pairs a).1).mul (Y' (pairs a).2)) :=
  independent_of_samples _ prodSample prodVal prodInv (by norm_num)
    (fun j t ↦ (tab2 _ _ _ (prodSample_lt t)).trans (by exact_mod_cast prodVal_check j t))
    prodCheck

theorem cubic_independent :
    LinearIndependent ℂ (fun a : Fin 15 ↦
      ((Y' (triples a).1).mul (Y' (triples a).2.1)).mul (Y' (triples a).2.2)) :=
  independent_of_samples _ cubSample cubVal cubInv (by norm_num)
    (fun j t ↦ (tab3 _ _ _ _ (cubSample_lt t)).trans (by exact_mod_cast cubVal_check j t))
    cubCheck

end

end Paper60.OpusBases.T1R3

#print axioms Paper60.OpusBases.T1R3.ct_P_zero
#print axioms Paper60.OpusBases.T1R3.x
#print axioms Paper60.OpusBases.T1R3.x3_ne
#print axioms Paper60.OpusBases.T1R3.x_quad
#print axioms Paper60.OpusBases.T1R3.x_cubic
#print axioms Paper60.OpusBases.T1R3.sections_independent
#print axioms Paper60.OpusBases.T1R3.products_independent
#print axioms Paper60.OpusBases.T1R3.cubic_independent
