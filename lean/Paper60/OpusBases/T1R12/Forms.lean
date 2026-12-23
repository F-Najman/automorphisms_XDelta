import Paper60.OpusBases.T1R12.RankData
import Paper60.OpusBases.T1Row12Cusp
import Paper60.Exceptional37Work.Cover
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # Table 1 row 12 (`N = 36`, `Δ = {1, 17, 19, 35}`): seven cusp forms and the ten quadrics

`H = Γ_Δ(36)` has index `216` and `X_Δ(36)` has genus seven. With the five weight-one series
`S k` of `T1R12.Char` (`A₁, A₂, B, C₁, C₂`), the seven products `P_k = S (pa k) · S (pb k)` are

* **cusp forms**: at every cusp `a/c` one of the two factors has constant term zero (`ct_S`, with
  the cusp conditions `vanS`; `van_cases` is a divisibility check), and constant terms are
  multiplicative;
* **`H`-invariant**: their characters `α₁β₁α₂β₂` are trivial on `Δ` (`prod_check`).

The toric coordinates `zᵢ = Σₖ (cnum_ik / 72) P_k` (`z`) have coefficient tables `jz i` in `ℤ[ω]`.
They satisfy the nine binomials `z₁z₄ = z₂z₅ = z₃z₆ = z₀²`, `z₁z₃ = z₀z₂`, `z₂z₄ = z₀z₃`,
`z₃z₅ = z₀z₄`, `z₄z₆ = z₀z₅`, `z₁z₅ = z₀z₆`, `z₂z₆ = z₀z₁` and the curve quadric
`z₁z₂ + ω z₂z₃ + ω z₃z₄ + z₄z₅ + ω² z₅z₆ + ω² z₆z₁` by the weight-four Sturm bound 73
(`z_Q0`, …, `z_Q9`). The seven forms and the eighteen products in `pairs` are linearly independent
(`sections_independent`, `products_independent`; sample matrices with scaled inverses over `ℤ[ω]`). -/

namespace Paper60.OpusBases.T1R12

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Filter Topology
open Paper60.L21 (Q1 ω toC wmul toC_wmul ω_sq toC_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

/-- `Γ_Δ(36)`, Table 1 row 12. -/
abbrev H : Subgroup SL(2, ℤ) := OpusFour.Table1Mask.T1Row12.H

abbrev Da : Subgroup (ZMod 36)ˣ := OpusFour.Table1Mask.T1Row12.Da

theorem H_le : H ≤ Gamma0 36 := gammaDelta_le_gamma0 36 Da

theorem H_index : H.index = 216 := by
  have hrel : H.relIndex (Gamma0 36) = 3 := by
    rw [Subgroup.relIndex, Level37.gammaDelta_subgroupOf 36 Da,
      Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 36) from
        Gamma0Map_toHomUnits_surjective (N := 36)),
      OpusFour.Table1Mask.T1Row12.Da_index]
  rw [← Subgroup.relIndex_mul_index H_le, hrel, OpusFour.Table1Mask.T1Row12.gamma0_index]

/-- `Γ_Δ(36)` inside `GL₂(ℝ)`. -/
abbrev HG : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem width_HG : HG.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_HG : (1 : ℝ) ∈ HG.strictPeriods := by
  have h := HG.strictWidthInfty_mem_strictPeriods
  rwa [width_HG] at h

theorem sturm4 : sturmLength HG 4 = 73 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables in `ℤ[ω]` -/

/-- A form whose first `73` coefficients are given by a table in `ℤ[ω]`. -/
def TabW (F : ℍ → ℂ) (a : ℕ → ℤ × ℤ) : Prop := ∀ n < 73, Q1 F n = toC (a n)

section Coefficients

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
include hΓ

theorem Q1_mul {k₁ k₂ : ℤ} (f : ModularForm Γ k₁) (g : ModularForm Γ k₂) (n : ℕ) :
    Q1 ⇑(f.mul g) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q1 f p.1 * Q1 g p.2 := by
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos hΓ, PowerSeries.coeff_mul]

theorem tabW_mul {k₁ k₂ : ℤ} {f : ModularForm Γ k₁} {g : ModularForm Γ k₂}
    {a b c : ℕ → ℤ × ℤ} (hf : TabW f a) (hg : TabW g b) (hc : ∀ n < 73, wconv a b n = c n) :
    TabW (f.mul g) c := by
  intro n hn
  rw [Q1_mul hΓ, ← hc n hn, wconv, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [toC_wmul, hf p.1 (by omega), hg p.2 (by omega)]

end Coefficients

/-- The `n`-th coefficient as a linear functional on `M_k(Γ_Δ(36))`. -/
def cf (k : ℤ) (n : ℕ) : ModularForm HG k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_HG k)

theorem cf_apply {k : ℤ} (n : ℕ) (f : ModularForm HG k) : cf k n f = Q1 f n := rfl

/-! ### The products on `Γ₁(36)` -/

theorem tab_S (k : Fin 5) : TabW (S k) (gdw (le k)) := by
  intro n hn
  rw [Q1, coeff_S, chk_e k n hn]

/-- The products `P_k = S (pa k) · S (pb k)`. -/
def P (k : Fin 7) : ModularForm G1 2 := (S (pa k)).mul (S (pb k))

theorem tab_P (k : Fin 7) : TabW (P k) (gdw (lp k)) :=
  tabW_mul one_mem_G1 (tab_S _) (tab_S _) (chk_p k)

/-! ### Cuspidality of the products -/

theorem vAB : ∀ c : ℤ, vA c ∨ vB c := by intro c; unfold vA vB; omega
theorem vAC : ∀ c : ℤ, vA c ∨ vC c := by intro c; unfold vA vC; omega
theorem vBC : ∀ c : ℤ, vB c ∨ vC c := by intro c; unfold vB vC; omega

/-- At every cusp one of the two factors has constant term zero. -/
theorem van_cases : ∀ k : Fin 7, ∀ c : ℤ, vanS (pa k) c ∨ vanS (pb k) c := by
  intro k c
  fin_cases k
  · exact vAC c
  · exact vAB c
  · exact vAC c
  · exact vBC c
  · exact vAB c
  · exact vAC c
  · exact vBC c

/-- **Every constant term of `P_k` vanishes.** -/
theorem ct_P (k : Fin 7) (γ : SL(2, ℤ)) : constantTermAt γ (P k) = 0 := by
  change constantTermAt γ ((S (pa k)).mul (S (pb k))) = 0
  rw [constantTermAt_mul]
  rcases van_cases k (γ 1 0) with h | h
  · rw [ct_S _ γ h, zero_mul]
  · rw [ct_S _ γ h, mul_zero]

theorem zero_P (k : Fin 7) (s : SL(2, ℤ)) : IsZeroAtImInfty (⇑(P k) ∣[(2 : ℤ)] s) := by
  have hmem : P k ∈ cuspFormSubmodule G1 2 := by
    rw [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
    exact ct_P k
  obtain ⟨g, hg⟩ := hmem
  have h := CuspFormClass.zero_at_infty_slash g s
  have e : ⇑g = ⇑(P k) := congrArg (fun f : ModularForm G1 2 ↦ ⇑f) hg
  rwa [e] at h

/-! ### Invariance under `Γ_Δ(36)` -/

/-- Weight-`k` invariance under `H = Γ_Δ(36)`. -/
def IsH (k : ℤ) (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[k] γ = f

theorem mem_H (γ : SL(2, ℤ)) (hγ : γ ∈ H) : γ ∈ Gamma0 36 ∧ dd γ ∈ T1Row12Cusp.RS :=
  ⟨H_le hγ, ((T1Row12Cusp.mem_H_iff' γ).mp hγ).2⟩

theorem RS_val : ∀ x : ZMod 36, x ∈ T1Row12Cusp.RS → x.val ∈ ([1, 17, 19, 35] : List ℕ) := by
  decide

/-- **The characters of the products are trivial on `Δ`.** -/
theorem prod_check : ∀ k : Fin 7, ∀ d ∈ ([1, 17, 19, 35] : List ℕ),
    wmul (charT (pa k) d) (charT (pb k) d) = (1, 0) := by
  decide

theorem isH_P (k : Fin 7) : IsH 2 ⇑(P k) := fun γ hγ ↦ by
  obtain ⟨h0, hS⟩ := mem_H γ hγ
  have e1 : ⇑(S (pa k)) ∣[(1 : ℤ)] γ = toC (charT (pa k) (dd γ).val) • ⇑(S (pa k)) := by
    rw [SL_slash]; exact slash_S _ γ h0
  have e2 : ⇑(S (pb k)) ∣[(1 : ℤ)] γ = toC (charT (pb k) (dd γ).val) • ⇑(S (pb k)) := by
    rw [SL_slash]; exact slash_S _ γ h0
  change (⇑(S (pa k)) * ⇑(S (pb k))) ∣[(1 + 1 : ℤ)] γ = ⇑(S (pa k)) * ⇑(S (pb k))
  rw [mul_slash_SL2, e1, e2, smul_mul_smul_comm, ← toC_wmul,
    prod_check k _ (RS_val _ hS), toC_one_zero, one_smul]

theorem G1_le_HG : G1 ≤ HG := Subgroup.map_mono (gamma1_le_gammaDelta 36 Da)

instance : G1.IsFiniteRelIndex HG := inferInstance

/-- An `H`-invariant form on `Γ₁(36)` as a form on `Γ_Δ(36)`. -/
def toH {k : ℤ} (f : ModularForm G1 k) (hf : IsH k ⇑f) : ModularForm HG k where
  toFun := f
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    exact hf γ hγ
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' hc.of_isFiniteRelIndex

/-- The products on `Γ_Δ(36)`. -/
def PH (k : Fin 7) : ModularForm HG 2 := toH (P k) (isH_P k)

theorem tab_PH (k : Fin 7) : TabW (PH k) (gdw (lp k)) := tab_P k

/-- A modular form on `Γ_Δ(36)` all of whose `SL₂(ℤ)`-slashes vanish at `i∞`, as a cusp form. -/
def cuspOf (f : ModularForm HG 2) (h : ∀ s : SL(2, ℤ), IsZeroAtImInfty (⇑f ∣[(2 : ℤ)] s)) :
    CuspForm HG 2 where
  toSlashInvariantForm := f.toSlashInvariantForm
  holo' := f.holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ h γ

/-- The products as cusp forms on `Γ_Δ(36)`. -/
def PC (k : Fin 7) : CuspForm HG 2 := cuspOf (PH k) (zero_P k)

/-! ### The seven coordinates -/

/-- **The toric coordinates** `zᵢ = Σₖ (cnum_ik / 72) P_k`. -/
def z (i : Fin 7) : CuspForm HG 2 := ∑ k, (toC (cnum i k) / 72) • PC k

/-- The coordinates as modular forms. -/
abbrev Y' (j : Fin 7) : ModularForm HG 2 := CuspForm.toModularFormₗ (z j)

theorem Y'_eq (j : Fin 7) : Y' j = ∑ k, (toC (cnum j k) / 72) • PH k := by
  simp only [Y', z, map_sum, map_smul]
  rfl

theorem tab_Y' (i : Fin 7) : TabW (Y' i) (jz i) := by
  intro n hn
  rw [← cf_apply, Y'_eq, map_sum]
  simp only [map_smul, smul_eq_mul, cf_apply]
  have hP (k : Fin 7) : Q1 ⇑(PH k) n = toC (gdw (lp k) n) := tab_PH k n hn
  simp only [hP]
  have he := congrArg toC (chk_z i n hn)
  rw [map_sum, toC_wmul] at he
  simp only [toC_wmul] at he
  have h72 : toC (72, 0) = 72 := by simp [toC_apply]
  rw [h72] at he
  have hs : ∑ x, toC (cnum i x) / 72 * toC (gdw (lp x) n) =
      (∑ x, toC (cnum i x) * toC (gdw (lp x) n)) / 72 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs, he]
  ring

theorem z_apply (i : Fin 7) (τ : ℍ) : z i τ = Y' i τ := rfl

/-- `z₀ = q + …` is not zero. -/
theorem z0_ne : z 0 ≠ 0 := by
  intro h
  have e := tab_Y' 0 1 (by norm_num)
  have h0 : Y' 0 = 0 := by rw [Y', h, map_zero]
  rw [h0, ← cf_apply, map_zero] at e
  have : jz 0 1 = (1, 0) := by decide
  rw [this, toC_one_zero] at e
  norm_num at e

theorem tab2 (a b : Fin 7) : TabW ((Y' a).mul (Y' b)) (jq a b) :=
  tabW_mul one_mem_HG (tab_Y' a) (tab_Y' b) (fun _ _ ↦ rfl)

/-! ### The ten quadrics -/

/-- A weight-four form whose first 73 coefficients vanish is zero (Sturm bound). -/
theorem eq_zero_of_coeff {F : ModularForm HG 4} (h : ∀ n < 73, cf 4 n F = 0) : F = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_HG]
  change cf 4 n F = cf 4 n 0
  rw [h n hn, map_zero]

/-- Evaluation at `τ` as a linear functional on weight-four forms. -/
def ev (τ : ℍ) : ModularForm HG 4 →ₗ[ℂ] ℂ :=
  { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }

/-- Products `PP a b = z_a z_b` as weight-four forms. -/
abbrev PP (a b : Fin 7) : ModularForm HG 4 := (Y' a).mul (Y' b)

theorem ev_PP (τ : ℍ) (a b : Fin 7) : ev τ (PP a b) = z a τ * z b τ := rfl

theorem cf_PP {n : ℕ} (hn : n < 73) (a b : Fin 7) : cf 4 n (PP a b) = toC (jq a b n) :=
  tab2 a b n hn

/-- **A binomial** `z_a z_b = z_c z_d` from its coefficient check. -/
theorem z_binom (a b c d : Fin 7) (h : ∀ n : Fin 73, jq a b n = jq c d n) (τ : ℍ) :
    z a τ * z b τ = z c τ * z d τ := by
  have h0 : PP a b - PP c d = 0 := eq_zero_of_coeff fun n hn ↦ by
    rw [map_sub, cf_PP hn, cf_PP hn, h ⟨n, hn⟩, sub_self]
  have e := congrArg (ev τ) h0
  rw [map_sub, ev_PP, ev_PP, map_zero] at e
  exact sub_eq_zero.mp e

theorem z_Q0 (τ : ℍ) : z 1 τ * z 4 τ = z 0 τ * z 0 τ := z_binom 1 4 0 0 quad_check0 τ
theorem z_Q1 (τ : ℍ) : z 2 τ * z 5 τ = z 0 τ * z 0 τ := z_binom 2 5 0 0 quad_check1 τ
theorem z_Q2 (τ : ℍ) : z 3 τ * z 6 τ = z 0 τ * z 0 τ := z_binom 3 6 0 0 quad_check2 τ
theorem z_Q3 (τ : ℍ) : z 1 τ * z 3 τ = z 0 τ * z 2 τ := z_binom 1 3 0 2 quad_check3 τ
theorem z_Q4 (τ : ℍ) : z 2 τ * z 4 τ = z 0 τ * z 3 τ := z_binom 2 4 0 3 quad_check4 τ
theorem z_Q5 (τ : ℍ) : z 3 τ * z 5 τ = z 0 τ * z 4 τ := z_binom 3 5 0 4 quad_check5 τ
theorem z_Q6 (τ : ℍ) : z 4 τ * z 6 τ = z 0 τ * z 5 τ := z_binom 4 6 0 5 quad_check6 τ
theorem z_Q7 (τ : ℍ) : z 1 τ * z 5 τ = z 0 τ * z 6 τ := z_binom 1 5 0 6 quad_check7 τ
theorem z_Q8 (τ : ℍ) : z 2 τ * z 6 τ = z 0 τ * z 1 τ := z_binom 2 6 0 1 quad_check8 τ

theorem toC_omega : toC (0, 1) = ω := by simp [toC_apply]

theorem toC_omega2 : toC (-1, -1) = -1 - ω := by simp [toC_apply]; ring

/-- **The curve quadric** `z₁z₂ + ω z₂z₃ + ω z₃z₄ + z₄z₅ + ω² z₅z₆ + ω² z₆z₁ = 0`
(`ω² = −1 − ω`). -/
theorem z_Q9 (τ : ℍ) :
    z 1 τ * z 2 τ + ω * (z 2 τ * z 3 τ) + ω * (z 3 τ * z 4 τ) + z 4 τ * z 5 τ +
      (-1 - ω) * (z 5 τ * z 6 τ) + (-1 - ω) * (z 6 τ * z 1 τ) = 0 := by
  have h0 : PP 1 2 + ω • PP 2 3 + ω • PP 3 4 + PP 4 5 + (-1 - ω) • PP 5 6 +
      (-1 - ω) • PP 6 1 = 0 := eq_zero_of_coeff fun n hn ↦ by
    have hz := congrArg toC (quad_check9 ⟨n, hn⟩)
    simp only [map_add, toC_wmul, toC_omega, toC_omega2, map_zero] at hz
    simp only [map_add, map_smul, smul_eq_mul, cf_PP hn]
    exact hz
  have e := congrArg (ev τ) h0
  simp only [map_add, map_smul, smul_eq_mul, ev_PP, map_zero] at e
  exact e

/-! ### Independence -/

/-- A scaled right inverse over `ℤ[ω]` of a sample matrix of coefficients certifies
independence. -/
theorem independent_of_samples {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ}
    (m : ι → ModularForm HG k) (s : ι → ℕ) (V W : ι → ι → ℤ × ℤ) {D : ℤ} (hD : D ≠ 0)
    (hv : ∀ j t, Q1 (m j) (s t) = toC (V j t))
    (hw : ∀ i j, ∑ t, wmul (V i t) (W t j) = if i = j then (D, 0) else 0) :
    LinearIndependent ℂ m := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have hc (t : ι) : ∑ j, c j * toC (V j t) = 0 := by
    have e := congrArg (cf k (s t)) h
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, cf_apply, hv] at e
    exact e
  have hi (j : ι) : ∑ t, toC (V j t) * toC (W t i) = if j = i then (D : ℂ) else 0 := by
    have e := congrArg toC (hw j i)
    rw [map_sum] at e
    simp only [toC_wmul] at e
    rw [e]
    split_ifs <;> simp [toC_apply]
  have hzero : (∑ t, (∑ j, c j * toC (V j t)) * toC (W t i)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp only [← Finset.mul_sum, hi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (by exact_mod_cast hD)

theorem sections_independent : LinearIndependent ℂ Y' :=
  independent_of_samples Y' secSample (fun j t ↦ jz j (secSample t)) secInv
    (by norm_num : (18 : ℤ) ≠ 0) (fun j t ↦ tab_Y' j _ (secSample_lt t)) secCheck

theorem products_independent :
    LinearIndependent ℂ (fun a : Fin 18 ↦ (Y' (pairs a).1).mul (Y' (pairs a).2)) :=
  independent_of_samples _ prodSample prodVal prodInv (by norm_num : (108 : ℤ) ≠ 0)
    (fun j t ↦ (tab2 _ _ _ (prodSample_lt t)).trans (by rw [prodVal_check])) prodCheck

end

end Paper60.OpusBases.T1R12

#print axioms Paper60.OpusBases.T1R12.ct_P
#print axioms Paper60.OpusBases.T1R12.z
#print axioms Paper60.OpusBases.T1R12.z0_ne
#print axioms Paper60.OpusBases.T1R12.z_Q0
#print axioms Paper60.OpusBases.T1R12.z_Q9
#print axioms Paper60.OpusBases.T1R12.sections_independent
#print axioms Paper60.OpusBases.T1R12.products_independent
