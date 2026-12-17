import Paper60.OpusBases.X45.RankData
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(45): three weight-two cusp forms and the canonical plane quartic

The six eta quotients of `X45.Data` (exponents at 1, 3, 5, 9, 15, 45)

* `e₀ = η₁η₃η₅η₁₅`, `e₁ = η₃η₉η₁₅η₄₅` (cusp forms),
* `e₂ = η₁⁻¹η₃η₅²η₉²η₁₅η₄₅⁻¹`, `e₃ = η₁⁻¹η₃²η₅²η₉⁻¹η₄₅²`, `e₄ = η₁²η₅⁻¹η₉²η₁₅²η₄₅⁻¹`,
  `e₅ = η₁²η₃η₅⁻¹η₉⁻¹η₁₅η₄₅²` (holomorphic, order `0` at two cusps each)

are weight-two modular forms on `Γ₀(45)` with trivial character (`mf`). Put
`y₀ = e₀ + 3e₁`, `y₁ = (e₂ − 5e₃ − e₄ − e₅)/3`, `y₂ = e₀ − 3e₁` (`YM`). The quartic

  `F45 = y₀⁴ − 21y₀²y₁² + 9y₁⁴ + 7y₀²y₂² + 3y₁²y₂² + y₂⁴ = 0`

holds on `ℍ` by the weight-eight Sturm bound `49` (`YM_quartic`). The newform `y₁` is not a
combination of cuspidal eta quotients on `Γ₀(45)` (there are only `e₀` and `e₁`), so its
cuspidality comes from the quartic: for `s ∈ SL₂(ℤ)` the slashes `Fⱼ = yⱼ|₂s` satisfy
`9F₁⁴ = F₁²(21F₀² − 3F₂²) − (F₀⁴ + 7F₀²F₂² + F₂⁴)`; `F₁` is bounded and `F₀, F₂ → 0` at `i∞`, so
`F₁⁴ → 0` and `F₁ → 0` (`zero_F`). This gives the three cusp forms `y : Fin 3 → CuspForm G 2`,
with `y₀ + y₂ = 2e₀` (`y0_add_y2`). The coefficient samples of `X45.RankData` show that the three
forms, the six quadratic monomials and the fourteen quartic monomials other than `y₂⁴` are
linearly independent. -/

namespace Paper60.OpusBases.X45

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.L21 Filter Topology
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 45 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 45 := by
  change gammaDelta 45 ⊤ = Gamma0 45
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem eta_weight :
    ∀ i : Fin 6, (∑ δ ∈ (45 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence (i : Fin 6) :
    (24 : ℤ) ∣ ∑ δ ∈ (45 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 6, (24 : ℤ) ∣ ∑ δ ∈ (45 : ℕ).divisors, ((45 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_nonneg_orders :
    ∀ (i : Fin 6) (d : ℕ), d ∈ (45 : ℕ).divisors → 0 ≤ etaQuotientOrder 45 (etaExponent i) d := by
  decide +kernel

/-- `e₀` and `e₁` vanish at every cusp. -/
theorem eta_positive_orders :
    ∀ d : ℕ, d ∈ (45 : ℕ).divisors → 0 < etaQuotientOrder 45 (etaExponent 0) d ∧
      0 < etaQuotientOrder 45 (etaExponent 1) d := by
  decide +kernel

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

/-- Representatives of `(ℤ/45)ˣ`. -/
def reps : Fin 24 → ℤ :=
  ![1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 19, 22, 23, 26, 28, 29, 31, 32, 34, 37, 38, 41, 43, 44]

private theorem gcd_reps :
    ∀ (j : Fin 24) (δ : ℕ), δ ∈ (45 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

private theorem product_all :
    ∀ (i : Fin 6) (j : Fin 24),
      (∏ δ ∈ (45 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 45)ˣ, ∃ j : Fin 24, ((reps j : ℤ) : ZMod 45) = u := by
  decide +kernel

/-- **The six eta quotients have trivial character on `Γ₀(45)`.** -/
theorem char_top (i : Fin 6) :
    (⊤ : Subgroup (ZMod 45)ˣ) ≤ (etaQuotientChar 45 (etaExponent i) 2 (eta_weight i)
      (eta_first_congruence i) (eta_second_congruence i)).ker := by
  intro u _
  obtain ⟨j, hj⟩ := reps_surj u
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  rw [etaQuotientChar_apply (eta_weight i) (eta_first_congruence i) (eta_second_congruence i)
    u hj, zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul,
    Units.val_one]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (product_all i j)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce (gcd_reps j δ hδ) (etaExponent i δ)

/-- The eta quotient `eᵢ` as a weight-two modular form on `Γ₀(45)`. -/
def mf (i : Fin 6) : ModularForm G 2 where
  toFun τ := etaQuotient 45 (etaExponent i) τ
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hA
    have hgχ := MonoidHom.mem_ker.mp (char_top i (Subgroup.mem_top (gamma0UnitMap 45 g)))
    have h := TauCeti.slash_mapGL_eq_smul_of_mem_functionCharSpace
      (etaQuotient_mem_functionCharSpace (eta_weight i) (eta_first_congruence i)
        (eta_second_congruence i)) g
    change etaQuotientChar 45 (etaExponent i) 2 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i) ((Gamma0Map 45).toHomUnits g) = 1 at hgχ
    simpa [hgχ] using h
  holo' := mdifferentiable_etaQuotient 45 (etaExponent i)
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ (isBoundedAtImInfty_etaQuotient_slash_iff 45 _ (eta_weight i) γ).mpr
      ((forall_etaQuotientOrder_iff 45 _).mpr (eta_nonneg_orders i) _)

theorem coe_mf (i : Fin 6) : ⇑(mf i) = fun τ : ℍ ↦ etaQuotient 45 (etaExponent i) τ := rfl

/-- `e₀ = η₁η₃η₅η₁₅` as a cusp form. -/
def cusp0 : CuspForm G 2 :=
  etaQuotientCuspFormGammaDelta 45 ⊤ (etaExponent 0) 2 (eta_weight 0)
    (eta_first_congruence 0) (eta_second_congruence 0)
    (fun d hd ↦ (eta_positive_orders d hd).1) (char_top 0)

/-- `e₁ = η₃η₉η₁₅η₄₅` as a cusp form. -/
def cusp1 : CuspForm G 2 :=
  etaQuotientCuspFormGammaDelta 45 ⊤ (etaExponent 1) 2 (eta_weight 1)
    (eta_first_congruence 1) (eta_second_congruence 1)
    (fun d hd ↦ (eta_positive_orders d hd).2) (char_top 1)

theorem coe_cusp0 : ⇑cusp0 = ⇑(mf 0) := rfl
theorem coe_cusp1 : ⇑cusp1 = ⇑(mf 1) := rfl

theorem cusp0_ne_zero (τ : ℍ) : cusp0 τ ≠ 0 :=
  etaQuotient_ne_zero 45 (etaExponent 0) τ.im_pos

/-! ### The coordinates as modular forms -/

/-- `yⱼ = (YD j)⁻¹ ∑ᵢ YC j i • eᵢ` as a modular form. -/
def YM (j : Fin 3) : ModularForm G 2 := ((YD j : ℂ)⁻¹) • ∑ i, (YC j i : ℂ) • mf i

theorem YM_apply (j : Fin 3) (τ : ℍ) :
    YM j τ = (YD j : ℂ)⁻¹ * ∑ i, (YC j i : ℂ) * mf i τ := by
  simp [YM]

theorem YM_zero (τ : ℍ) : YM 0 τ = mf 0 τ + 3 * mf 1 τ := by
  simp [YM_apply, Fin.sum_univ_six, YC, YD]

theorem YM_two (τ : ℍ) : YM 2 τ = mf 0 τ - 3 * mf 1 τ := by
  simp [YM_apply, Fin.sum_univ_six, YC, YD]
  ring

/-! ### Widths and Sturm lengths -/

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 72 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 45)
  rw [show (45 : ℕ).primeFactors = {3, 5} by decide +kernel] at h
  simp at h
  omega

theorem sturm8 : sturmLength G 8 = 49 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 49, Q1 F n = (a n : ℂ)

theorem Q1_add' {k : ℤ} (f g : ModularForm G k) (n : ℕ) : Q1 ⇑(f + g) n = Q1 f n + Q1 g n := by
  simp only [Q1]
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_G, map_add]

theorem Q1_sub' {k : ℤ} (f g : ModularForm G k) (n : ℕ) : Q1 ⇑(f - g) n = Q1 f n - Q1 g n := by
  simp only [Q1]
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_G, map_sub]

theorem Q1_smul' {k : ℤ} (a : ℂ) (f : ModularForm G k) (n : ℕ) :
    Q1 ⇑(a • f) n = a * Q1 f n := by
  simp only [Q1]
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_G, PowerSeries.coeff_smul,
    smul_eq_mul]

private theorem Q1_zero {k : ℤ} (f : ModularForm G k) (n : ℕ) :
    Q1 ⇑(0 : ModularForm G k) n = 0 := by
  have := Q1_smul' (0 : ℂ) f n
  rw [zero_smul, zero_mul] at this
  exact this

theorem Tab.mul {k₁ k₂ : ℤ} {f : ModularForm G k₁} {g : ModularForm G k₂} {a b : ℕ → ℤ}
    (hf : Tab f a) (hg : Tab g b) : Tab (f.mul g) (conv a b) := by
  intro n hn
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos one_mem_G, PowerSeries.coeff_mul, conv]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 := hf p.1 (by omega)
  have h2 := hg p.2 (by omega)
  simp only [Q1] at h1 h2
  rw [h1, h2]

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 49, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

theorem tab_mf (i : Fin 6) : Tab (mf i) (etaJet i) := by
  intro n hn
  simp only [Q1, coe_mf]
  rw [qExpansion_etaQuotient_eq_etaEulerSeries 45 (etaExponent i) _ (eta_order_infinity i),
    PowerSeries.coeff_map,
    show etaEulerSeries 45 (etaExponent i) (etaOrder i) = etaSeries i from rfl,
    etaJet_coeff i n (by omega)]
  rfl

theorem YD_ne_zero (j : Fin 3) : (YD j : ℂ) ≠ 0 := by
  fin_cases j <;> norm_num [YD]

theorem tab_YM (j : Fin 3) : Tab (YM j) (jy j) := by
  intro n hn
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have hc (k : Fin 6) : PowerSeries.coeff n (L (mf k)) = (etaJet k n : ℂ) := tab_mf k n hn
  change PowerSeries.coeff n (L (YM j)) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (y_check j ⟨n, hn⟩)
  push_cast at he
  simp only [YM, map_sum, map_smul, hc, smul_eq_mul]
  rw [he]
  field_simp [YD_ne_zero j]

/-! ### The quartic -/

/-- The quadratic monomial `pairs a` as a weight-four form. -/
def PM (a : Fin 6) : ModularForm G 4 := (YM (pairs a).1).mul (YM (pairs a).2)

/-- The quartic monomial with index `m` as a weight-eight form. -/
def QM (m : Fin 15) : ModularForm G 8 := (PM (quads m).1).mul (PM (quads m).2)

theorem tab_PM (a : Fin 6) : Tab (PM a) (jp a) :=
  ((tab_YM _).mul (tab_YM _)).congr fun n ↦ pair_check a n

theorem tab_QM (m : Fin 15) : Tab (QM m) (jm m) :=
  ((tab_PM _).mul (tab_PM _)).congr fun n ↦ quart_check m n

theorem QM_apply (m : Fin 15) (τ : ℍ) :
    QM m τ = YM (pairs (quads m).1).1 τ * YM (pairs (quads m).1).2 τ *
      (YM (pairs (quads m).2).1 τ * YM (pairs (quads m).2).2 τ) := rfl

def quarticForm : ModularForm G 8 :=
  QM 0 - (21 : ℂ) • QM 3 + (9 : ℂ) • QM 10 + (7 : ℂ) • QM 5 + (3 : ℂ) • QM 12 + QM 14

theorem quarticForm_eq_zero : quarticForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm8] at hn
  rw [width_one]
  change Q1 quarticForm n = Q1 ⇑(0 : ModularForm G 8) n
  rw [Q1_zero quarticForm, quarticForm, Q1_add', Q1_add', Q1_add', Q1_add', Q1_sub', Q1_smul',
    Q1_smul', Q1_smul', Q1_smul', tab_QM 0 n hn, tab_QM 3 n hn, tab_QM 10 n hn, tab_QM 5 n hn,
    tab_QM 12 n hn, tab_QM 14 n hn]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quartic_check ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The quartic** for the modular forms `YM`, pointwise on `ℍ`. -/
theorem YM_quartic (τ : ℍ) :
    YM 0 τ ^ 4 - 21 * YM 0 τ ^ 2 * YM 1 τ ^ 2 + 9 * YM 1 τ ^ 4 + 7 * YM 0 τ ^ 2 * YM 2 τ ^ 2 +
      3 * YM 1 τ ^ 2 * YM 2 τ ^ 2 + YM 2 τ ^ 4 = 0 := by
  have h := congrArg (fun F : ModularForm G 8 ↦ F τ) quarticForm_eq_zero
  simp only [quarticForm, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v0 : QM 0 τ = YM 0 τ * YM 0 τ * (YM 0 τ * YM 0 τ) := rfl
  have v3 : QM 3 τ = YM 0 τ * YM 0 τ * (YM 1 τ * YM 1 τ) := rfl
  have v5 : QM 5 τ = YM 0 τ * YM 0 τ * (YM 2 τ * YM 2 τ) := rfl
  have v10 : QM 10 τ = YM 1 τ * YM 1 τ * (YM 1 τ * YM 1 τ) := rfl
  have v12 : QM 12 τ = YM 1 τ * YM 1 τ * (YM 2 τ * YM 2 τ) := rfl
  have v14 : QM 14 τ = YM 2 τ * YM 2 τ * (YM 2 τ * YM 2 τ) := rfl
  rw [v0, v3, v5, v10, v12, v14] at h
  linear_combination h

/-! ### Cuspidality of `y₁` -/

theorem tendsto_zero_of_pow {α : Type*} {l : Filter α} {f : α → ℂ} (n : ℕ)
    (h : Tendsto (fun x => f x ^ n) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ n) (pow_pos hε n)] with x hx
  rw [dist_zero_right] at hx ⊢
  rw [norm_pow] at hx
  exact lt_of_pow_lt_pow_left₀ n hε.le hx

/-- The slashes of the three coordinates by `s ∈ SL₂(ℤ)`. -/
def Fs (j : Fin 3) (s : SL(2, ℤ)) : ℍ → ℂ := ⇑(YM j) ∣[(2 : ℤ)] s

theorem Fs_apply (j : Fin 3) (s : SL(2, ℤ)) (τ : ℍ) :
    Fs j s τ = YM j (s • τ) * UpperHalfPlane.denom s τ ^ (-2 : ℤ) :=
  ModularForm.SL_slash_apply _ _ _

theorem slash_quartic (s : SL(2, ℤ)) (τ : ℍ) :
    9 * Fs 1 s τ ^ 4 = Fs 1 s τ ^ 2 * (21 * Fs 0 s τ ^ 2 - 3 * Fs 2 s τ ^ 2) -
      (Fs 0 s τ ^ 4 + 7 * Fs 0 s τ ^ 2 * Fs 2 s τ ^ 2 + Fs 2 s τ ^ 4) := by
  simp only [Fs_apply]
  have h := YM_quartic (s • τ)
  linear_combination (UpperHalfPlane.denom s τ ^ (-2 : ℤ)) ^ 4 * h

theorem zero_F0 (s : SL(2, ℤ)) : Tendsto (Fs 0 s) atImInfty (𝓝 0) := by
  have h0 : Tendsto (⇑cusp0 ∣[(2 : ℤ)] s) atImInfty (𝓝 0) := CuspFormClass.zero_at_infty_slash cusp0 s
  have h1 : Tendsto (⇑cusp1 ∣[(2 : ℤ)] s) atImInfty (𝓝 0) := CuspFormClass.zero_at_infty_slash cusp1 s
  have h := h0.add (h1.const_mul 3)
  rw [mul_zero, add_zero] at h
  refine h.congr fun τ ↦ ?_
  rw [Fs_apply, YM_zero, ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, coe_cusp0,
    coe_cusp1]
  ring

theorem zero_F2 (s : SL(2, ℤ)) : Tendsto (Fs 2 s) atImInfty (𝓝 0) := by
  have h0 : Tendsto (⇑cusp0 ∣[(2 : ℤ)] s) atImInfty (𝓝 0) := CuspFormClass.zero_at_infty_slash cusp0 s
  have h1 : Tendsto (⇑cusp1 ∣[(2 : ℤ)] s) atImInfty (𝓝 0) := CuspFormClass.zero_at_infty_slash cusp1 s
  have h := h0.sub (h1.const_mul 3)
  rw [mul_zero, sub_zero] at h
  refine h.congr fun τ ↦ ?_
  rw [Fs_apply, YM_two, ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, coe_cusp0,
    coe_cusp1]
  ring

/-- `y₁|₂s → 0` at `i∞` for every `s ∈ SL₂(ℤ)`. -/
theorem zero_F1 (s : SL(2, ℤ)) : Tendsto (Fs 1 s) atImInfty (𝓝 0) := by
  have hb : IsBoundedAtImInfty (Fs 1 s) := ModularFormClass.bdd_at_infty_slash (YM 1) s
  have h0 := zero_F0 s
  have h2 := zero_F2 s
  have hu : Tendsto (fun τ ↦ 21 * Fs 0 s τ ^ 2 - 3 * Fs 2 s τ ^ 2) atImInfty (𝓝 0) := by
    have h := ((h0.pow 2).const_mul 21).sub ((h2.pow 2).const_mul 3)
    simpa using h
  have hv : Tendsto (fun τ ↦ Fs 0 s τ ^ 4 + 7 * Fs 0 s τ ^ 2 * Fs 2 s τ ^ 2 + Fs 2 s τ ^ 4)
      atImInfty (𝓝 0) := by
    have h := ((h0.pow 4).add (((h0.pow 2).const_mul 7).mul (h2.pow 2))).add (h2.pow 4)
    simpa using h
  have hw : Tendsto (Fs 1 s * Fs 1 s * fun τ ↦ 21 * Fs 0 s τ ^ 2 - 3 * Fs 2 s τ ^ 2) atImInfty
      (𝓝 0) := (hb.mul hb).mul_zeroAtFilter hu
  have h4 : Tendsto (fun τ ↦ Fs 1 s τ ^ 4) atImInfty (𝓝 0) := by
    have h := (hw.sub hv).const_mul (9 : ℂ)⁻¹
    rw [sub_zero, mul_zero] at h
    refine h.congr fun τ ↦ ?_
    have e := slash_quartic s τ
    simp only [Pi.mul_apply]
    linear_combination (-(9 : ℂ)⁻¹) * e
  exact tendsto_zero_of_pow 4 h4

theorem zero_F (j : Fin 3) (s : SL(2, ℤ)) : IsZeroAtImInfty (⇑(YM j) ∣[(2 : ℤ)] s) := by
  fin_cases j
  · exact zero_F0 s
  · exact zero_F1 s
  · exact zero_F2 s

/-- A modular form on `Γ₀(45)` all of whose `SL₂(ℤ)`-slashes vanish at `i∞`, as a cusp form. -/
def cuspOf (f : ModularForm G 2) (h : ∀ s : SL(2, ℤ), IsZeroAtImInfty (⇑f ∣[(2 : ℤ)] s)) :
    CuspForm G 2 where
  toSlashInvariantForm := f.toSlashInvariantForm
  holo' := f.holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ h γ

/-- **The three cusp forms** `y₀ = e₀ + 3e₁`, `y₁ = (e₂ − 5e₃ − e₄ − e₅)/3`, `y₂ = e₀ − 3e₁`. In
terms of Sage's basis `B` of `S₂(Γ₀(45))`: `y₀ = B₀ − B₁ + 2B₂`, `y₁ = B₀ + B₁`,
`y₂ = B₀ − B₁ − 4B₂`. -/
def y (j : Fin 3) : CuspForm G 2 := cuspOf (YM j) (zero_F j)

theorem coe_y (j : Fin 3) : ⇑(y j) = ⇑(YM j) := rfl

/-- **The quartic** on `ℍ`: `y₀⁴ − 21y₀²y₁² + 9y₁⁴ + 7y₀²y₂² + 3y₁²y₂² + y₂⁴ = 0`. -/
theorem y_quartic (τ : ℍ) :
    y 0 τ ^ 4 - 21 * y 0 τ ^ 2 * y 1 τ ^ 2 + 9 * y 1 τ ^ 4 + 7 * y 0 τ ^ 2 * y 2 τ ^ 2 +
      3 * y 1 τ ^ 2 * y 2 τ ^ 2 + y 2 τ ^ 4 = 0 :=
  YM_quartic τ

/-- `y₀ + y₂ = 2e₀`. -/
theorem y0_add_y2 (τ : ℍ) : y 0 τ + y 2 τ = 2 * cusp0 τ := by
  change YM 0 τ + YM 2 τ = 2 * mf 0 τ
  rw [YM_zero, YM_two]
  ring

/-! ### Independence -/

theorem independent_of_samples {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℤ}
    (m : ι → ModularForm G k) (t : ι → ℕ → ℤ) (ht : ∀ i, Tab (m i) (t i))
    (sample : ι → ℕ) (hs : ∀ j, sample j < 49) (inv : ι → ι → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hc : ∀ i j, ∑ k, t i (sample k) * inv k j = if i = j then D else 0) :
    LinearIndependent ℂ m := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j l : ι) := (t j (sample l) : ℂ)
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G k
  have he (j l : ι) : PowerSeries.coeff (sample l) (L (m j)) = P j l := ht j _ (hs l)
  have hc' (l : ι) : ∑ j, c j * P j l = 0 := by
    have e := congrArg (fun f ↦ PowerSeries.coeff (sample l) (L f)) h
    simpa only [map_sum, map_smul, smul_eq_mul, he, map_zero] using e
  have hi (j : ι) : ∑ l, P j l * (inv l i : ℂ) = if j = i then (D : ℂ) else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (hc j i)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_zero] using e
  have hzero : (∑ l, (∑ j, c j * P j l) * (inv l i : ℂ)) = 0 := by simp [hc']
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp only [← Finset.mul_sum, hi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (by exact_mod_cast hD)

theorem sections_independent : LinearIndependent ℂ YM :=
  independent_of_samples YM jy tab_YM secSample secSample_lt secInv 6 (by decide) secCheck

theorem products_independent : LinearIndependent ℂ PM :=
  independent_of_samples PM jp tab_PM prodSample prodSample_lt prodInv 180 (by decide) prodCheck

/-- The fourteen quartic monomials other than `y₂⁴` (index `14`) are linearly independent. -/
theorem quartics_independent : LinearIndependent ℂ (fun a : Fin 14 ↦ QM a.castSucc) :=
  independent_of_samples (fun a : Fin 14 ↦ QM a.castSucc) (fun a ↦ jm a.castSucc)
    (fun a ↦ tab_QM a.castSucc) quartSample quartSample_lt quartInv 32400 (by decide) quartCheck

end

end Paper60.OpusBases.X45

#print axioms Paper60.OpusBases.X45.y_quartic
#print axioms Paper60.OpusBases.X45.y
#print axioms Paper60.OpusBases.X45.quartics_independent
#print axioms Paper60.OpusBases.X45.products_independent
