import Paper60.OpusBases.X44.RankData
import Paper60.OpusBases.X44.Eis
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(44): the echelon basis from three eta quotients and one newform

`S₂(Γ₀(44))` is the oldspace `⟨g, g(2τ), g(4τ)⟩` of `g = η(τ)²η(11τ)²` plus the newform `44a`.
The weight-two cusp eta quotients with trivial character on `Γ₀(44)` all lie in the oldspace,
which every Hecke operator (`T_p` for `p ∤ 44`, `U₂`, `U₁₁`) preserves, so Hecke translates do
not reach `44a`. Instead

  `44a = η(2τ)η(22τ) · E`,   `E = 2E₁^{1,χ}(2τ)`,   `χ = (·/11)`

(`X44.Eis`). The weight-one cusp form `η(2τ)η(22τ)` and `E` both transform under `Γ₀(44)` by
`χ(d)` (`slash_W`, `slash_E`), so the product is `Γ₀(44)`-invariant; it vanishes at every cusp as
a product of a function vanishing there with a bounded one (`nwF`). With
`b = (η₁²η₁₁², η₂²η₂₂², η₄²η₄₄², 44a)`, the echelon basis `f₀, …, f₃` of `S₂(Γ₀(44))`
(`f_j = q^(j+1) + O(q⁵)`, Sage's `CuspForms(Gamma0(44), 2).basis()`) is

`2f₀ = b₀ + 2b₁ + 2b₂ + b₃`, `f₁ = b₁ + 2b₂`, `2f₂ = −b₀ − 2b₁ − 2b₂ + b₃`, `f₃ = b₂`.

The canonical curve is cut out by `Q = X₁² − X₀X₂ − 2X₁X₃ + 3X₃²` and
`C = X₁³ − X₀²X₃ − X₂²X₃ + 2X₃³` (`y_quad`, `y_cubic`; Sturm bounds 24 and 36, index 72). The four
forms, the nine quadratic monomials in `pairs` and the fifteen cubic monomials in `triples` are
linearly independent. -/

namespace Paper60.OpusBases.X44

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane
open Paper60.L21 (Q1)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 44 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 44 := by
  change gammaDelta 44 ⊤ = Gamma0 44
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem mem_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ H) : γ ∈ Gamma0 44 := full_level ▸ hγ

/-! ### The eta quotients -/

theorem eta_first_congruence (i : Fin 4) :
    (24 : ℤ) ∣ ∑ δ ∈ (44 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 4, (24 : ℤ) ∣ ∑ δ ∈ (44 : ℕ).divisors, ((44 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 4) (d : ℕ), d ∈ (44 : ℕ).divisors → 0 < etaQuotientOrder 44 (etaExponent i) d := by
  decide +kernel

/-- `η₁²η₁₁²`, `η₂²η₂₂²`, `η₄²η₄₄²` have weight two. -/
theorem eta_weight :
    ∀ i : Fin 3, (∑ δ ∈ (44 : ℕ).divisors, etaExponent i.castSucc δ) = 2 * 2 := by decide +kernel

/-- `η₂η₂₂` has weight one. -/
theorem w_weight : (∑ δ ∈ (44 : ℕ).divisors, etaExponent 3 δ) = 2 * 1 := by decide +kernel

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

/-- Representatives of `(ℤ/44)ˣ`. -/
def reps : Fin 20 → ℤ :=
  ![1, 3, 5, 7, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 37, 39, 41, 43]

private theorem gcd_reps :
    ∀ (j : Fin 20) (δ : ℕ), δ ∈ (44 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

private theorem product_all :
    ∀ (i : Fin 3) (j : Fin 20),
      (∏ δ ∈ (44 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i.castSucc δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 44)ˣ, ∃ j : Fin 20, ((reps j : ℤ) : ZMod 44) = u := by
  decide +kernel

/-- **The three weight-two eta quotients have trivial character on `Γ₀(44)`.** -/
theorem char_top (i : Fin 3) :
    (⊤ : Subgroup (ZMod 44)ˣ) ≤ (etaQuotientChar 44 (etaExponent i.castSucc) 2 (eta_weight i)
      (eta_first_congruence _) (eta_second_congruence _)).ker := by
  intro u _
  obtain ⟨j, hj⟩ := reps_surj u
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  rw [etaQuotientChar_apply (eta_weight i) (eta_first_congruence _) (eta_second_congruence _)
    u hj, zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by fin_cases j <;> decide), one_mul,
    Units.val_one]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (product_all i j)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (gcd_reps j δ hδ) (etaExponent i.castSucc δ)

/-- `cusp 0 = η₁²η₁₁²`, `cusp 1 = η₂²η₂₂²`, `cusp 2 = η₄²η₄₄²` as cusp forms on `Γ₀(44)`. -/
def cusp (i : Fin 3) : CuspForm G 2 :=
  etaQuotientCuspFormGammaDelta 44 ⊤ (etaExponent i.castSucc) 2 (eta_weight i)
    (eta_first_congruence _) (eta_second_congruence _) (eta_positive_orders _) (char_top i)

theorem coe_cusp (i : Fin 3) :
    ⇑(cusp i) = fun τ : ℍ ↦ etaQuotient 44 (etaExponent i.castSucc) τ := rfl

theorem cusp_ne_zero (i : Fin 3) (τ : ℍ) : cusp i τ ≠ 0 :=
  etaQuotient_ne_zero 44 (etaExponent i.castSucc) τ.im_pos

/-! ### The weight-one cusp form `η(2τ)η(22τ)` -/

/-- `η(2τ)η(22τ)`. -/
def wFun : ℍ → ℂ := fun τ ↦ etaQuotient 44 (etaExponent 3) τ

theorem w_mem : wFun ∈ functionCharSpace 1 (etaQuotientChar 44 (etaExponent 3) 1 w_weight
    (eta_first_congruence 3) (eta_second_congruence 3)) :=
  etaQuotient_mem_functionCharSpace _ _ _

private theorem w_char_check :
    ∀ j : Fin 20, kroneckerSym (-1) (reps j) *
      (∏ δ ∈ (44 : ℕ).divisors, kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent 3 δ % 2).toNat) =
        chiZ (((reps j : ℤ) : ZMod 11).val) := by
  decide +kernel

/-- The nebentypus of `η(2τ)η(22τ)` is `(−44/·) = χ`. -/
theorem w_char (u : (ZMod 44)ˣ) {d : ℤ} (hd : (d : ZMod 44) = u) :
    (etaQuotientChar 44 (etaExponent 3) 1 w_weight (eta_first_congruence 3)
      (eta_second_congruence 3) u : ℂ) = χ (d : ZMod 11) := by
  obtain ⟨j, hj⟩ := reps_surj u
  have h11 : ((d : ℤ) : ZMod 11) = ((reps j : ℤ) : ZMod 11) := by
    have e1 := ZMod.cast_intCast (R := ZMod 11) (by norm_num : 11 ∣ 44) d
    have e2 := ZMod.cast_intCast (R := ZMod 11) (by norm_num : 11 ∣ 44) (reps j)
    rw [← e1, ← e2, hd, hj]
  rw [etaQuotientChar_apply w_weight (eta_first_congruence 3) (eta_second_congruence 3) u hj,
    h11, χ_apply, ← w_char_check j, zpow_one]
  push_cast
  congr 1

theorem slash_W (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 44) :
    wFun ∣[(1 : ℤ)] mapGL ℝ γ = sgn γ • wFun := by
  rw [slash_mapGL_eq_smul_of_mem_functionCharSpace w_mem ⟨γ, hγ⟩]
  congr 1
  exact w_char _ rfl

theorem zero_W (γ : SL(2, ℤ)) : IsZeroAtImInfty (wFun ∣[(1 : ℤ)] γ) :=
  (isZeroAtImInfty_etaQuotient_slash_iff 44 (etaExponent 3) w_weight γ).mpr
    ((forall_etaQuotientOrder_iff 44 (etaExponent 3)).mpr (eta_positive_orders 3) _)

/-- `η(2τ)η(22τ)` as a weight-one form on `Γ₁(44)`. -/
def W1 : ModularForm G1 1 where
  toFun := wFun
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    exact slash_mapGL_eq_self_of_mem_functionCharSpace_of_mem_Gamma1 w_mem hγ
  holo' := mdifferentiable_etaQuotient 44 (etaExponent 3)
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ (zero_W γ).isBoundedAtImInfty

/-! ### The newform `44a = η(2τ)η(22τ) · E` -/

/-- Weight-`k` invariance under `H = Γ₀(44)`. -/
def IsH (k : ℤ) (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[k] γ = f

/-- Weight-one functions that transform under `H` by `χ(d)`. -/
def IsS (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[(1 : ℤ)] γ = sgn γ • f

theorem IsS.mul {f g : ℍ → ℂ} (hf : IsS f) (hg : IsS g) : IsH (1 + 1) (f * g) :=
  fun γ hγ => by
    rw [mul_slash_SL2, hf γ hγ, hg γ hγ, smul_mul_smul_comm, ← sq, sgn_sq γ (mem_gamma0 hγ),
      one_smul]

theorem isS_E : IsS ⇑E := fun γ hγ => by
  rw [SL_slash]
  exact slash_E γ (mem_gamma0 hγ)

theorem isS_W : IsS wFun := fun γ hγ => by
  rw [SL_slash]
  exact slash_W γ (mem_gamma0 hγ)

/-- `44a` as a weight-two form on `Γ₁(44)`. -/
def nwMF : ModularForm G1 2 := W1.mul E

/-- **The newform `44a = η(2τ)η(22τ) · E` as a cusp form on `Γ₀(44)`.** -/
def nwF : CuspForm G 2 where
  toFun := nwMF
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    exact (isS_W.mul isS_E) γ hγ
  holo' := nwMF.holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    intro γ _
    change IsZeroAtImInfty ((wFun * ⇑E) ∣[(1 + 1 : ℤ)] γ)
    rw [mul_slash_SL2]
    exact (zero_W γ).mul_boundedAtFilter (ModularFormClass.bdd_at_infty_slash E γ)

theorem coe_nwF : ⇑nwF = ⇑nwMF := rfl

/-! ### The base forms and the echelon basis -/

/-- The base forms `η₁²η₁₁², η₂²η₂₂², η₄²η₄₄², 44a`. -/
def base : Fin 4 → CuspForm G 2 := ![cusp 0, cusp 1, cusp 2, nwF]

/-- The echelon basis `y_j = f_j = YD j⁻¹ Σᵢ YC j i · bᵢ` of `S₂(Γ₀(44))`. -/
def y (j : Fin 4) : CuspForm G 2 := (YD j : ℂ)⁻¹ • ∑ i, (YC j i : ℂ) • base i

/-- `y₃ = η(4τ)²η(44τ)²`. -/
theorem y_three : y 3 = cusp 2 := by
  simp [y, YC, YD, base, Fin.sum_univ_four]

abbrev MF := ModularForm G 2

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem one_mem_G1 : (1 : ℝ) ∈ G1.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 44

theorem H_index : H.index = 72 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 44)
  rw [show (44 : ℕ).primeFactors = {2, 11} by decide +kernel] at h
  simp at h
  omega

theorem sturm4 : sturmLength G 4 = 25 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

theorem sturm6 : sturmLength G 6 = 37 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Coefficient tables -/

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 37, Q1 F n = (a n : ℂ)

/-- The `n`-th coefficient as a linear functional on `M_k(G)`. -/
def cf (k : ℤ) (n : ℕ) : ModularForm G k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G k)

theorem cf_apply {k : ℤ} (n : ℕ) (f : ModularForm G k) : cf k n f = Q1 f n := rfl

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

theorem Tab.congr {F : ℍ → ℂ} {a b : ℕ → ℤ} (hf : Tab F a) (h : ∀ n : Fin 37, a n = b n) :
    Tab F b := by
  intro n hn
  rw [hf n hn, h ⟨n, hn⟩]

theorem tab_eta (i : Fin 4) (n : ℕ) (hn : n ≤ 37) :
    Q1 (fun τ : ℍ ↦ etaQuotient 44 (etaExponent i) τ) n = (etaJet i n : ℂ) := by
  simp only [Q1]
  rw [qExpansion_etaQuotient_eq_etaEulerSeries 44 (etaExponent i) _ (eta_order_infinity i),
    PowerSeries.coeff_map,
    show etaEulerSeries 44 (etaExponent i) (etaOrder i) = etaSeries i from rfl,
    etaJet_coeff i n hn]
  rfl

theorem jE_check : ∀ n : Fin 37, eZ n = jE n := by
  decide +kernel

theorem tab_nw : Tab nwF jnw := by
  intro n hn
  rw [coe_nwF, nwMF]
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos one_mem_G1, PowerSeries.coeff_mul]
  have he := congrArg (Int.cast : ℤ → ℂ) (nw_check ⟨n, hn⟩)
  simp only [conv] at he
  push_cast at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 : (qExpansion 1 ⇑W1).coeff p.1 = (etaJet 3 p.1 : ℂ) := tab_eta 3 p.1 (by omega)
  have h2 : (qExpansion 1 ⇑E).coeff p.2 = (jE p.2 : ℂ) := by
    rw [coeff_E, jE_check ⟨p.2, by omega⟩]
  rw [h1, h2]

theorem tab_base (i : Fin 4) : Tab (base i) (jb i) := by
  fin_cases i
  · exact fun n hn ↦ tab_eta 0 n (by omega)
  · exact fun n hn ↦ tab_eta 1 n (by omega)
  · exact fun n hn ↦ tab_eta 2 n (by omega)
  · exact tab_nw

/-- The basis as modular forms. -/
abbrev Y' (j : Fin 4) : MF := CuspForm.toModularFormₗ (y j)

theorem tab_y (j : Fin 4) : Tab (Y' j) (jy j) := by
  intro n hn
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have hc (k : Fin 4) :
      PowerSeries.coeff n (L (CuspForm.toModularFormₗ (base k))) = (jb k n : ℂ) :=
    tab_base k n hn
  change PowerSeries.coeff n (L (CuspForm.toModularFormₗ (y j))) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (y_check j ⟨n, hn⟩)
  push_cast at he
  have hY : (YD j : ℂ) ≠ 0 := by fin_cases j <;> norm_num [YD]
  simp only [y, map_smul, map_sum, hc, smul_eq_mul]
  rw [he, ← mul_assoc, inv_mul_cancel₀ hY, one_mul]

/-- `y_j = q^(j+1) + O(q⁵)`: the `y_j` are the echelon basis `f_j` of `S₂(Γ₀(44))` (Sage's
`CuspForms(Gamma0(44), 2).basis()`). -/
theorem y_echelon (j : Fin 4) (n : ℕ) (hn : n < 5) :
    Q1 (y j) n = if n = (j : ℕ) + 1 then 1 else 0 := by
  have h := tab_y j n (by omega)
  have e : jy j n = if n = (j : ℕ) + 1 then 1 else 0 := echelon_check j ⟨n, hn⟩
  change Q1 (Y' j) n = _
  rw [h, e]
  split_ifs <;> simp

theorem tab2 (a b : Fin 4) : Tab ((Y' a).mul (Y' b)) (jq a b) :=
  ((tab_y a).mul (tab_y b)).congr fun n ↦ jq_check a b n

theorem tab3 (a b c : Fin 4) : Tab (((Y' a).mul (Y' b)).mul (Y' c)) (cubeJet a b c) :=
  (tab2 a b).mul (tab_y c)

/-! ### The quadric and the cubic -/

def quadForm : ModularForm G 4 :=
  (Y' 1).mul (Y' 1) - (Y' 0).mul (Y' 2) - (2 : ℂ) • (Y' 1).mul (Y' 3) +
    (3 : ℂ) • (Y' 3).mul (Y' 3)

theorem quadForm_eq_zero : quadForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  change cf 4 n quadForm = cf 4 n 0
  have h (a b : Fin 4) : cf 4 n ((Y' a).mul (Y' b)) = (jq a b n : ℂ) := tab2 a b n (by omega)
  simp only [quadForm, map_add, map_sub, map_smul, smul_eq_mul, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (quad_check ⟨n, by omega⟩)
  push_cast at hz
  linear_combination hz

/-- The cubic monomial `y_a y_b y_c` as a weight-six form. -/
abbrev m3 (a b c : Fin 4) : ModularForm G 6 := ((Y' a).mul (Y' b)).mul (Y' c)

def cubicForm : ModularForm G 6 :=
  m3 1 1 1 - m3 0 0 3 - m3 2 2 3 + (2 : ℂ) • m3 3 3 3

theorem cubicForm_eq_zero : cubicForm = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm6] at hn
  rw [width_one]
  change cf 6 n cubicForm = cf 6 n 0
  have h (a b c : Fin 4) : cf 6 n (m3 a b c) = (cubeJet a b c n : ℂ) := tab3 a b c n hn
  simp only [cubicForm, map_add, map_sub, map_smul, smul_eq_mul, map_zero, h]
  have hz := congrArg (Int.cast : ℤ → ℂ) (cubic_check ⟨n, hn⟩)
  push_cast at hz
  linear_combination hz

/-- **The canonical quadric** `Q = X₁² − X₀X₂ − 2X₁X₃ + 3X₃²`, pointwise on `ℍ`. -/
theorem y_quad (τ : ℍ) :
    y 1 τ ^ 2 - y 0 τ * y 2 τ - 2 * y 1 τ * y 3 τ + 3 * y 3 τ ^ 2 = 0 := by
  have h := congrArg (fun F : ModularForm G 4 ↦ F τ) quadForm_eq_zero
  simp only [quadForm, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v (a b : Fin 4) : ((Y' a).mul (Y' b)) τ = y a τ * y b τ := rfl
  simp only [v] at h
  linear_combination h

/-- **The canonical cubic** `C = X₁³ − X₀²X₃ − X₂²X₃ + 2X₃³`, pointwise on `ℍ`. -/
theorem y_cubic (τ : ℍ) :
    y 1 τ ^ 3 - y 0 τ ^ 2 * y 3 τ - y 2 τ ^ 2 * y 3 τ + 2 * y 3 τ ^ 3 = 0 := by
  have h := congrArg (fun F : ModularForm G 6 ↦ F τ) cubicForm_eq_zero
  simp only [cubicForm, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_apply] at h
  have v (a b c : Fin 4) : m3 a b c τ = y a τ * y b τ * y c τ := rfl
  simp only [v] at h
  linear_combination h

/-! ### Independence -/

/-- A scaled integral right inverse of a sample matrix of coefficients certifies independence. -/
theorem independent_of_samples {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ}
    (m : ι → ModularForm G k) (s : ι → ℕ) (V W : ι → ι → ℤ) {D : ℤ} (hD : D ≠ 0)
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
  independent_of_samples Y' secSample (fun j t ↦ jy j (secSample t)) secInv one_ne_zero
    (fun j t ↦ tab_y j _ (secSample_lt t)) secCheck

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

end Paper60.OpusBases.X44

#print axioms Paper60.OpusBases.X44.nwF
#print axioms Paper60.OpusBases.X44.y_echelon
#print axioms Paper60.OpusBases.X44.y_quad
#print axioms Paper60.OpusBases.X44.y_cubic
#print axioms Paper60.OpusBases.X44.sections_independent
#print axioms Paper60.OpusBases.X44.products_independent
#print axioms Paper60.OpusBases.X44.cubic_independent
