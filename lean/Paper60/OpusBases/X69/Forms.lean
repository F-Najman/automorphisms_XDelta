import Paper60.OpusBases.X69.RankData
import Paper60.OpusBases.X69.Eis
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(69): a basis of `S₂(Γ₀(69))` with coefficient tables through `q^300`

`S₂(Γ₀(69))` has dimension seven. Its basis `base` consists of

* six products of weight-one forms with the character `χ = (·/23)` on `Γ₀(69)`: the cusp forms
  `W₁ = η(τ)η(23τ)`, `W₃ = η(3τ)η(69τ)` (eta quotients, `W 0`, `W 1`) and the Eisenstein series
  `E₁ = 2E₁^{1,χ}(τ)`, `E₃ = 2E₁^{1,χ}(3τ)` (`X69.Eis`):
  `b₀ = W₁²`, `b₁ = W₁W₃`, `b₂ = W₃²`, `b₃ = W₁E₁`, `b₄ = W₁E₃`, `b₅ = W₃E₁`.
  Each factor transforms under `Γ₀(69)` by `χ(d)`, so the products are `Γ₀(69)`-invariant
  (`IsS.mul`); they vanish at every cusp because `W₁` or `W₃` does (`prodCusp`). They span the
  `w₂₃ = −1` part of `S₂(Γ₀(69))` (oldforms from level 23 and the newforms 69b);
* `b₆ = θ₁ − θ₀`, a difference of theta series of two lattices of an Eichler order of level 3 in
  the quaternion algebra ramified at 23 and ∞ (`X69.ThetaData`; cusp form by `thetaDiffL`). It
  contributes the newform 69a.

`tab_base` (equivalently `coeff_base`): the `q`-coefficients of `base i` for `n ≤ 300` are the
integer table `jb i n` (`X69.Data`). The forms are linearly independent (`base_independent`).

The coordinates `y j = YD_j⁻¹ Σᵢ YC_ji bᵢ` (`y₀ = 69a`, `y_j = q^j + O(q⁷)` for `j ≥ 1`) have the
tables `jy` (`tab_y`) and are linearly independent (`y_independent`). -/

namespace Paper60.OpusBases.X69

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.SectionSeven.Brandt
open Paper60.IndependentWork.HeckeInclusion (SH)
open Paper60.L21 (Q1)
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin_apply)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

set_option maxRecDepth 100000

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 69 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 69 := by
  change gammaDelta 69 ⊤ = Gamma0 69
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem G_eq : G = (Gamma0 69).map (mapGL ℝ) :=
  congrArg (fun K : Subgroup SL(2, ℤ) ↦ K.map (mapGL ℝ)) full_level

theorem mem_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ H) : γ ∈ Gamma0 69 := full_level ▸ hγ

/-! ### The weight-one cusp forms `W₁ = η(τ)η(23τ)`, `W₃ = η(3τ)η(69τ)` -/

theorem eta_first_congruence (i : Fin 2) :
    (24 : ℤ) ∣ ∑ δ ∈ (69 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 2, (24 : ℤ) ∣ ∑ δ ∈ (69 : ℕ).divisors, ((69 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 2) (d : ℕ), d ∈ (69 : ℕ).divisors → 0 < etaQuotientOrder 69 (etaExponent i) d := by
  decide +kernel

/-- `W₁` and `W₃` have weight one. -/
theorem w_weight : ∀ i : Fin 2, (∑ δ ∈ (69 : ℕ).divisors, etaExponent i δ) = 2 * 1 := by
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

/-- Representatives of `(ℤ/69)ˣ`. -/
def reps : Fin 44 → ℤ :=
  ![1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38,
    40, 41, 43, 44, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61, 62, 64, 65, 67, 68]

private theorem gcd_reps :
    ∀ (j : Fin 44) (δ : ℕ), δ ∈ (69 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 69)ˣ, ∃ j : Fin 44, ((reps j : ℤ) : ZMod 69) = u := by
  decide +kernel

private theorem w_char_check :
    ∀ (i : Fin 2) (j : Fin 44), kroneckerSym (-1) (reps j) *
      (∏ δ ∈ (69 : ℕ).divisors, kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i δ % 2).toNat) =
        chiZ (((reps j : ℤ) : ZMod 23).val) := by
  decide +kernel

/-- The nebentypus of `W₁` and `W₃` is `(−23/·) = χ`. -/
theorem w_char (i : Fin 2) (u : (ZMod 69)ˣ) {d : ℤ} (hd : (d : ZMod 69) = u) :
    (etaQuotientChar 69 (etaExponent i) 1 (w_weight i) (eta_first_congruence i)
      (eta_second_congruence i) u : ℂ) = χ (d : ZMod 23) := by
  obtain ⟨j, hj⟩ := reps_surj u
  have h23 : ((d : ℤ) : ZMod 23) = ((reps j : ℤ) : ZMod 23) := by
    have e1 := ZMod.cast_intCast (R := ZMod 23) (by norm_num : 23 ∣ 69) d
    have e2 := ZMod.cast_intCast (R := ZMod 23) (by norm_num : 23 ∣ 69) (reps j)
    rw [← e1, ← e2, hd, hj]
  rw [etaQuotientChar_apply (w_weight i) (eta_first_congruence i) (eta_second_congruence i) u hj,
    h23, χ_apply, ← w_char_check i j, zpow_one]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce (gcd_reps j δ hδ) (etaExponent i δ)

/-- `W₁ = η(τ)η(23τ)` (`i = 0`) and `W₃ = η(3τ)η(69τ)` (`i = 1`) as functions. -/
def wFun (i : Fin 2) : ℍ → ℂ := fun τ ↦ etaQuotient 69 (etaExponent i) τ

theorem w_mem (i : Fin 2) : wFun i ∈ functionCharSpace 1 (etaQuotientChar 69 (etaExponent i) 1
    (w_weight i) (eta_first_congruence i) (eta_second_congruence i)) :=
  etaQuotient_mem_functionCharSpace _ _ _

theorem slash_W (i : Fin 2) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 69) :
    wFun i ∣[(1 : ℤ)] mapGL ℝ γ = sgn γ • wFun i := by
  rw [slash_mapGL_eq_smul_of_mem_functionCharSpace (w_mem i) ⟨γ, hγ⟩]
  congr 1
  exact w_char i _ rfl

theorem zero_W (i : Fin 2) (γ : SL(2, ℤ)) : IsZeroAtImInfty (wFun i ∣[(1 : ℤ)] γ) :=
  (isZeroAtImInfty_etaQuotient_slash_iff 69 (etaExponent i) (w_weight i) γ).mpr
    ((forall_etaQuotientOrder_iff 69 (etaExponent i)).mpr (eta_positive_orders i) _)

/-- `W₁`, `W₃` as weight-one forms on `Γ₁(69)`. -/
def W (i : Fin 2) : ModularForm G1 1 where
  toFun := wFun i
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    exact slash_mapGL_eq_self_of_mem_functionCharSpace_of_mem_Gamma1 (w_mem i) hγ
  holo' := mdifferentiable_etaQuotient 69 (etaExponent i)
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ (zero_W i γ).isBoundedAtImInfty

/-! ### The six products -/

/-- Weight-`k` invariance under `H = Γ₀(69)`. -/
def IsH (k : ℤ) (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[k] γ = f

/-- Weight-one functions that transform under `H` by `χ(d)`. -/
def IsS (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[(1 : ℤ)] γ = sgn γ • f

theorem IsS.mul {f g : ℍ → ℂ} (hf : IsS f) (hg : IsS g) : IsH (1 + 1) (f * g) :=
  fun γ hγ => by
    rw [mul_slash_SL2, hf γ hγ, hg γ hγ, smul_mul_smul_comm, ← sq, sgn_sq γ (mem_gamma0 hγ),
      one_smul]

theorem isS_E (t : ℕ) (ht : t = 1 ∨ t = 3) : IsS ⇑(E t ht) := fun γ hγ => by
  rw [SL_slash]
  exact slash_E t ht γ (mem_gamma0 hγ)

theorem isS_W (i : Fin 2) : IsS ⇑(W i) := fun γ hγ => by
  rw [SL_slash]
  exact slash_W i γ (mem_gamma0 hγ)

/-- `W i · g` as a cusp form on `Γ₀(69)`, for a weight-one form `g` with nebentypus `χ`. -/
def prodCusp (i : Fin 2) (g : ModularForm G1 1) (hg : IsS ⇑g) : CuspForm G 2 where
  toFun := (W i).mul g
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    exact ((isS_W i).mul hg) γ hγ
  holo' := ((W i).mul g).holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    intro γ _
    change IsZeroAtImInfty ((wFun i * ⇑g) ∣[(1 + 1 : ℤ)] γ)
    rw [mul_slash_SL2]
    exact (zero_W i γ).mul_boundedAtFilter (ModularFormClass.bdd_at_infty_slash g γ)

theorem coe_prodCusp (i : Fin 2) (g : ModularForm G1 1) (hg : IsS ⇑g) :
    ⇑(prodCusp i g hg) = ⇑((W i).mul g) := rfl

abbrev E1 : ModularForm G1 1 := E 1 (Or.inl rfl)
abbrev E3 : ModularForm G1 1 := E 3 (Or.inr rfl)

/-! ### The theta difference -/

/-- `θ₁ − θ₀` on `Γ₀(69)`. -/
def D0 : SH (Gamma0 69) := thetaDiffL th1 th0 iso1

/-- `θ₁ − θ₀` on `G`. -/
def Dθ : CuspForm G 2 := CuspForm.mcast rfl D0 G_eq

/-! ### The basis -/

/-- **The basis of `S₂(Γ₀(69))`**: `W₁², W₁W₃, W₃², W₁E₁, W₁E₃, W₃E₁, θ₁ − θ₀`. -/
def base : Fin 7 → CuspForm G 2 :=
  ![prodCusp 0 (W 0) (isS_W 0), prodCusp 0 (W 1) (isS_W 1), prodCusp 1 (W 1) (isS_W 1),
    prodCusp 0 E1 (isS_E 1 _), prodCusp 0 E3 (isS_E 3 _), prodCusp 1 E1 (isS_E 1 _), Dθ]

abbrev MF := ModularForm G 2

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 96 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 69)
  rw [show (69 : ℕ).primeFactors = {3, 23} by decide +kernel] at h
  simp at h
  omega

/-! ### Coefficient tables -/

/-- The `q`-coefficients of `F` for `n ≤ 300` are the table `a`. -/
def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 301, Q1 F n = (a n : ℂ)

/-- The `n`-th coefficient as a linear functional on `M_k(G)`. -/
def cf (k : ℤ) (n : ℕ) : ModularForm G k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G k)

theorem cf_apply {k : ℤ} (n : ℕ) (f : ModularForm G k) : cf k n f = Q1 f n := rfl

theorem tab_eta (i : Fin 2) (n : ℕ) (hn : n ≤ 300) :
    Q1 (fun τ : ℍ ↦ etaQuotient 69 (etaExponent i) τ) n = (etaJet i n : ℂ) := by
  simp only [Q1]
  rw [qExpansion_etaQuotient_eq_etaEulerSeries 69 (etaExponent i) _ (eta_order_infinity i),
    PowerSeries.coeff_map,
    show etaEulerSeries 69 (etaExponent i) (etaOrder i) = etaSeries i from rfl,
    etaJet_coeff i n hn]
  rfl

theorem tab_W0 : Tab (W 0) jW1 := fun n hn ↦
  (tab_eta 0 n (by omega)).trans (by rw [jW1_check n hn])

theorem tab_W1 : Tab (W 1) jW3 := fun n hn ↦
  (tab_eta 1 n (by omega)).trans (by rw [jW3_check n hn])

theorem tab_E1 : Tab E1 jE1 := fun n hn ↦ (coeff_E 1 _ n).trans (by rw [jE1_check n hn])

theorem tab_E3 : Tab E3 jE3 := fun n hn ↦ (coeff_E 3 _ n).trans (by rw [jE3_check n hn])

/-- Tables of products on `Γ₁(69)`. -/
theorem tab_mulG1 {f g : ModularForm G1 1} {a b c : ℕ → ℤ} (hf : Tab f a) (hg : Tab g b)
    (hc : ∀ n < 301, conv a b n = c n) : Tab (f.mul g) c := by
  intro n hn
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos one_mem_G1, PowerSeries.coeff_mul, ← hc n hn, conv]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 := hf p.1 (by omega)
  have h2 := hg p.2 (by omega)
  simp only [Q1] at h1 h2
  rw [h1, h2]

theorem tab_D : Tab (Dθ : ℍ → ℂ) jD := fun n hn ↦
  (coeffLin_apply 69 n D0).symm.trans <|
    (coeffLin_thetaDiffL th1 th0 iso1 (by omega)).trans (by rw [jD_check n hn])

/-- **The table of the base forms**: `Q1 (base i) n = jb i n` for `n ≤ 300`. -/
theorem tab_base (i : Fin 7) : Tab (base i) (jb i) := by
  fin_cases i
  · exact tab_mulG1 tab_W0 tab_W0 jP0_check
  · exact tab_mulG1 tab_W0 tab_W1 jP1_check
  · exact tab_mulG1 tab_W1 tab_W1 jP2_check
  · exact tab_mulG1 tab_W0 tab_E1 jP3_check
  · exact tab_mulG1 tab_W0 tab_E3 jP4_check
  · exact tab_mulG1 tab_W1 tab_E1 jP5_check
  · exact tab_D

/-- **The `q`-expansion coefficients of the basis through `q^300`.** -/
theorem coeff_base (i : Fin 7) (n : ℕ) (hn : n ≤ 300) :
    (UpperHalfPlane.qExpansion 1 (base i)).coeff n = (jb i n : ℂ) :=
  tab_base i n (by omega)

/-! ### Linear independence -/

/-- A scaled integral right inverse of a sample matrix of coefficients certifies independence. -/
theorem independent_of_samples {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℤ}
    (m : ι → ModularForm G k) (t : ι → ℕ → ℤ) (ht : ∀ i, Tab (m i) (t i))
    (sample : ι → ℕ) (hs : ∀ j, sample j < 301) (inv : ι → ι → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hc : ∀ i j, ∑ k, t i (sample k) * inv k j = if i = j then D else 0) :
    LinearIndependent ℂ m := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j l : ι) := (t j (sample l) : ℂ)
  have he (j l : ι) : cf k (sample l) (m j) = P j l := ht j _ (hs l)
  have hc' (l : ι) : ∑ j, c j * P j l = 0 := by
    have e := congrArg (cf k (sample l)) h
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

/-- The base forms as modular forms. -/
abbrev B' (i : Fin 7) : MF := CuspForm.toModularFormₗ (base i)

/-- **The seven base forms are linearly independent** (so a basis of the seven-dimensional
`S₂(Γ₀(69))`). -/
theorem base_independent : LinearIndependent ℂ B' :=
  independent_of_samples B' jb (fun i ↦ tab_base i) baseSample baseSample_lt baseInv 36
    (by decide) baseCheck

/-! ### The coordinates `y₀ = 69a`, `y₁, …, y₆` -/

/-- The coordinates `y_j = YD_j⁻¹ Σᵢ YC_ji bᵢ`. -/
def y (j : Fin 7) : CuspForm G 2 := (YD j : ℂ)⁻¹ • ∑ i, (YC j i : ℂ) • base i

/-- The coordinates as modular forms. -/
abbrev Y' (j : Fin 7) : MF := CuspForm.toModularFormₗ (y j)

theorem tab_y (j : Fin 7) : Tab (Y' j) (jy j) := by
  intro n hn
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have hc (k : Fin 7) :
      PowerSeries.coeff n (L (CuspForm.toModularFormₗ (base k))) = (jb k n : ℂ) :=
    tab_base k n hn
  change PowerSeries.coeff n (L (CuspForm.toModularFormₗ (y j))) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (y_check j n hn)
  push_cast at he
  have hY : (YD j : ℂ) ≠ 0 := by fin_cases j <;> norm_num [YD]
  simp only [y, map_smul, map_sum, hc, smul_eq_mul]
  rw [he, ← mul_assoc, inv_mul_cancel₀ hY, one_mul]

theorem y_independent : LinearIndependent ℂ Y' :=
  independent_of_samples Y' jy tab_y ySample ySample_lt yInv 4 (by decide) yCheck

end

end Paper60.OpusBases.X69

#print axioms Paper60.OpusBases.X69.tab_base
#print axioms Paper60.OpusBases.X69.coeff_base
#print axioms Paper60.OpusBases.X69.base_independent
#print axioms Paper60.OpusBases.X69.tab_y
#print axioms Paper60.OpusBases.X69.y_independent
