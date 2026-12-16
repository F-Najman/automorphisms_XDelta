import Paper60.OpusBases.X56.RankData
import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # X₀(56): five weight-two cusp forms and the canonical quadrics

The five eta quotients `e₀, …, e₄` of `X56.Data` are weight-two cusp forms on `Γ₀(56)` with
trivial character. In the basis `y₀ = e₁ − e₄` (56a), `y₁ = e₁ + e₄` (56b),
`y₂ = e₀ − e₃ = f(τ) + f(2τ)`, `y₃ = 2e₂ − e₃ = 4f(4τ) + f(2τ)`, `y₄ = e₃ = f(2τ)` (with
`f = 14a`) the three quadrics of `X56.Net` vanish on `ℍ` by the weight-four Sturm bound 33
(`eval_relations`). The coefficient samples of `X56.RankData` show that the five forms and the
twelve products in `pairs` are linearly independent. -/

namespace Paper60.OpusBases.X56

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

abbrev H : Subgroup SL(2, ℤ) := gammaDelta 56 ⊤
abbrev G : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem full_level : H = Gamma0 56 := by
  change gammaDelta 56 ⊤ = Gamma0 56
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem eta_weight :
    ∀ i : Fin 5, (∑ δ ∈ (56 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence (i : Fin 5) :
    (24 : ℤ) ∣ ∑ δ ∈ (56 : ℕ).divisors, (δ : ℤ) * etaExponent i δ :=
  ⟨_, eta_order_infinity i⟩

theorem eta_second_congruence :
    ∀ i : Fin 5, (24 : ℤ) ∣ ∑ δ ∈ (56 : ℕ).divisors, ((56 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 5) (d : ℕ), d ∈ (56 : ℕ).divisors → 0 < etaQuotientOrder 56 (etaExponent i) d := by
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

/-- Representatives of `(ℤ/56)ˣ`. -/
def reps : Fin 24 → ℤ :=
  ![1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 47, 51, 53, 55]

private theorem gcd_reps :
    ∀ (j : Fin 24) (δ : ℕ), δ ∈ (56 : ℕ).divisors → (δ : ℤ).gcd (reps j) = 1 := by
  decide +kernel

private theorem product_all :
    ∀ (i : Fin 5) (j : Fin 24),
      (∏ δ ∈ (56 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (reps j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

theorem reps_surj : ∀ u : (ZMod 56)ˣ, ∃ j : Fin 24, ((reps j : ℤ) : ZMod 56) = u := by
  decide +kernel

/-- **The eta quotients have trivial character on `Γ₀(56)`.** -/
theorem char_top (i : Fin 5) :
    (⊤ : Subgroup (ZMod 56)ˣ) ≤ (etaQuotientChar 56 (etaExponent i) 2 (eta_weight i)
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

/-- The five eta quotients as cusp forms on `Γ₀(56)`. -/
def cusp (i : Fin 5) : CuspForm G 2 :=
  etaQuotientCuspFormGammaDelta 56 ⊤ (etaExponent i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i) (char_top i)

theorem coe_cusp (i : Fin 5) :
    ⇑(cusp i) = fun τ : ℍ ↦ etaQuotient 56 (etaExponent i) τ := rfl

theorem cusp_ne_zero (i : Fin 5) (τ : ℍ) : cusp i τ ≠ 0 :=
  etaQuotient_ne_zero 56 (etaExponent i) τ.im_pos

/-- The change of basis to `y₀, …, y₄`. -/
def YC : Fin 5 → Fin 5 → ℤ :=
  ![![0, 1, 0, 0, -1], ![0, 1, 0, 0, 1], ![1, 0, 0, -1, 0], ![0, 0, 2, -1, 0], ![0, 0, 0, 1, 0]]

/-- The basis `y₀, …, y₄`. -/
def y (j : Fin 5) : CuspForm G 2 := ∑ i, (YC j i : ℂ) • cusp i

theorem y_apply (j : Fin 5) (τ : ℍ) : y j τ = ∑ i, (YC j i : ℂ) * cusp i τ := by
  simp [y]

/-- `y₄ = e₃`. -/
theorem y_four (τ : ℍ) : y 4 τ = cusp 3 τ := by
  simp only [y_apply, YC, Fin.sum_univ_five]
  norm_num

abbrev MF := ModularForm G 2
abbrev MF4 := ModularForm G 4

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 96 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 56)
  rw [show (56 : ℕ).primeFactors = {2, 7} by decide +kernel] at h
  simp at h
  omega

theorem sturm4 : sturmLength G 4 = 33 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

/-! ### Fourier coefficients -/

def HasJets (g : Fin 5 → MF) : Prop :=
  ∀ i (n : Fin 33), PowerSeries.coeff n.val (qExpansion G.strictWidthInfty (g i)) = (jy i n : ℂ)

theorem jy_eq : ∀ (j : Fin 5) (n : Fin 33), ∑ i, YC j i * etaJet i n = jy j n := by
  decide +kernel

theorem y_jets : HasJets (fun j ↦ CuspForm.toModularFormₗ (y j)) := by
  intro j n
  rw [width_one]
  let L := TauCeti.ModularForm.qExpansionLinearMap one_pos one_mem_G (2 : ℤ)
  have hc (k : Fin 5) : PowerSeries.coeff n.val (L (CuspForm.toModularFormₗ (cusp k))) =
      (etaJet k n : ℂ) := by
    change PowerSeries.coeff n.val (qExpansion 1 (fun τ : ℍ ↦ etaQuotient 56 (etaExponent k) τ)) = _
    rw [qExpansion_etaQuotient_eq_etaEulerSeries 56 (etaExponent k) _ (eta_order_infinity k),
      PowerSeries.coeff_map, show etaEulerSeries 56 (etaExponent k) (etaOrder k) = etaSeries k
        from rfl, etaJet_coeff k n (by omega)]
    rfl
  change PowerSeries.coeff n.val (L (CuspForm.toModularFormₗ (y j))) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (jy_eq j n)
  push_cast at he
  simp only [y, map_sum, map_smul, hc, smul_eq_mul]
  exact he

def Q4 := TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G))
    G.strictWidthInfty_mem_strictPeriods (4 : ℤ)

theorem coeff_prod {f : Fin 5 → MF} (hf : HasJets f) (i j : Fin 5) (n : Fin 33) :
    PowerSeries.coeff n.val (Q4 ((f i).mul (f j))) = (prodJet i j n : ℂ) := by
  change PowerSeries.coeff n.val (qExpansion G.strictWidthInfty ((f i).mul (f j))) = _
  rw [ModularForm.qExpansion_mul
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G))
    G.strictWidthInfty_mem_strictPeriods, PowerSeries.coeff_mul, prodJet]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h₁ : p.1 < 33 := by omega
  have h₂ : p.2 < 33 := by omega
  rw [show p.1 = (⟨p.1, h₁⟩ : Fin 33).val from rfl, show p.2 = (⟨p.2, h₂⟩ : Fin 33).val from rfl,
    hf i, hf j]

/-! ### The three relations -/

def rel {A : Type*} [AddCommGroup A] (p : Fin 5 → Fin 5 → A) : Fin 3 → A :=
  ![p 0 0 + 4 • p 4 4 - p 1 1,
    p 1 1 + 2 • p 2 3 - p 2 2 - p 3 3 - 7 • p 4 4 - 2 • p 1 4,
    p 1 1 + 2 • p 1 4 - p 2 2 - p 3 3 - 7 • p 4 4 - 2 • p 2 3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem rel_jet : ∀ q (n : Fin 33), rel (fun i j ↦ prodJet i j n) q = 0 := by
  decide +kernel

theorem rel_mf {f : Fin 5 → MF} (hf : HasJets f) (q : Fin 3) :
    rel (fun i j ↦ (f i).mul (f j)) q = (0 : MF4) := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  change n < sturmLength G 4 at hn
  rw [sturm4] at hn
  let k : Fin 33 := ⟨n, hn⟩
  change PowerSeries.coeff k.val (Q4 (rel (fun i j ↦ (f i).mul (f j)) q)) =
    PowerSeries.coeff k.val (Q4 0)
  have h := congrArg (Int.cast : ℤ → ℂ) (rel_jet q k)
  fin_cases q <;> simp only [rel, Fin.reduceFinMk, Matrix.cons_val, map_zero, map_sub,
    map_add, coeff_prod hf, Int.cast_add, Int.cast_sub, Int.cast_zero,
    map_nsmul] at h ⊢ <;>
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] at h ⊢ <;> exact h

theorem eval_relations {f : Fin 5 → MF} (hf : HasJets f) (τ : ℍ) :
    quadrics (fun i ↦ f i τ) := by
  let ev : MF4 →+ ℂ :=
    (Pi.evalAddMonoidHom (fun _ : ℍ ↦ ℂ) τ).comp (FunLike.coeAddMonoidHom _ _ _)
  have h (q : Fin 3) := congrArg ev (rel_mf hf q)
  have H (i j : Fin 5) : ev ((f i).mul (f j)) = f i τ * f j τ := rfl
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [rel, Matrix.cons_val, map_add, map_sub, map_zero, H, map_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat] at h₀ h₁ h₂
  exact ⟨by linear_combination h₀, by linear_combination h₁, by linear_combination h₂⟩

/-- **The three quadrics vanish at the eigenforms**, pointwise on `ℍ`. -/
theorem y_quadrics (τ : ℍ) : quadrics (fun i ↦ y i τ) :=
  eval_relations y_jets τ

/-! ### Independence -/

theorem sections_independent {f : Fin 5 → MF} (hf : HasJets f) :
    LinearIndependent ℂ f := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j k : Fin 5) := (jy j (secSample k) : ℂ)
  let Q2 := TauCeti.ModularForm.qExpansionLinearMap
    (TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G))
    G.strictWidthInfty_mem_strictPeriods (2 : ℤ)
  have he (j : Fin 5) (k : Fin 5) : PowerSeries.coeff (secSample k) (Q2 (f j)) =
      (jy j (secSample k) : ℂ) := hf j ⟨_, secSample_lt k⟩
  have hc (k : Fin 5) : ∑ j, c j * P j k = 0 := by
    have e := congrArg (fun m ↦ PowerSeries.coeff (secSample k) (Q2 m)) h
    simpa only [map_sum, map_smul, smul_eq_mul, he, map_zero] using e
  have hi (j : Fin 5) : ∑ k, P j k * (secInv k i : ℂ) = if j = i then 8 else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (secCheck j i)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  have hzero : (∑ k, (∑ j, c j * P j k) * (secInv k i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp [← Finset.mul_sum, hi] at hzero
  exact hzero

theorem products_independent {f : Fin 5 → MF} (hf : HasJets f) :
    LinearIndependent ℂ (fun a : Fin 12 ↦ (f (pairs a).1).mul (f (pairs a).2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let P (j k : Fin 12) := (prodJet (pairs j).1 (pairs j).2 (prodSample k) : ℂ)
  have hc (k : Fin 12) : ∑ j, c j * P j k = 0 := by
    have e := congrArg (fun m ↦ PowerSeries.coeff (prodSample k) (Q4 m)) h
    simpa only [map_sum, map_smul, smul_eq_mul, coeff_prod hf _ _ ⟨_, prodSample_lt k⟩,
      map_zero] using e
  have hi (j : Fin 12) : ∑ k, P j k * (prodInv k i : ℂ) = if j = i then 224 else 0 := by
    have e := congrArg (Int.cast : ℤ → ℂ) (prodCheck j i)
    push_cast at e
    simpa only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero] using e
  have hzero : (∑ k, (∑ j, c j * P j k) * (prodInv k i : ℂ)) = 0 := by simp [hc]
  simp only [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp [← Finset.mul_sum, hi] at hzero
  exact hzero

end

end Paper60.OpusBases.X56
