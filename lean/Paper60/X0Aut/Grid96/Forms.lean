import Paper60.X0Aut.Grid96.Poles
import Paper60.X0Aut.Grid96.Data
import Paper60.NextCountsWork.L21Forms
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! The canonical grid of weight-two cusp forms at 96 and its seven identities. -/
namespace Paper60.X0Aut.Grid96
open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.L21 HeckeRing.GL2 Paper60.Row96Hecke
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def section96 (i : Fin 9) : Grid96.SX := ∑ j, (changeGrid i j : ℂ) • base j
abbrev Y' (i : Fin 9) : ModularForm G 2 := CuspForm.toModularFormₗ (section96 i)
abbrev product (i j : Fin 9) : ModularForm G 4 := (Y' i).mul (Y' j)

theorem width_one : G.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem one_mem_G : (1 : ℝ) ∈ G.strictPeriods := by
  have h := G.strictWidthInfty_mem_strictPeriods
  rwa [width_one] at h

theorem H_index : H.index = 192 := by
  rw [full_level]
  have h := Gamma0_index_mul_prod_primeFactors (N := 96)
  rw [show (96 : ℕ).primeFactors = {2, 3} by decide +kernel] at h
  simp at h
  omega

theorem sturm4 : sturmLength G 4 = 65 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

def Tab (F : ℍ → ℂ) (a : ℕ → ℤ) : Prop := ∀ n < 65, Q1 F n = (a n : ℂ)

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


theorem tab_base (i : Fin 9) (n : ℕ) (hn : n < 65) :
    cf 2 n (CuspForm.toModularFormₗ (base i)) = (plusJet i n : ℂ) := by
  change (qExpansion 1 (plusPiece i : ℍ → ℂ)).coeff n = _
  rw [qExpansion_plusPiece, PowerSeries.coeff_map, Int.coe_castRingHom]
  exact congrArg (Int.cast : ℤ → ℂ) (plusJet_coeff i ⟨n, hn⟩)

theorem tab_y (i : Fin 9) : Tab (Y' i) (gridJet i) := by
  intro n hn
  change cf 2 n (Y' i) = _
  have he := congrArg (Int.cast : ℤ → ℂ) (gridJet_check i ⟨n,hn⟩)
  push_cast at he
  simp only [Y', section96, map_sum, map_smul, smul_eq_mul, tab_base _ n hn]
  exact he

theorem tab_prod (i j : Fin 9) : Tab (product i j) (qmul i j) :=
  Tab.mul (f := Y' i) (g := Y' j) (tab_y i) (tab_y j)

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
  independent_of_samples Y' (fun t => s9 t) V9 W9 (D := 24) (by decide)
    (fun j t ↦ (tab_y j _ (s9 t).isLt).trans (congrArg (Int.cast : ℤ → ℂ) (sample9 j t))) inv9

theorem products_independent :
    LinearIndependent ℂ (fun a : Fin 24 ↦ product (pairs a).1 (pairs a).2) :=
  independent_of_samples _ (fun t => s24 t) V24 W24 (D := 2304) (by decide)
    (fun j t ↦ (tab_prod _ _ _ (s24 t).isLt).trans
      (congrArg (Int.cast : ℤ → ℂ) (sample24 j t))) inv24

theorem quad {i j k l : Fin 9} (h : ∀ n : Fin 65, qmul i j n - qmul k l n = 0) :
    product i j = product k l := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  exact (tab_prod _ _ n hn).trans ((congrArg (Int.cast : ℤ → ℂ)
    (sub_eq_zero.mp (h ⟨n, hn⟩))).trans (tab_prod _ _ n hn).symm)

theorem curveQuad :
    product 7 7 + product 1 1 - (2 : ℂ) • product 4 4 +
      product 2 5 + product 5 8 - product 0 3 - product 3 6 = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  change cf 4 n _ = cf 4 n 0
  have ht (i j : Fin 9) : cf 4 n (product i j) = (qmul i j n : ℂ) := tab_prod i j n hn
  simp only [map_add, map_sub, map_smul, smul_eq_mul, ht, map_zero]
  have h := congrArg (Int.cast : ℤ → ℂ) (quad6 ⟨n, hn⟩)
  push_cast at h
  exact h

end
end Paper60.X0Aut.Grid96
