import Paper60.Exceptional37Work.ThetaBC
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# The plane quartic through the theta forms of level `37`

With `A = Θ_A`, `g₁ = Θ_A + Θ_B − 2Θ_C` (`= 2·f_{37a}`) and `g₂ = Θ_A − Θ_B` (`= 2·f_{37b}`), the
weight-eight form

  `g₂⁴ + 14 g₁² g₂² + g₁⁴ + 48 A g₂³ − 16 A g₁² g₂ − 16 A² g₂² + 16 A² g₁²`

vanishes: its first `26` coefficients vanish (kernel computation on the certified theta
coefficients) and `26` is the Sturm length of weight `8` on `Γ₀(37)` (index `38`).
-/

namespace Paper60.Theta37

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

theorem width_one : G37.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

/-- The three theta forms and the two cusp-form combinations. -/
abbrev thA : ModularForm G37 2 := thetaForm dataA
abbrev thB : ModularForm G37 2 := thetaForm dataB
abbrev thC : ModularForm G37 2 := thetaForm dataC

def g1 : ModularForm G37 2 := thA + thB - (2 : ℂ) • thC
def g2 : ModularForm G37 2 := thA - thB

/-- Coefficient tables as functions on `ℕ` (zero beyond the certified range). -/
def tab (t : Fin 26 → ℕ) (n : ℕ) : ℤ := if h : n < 26 then (t ⟨n, h⟩ : ℤ) else 0

def tA : ℕ → ℤ := tab tblA
def tg1 (n : ℕ) : ℤ := tab tblA n + tab tblB n - 2 * tab tblC n
def tg2 (n : ℕ) : ℤ := tab tblA n - tab tblB n

theorem hpos : 0 < G37.strictWidthInfty :=
  TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := G37)

/-- The q-expansion as a linear map. -/
abbrev Q (k : ℤ) := TauCeti.ModularForm.qExpansionLinearMap hpos G37.strictWidthInfty_mem_strictPeriods k

theorem coeff_theta {G : Matrix (Fin 4) (Fin 4) ℤ} {hG : G.IsSymm} (h : Data G hG)
    (t : Fin 26 → ℕ) (ht : ∀ m : Fin 26, (qExpansion 1 (thetaForm h)).coeff m = (t m : ℂ))
    (n : ℕ) (hn : n < 26) : PowerSeries.coeff n (Q 2 (thetaForm h)) = (tab t n : ℂ) := by
  change PowerSeries.coeff n (qExpansion G37.strictWidthInfty (thetaForm h)) = _
  rw [width_one, tab, dite_cond_eq_true (eq_true hn)]
  exact_mod_cast ht ⟨n, hn⟩

theorem coeff_thA (n : ℕ) (hn : n < 26) : PowerSeries.coeff n (Q 2 thA) = (tA n : ℂ) :=
  coeff_theta dataA tblA thetaA_coeff n hn

theorem coeff_g1 (n : ℕ) (hn : n < 26) : PowerSeries.coeff n (Q 2 g1) = (tg1 n : ℂ) := by
  rw [g1, map_sub, map_add, map_smul, map_sub, map_add, PowerSeries.coeff_smul,
    coeff_theta dataA tblA thetaA_coeff n hn, coeff_theta dataB tblB thetaB_coeff n hn,
    coeff_theta dataC tblC thetaC_coeff n hn, tg1]
  push_cast
  ring

theorem coeff_g2 (n : ℕ) (hn : n < 26) : PowerSeries.coeff n (Q 2 g2) = (tg2 n : ℂ) := by
  rw [g2, map_sub, map_sub, coeff_theta dataA tblA thetaA_coeff n hn,
    coeff_theta dataB tblB thetaB_coeff n hn, tg2]
  push_cast
  ring

def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

theorem coeff_mul_of {k₁ k₂ : ℤ} (f : ModularForm G37 k₁) (g : ModularForm G37 k₂)
    (a b : ℕ → ℤ) (hf : ∀ n < 26, PowerSeries.coeff n (Q k₁ f) = (a n : ℂ))
    (hg : ∀ n < 26, PowerSeries.coeff n (Q k₂ g) = (b n : ℂ)) :
    ∀ n < 26, PowerSeries.coeff n (Q (k₁ + k₂) (f.mul g)) = (conv a b n : ℂ) := by
  intro n hn
  change PowerSeries.coeff n (qExpansion G37.strictWidthInfty (f.mul g)) = _
  rw [ModularForm.qExpansion_mul hpos G37.strictWidthInfty_mem_strictPeriods,
    PowerSeries.coeff_mul, conv]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact congrArg₂ (· * ·) (hf p.1 (by omega)) (hg p.2 (by omega))

/-! ### The quartic relation -/

def F : Fin 3 → ModularForm G37 2 := ![thA, g1, g2]
def tF : Fin 3 → ℕ → ℤ := ![tA, tg1, tg2]

theorem coeff_F (i : Fin 3) : ∀ n < 26, PowerSeries.coeff n (Q 2 (F i)) = (tF i n : ℂ) := by
  fin_cases i
  · exact coeff_thA
  · exact coeff_g1
  · exact coeff_g2

def mono (a b c d : Fin 3) : ModularForm G37 8 := (((F a).mul (F b)).mul (F c)).mul (F d)

def monoJet (a b c d : Fin 3) : ℕ → ℤ := conv (conv (conv (tF a) (tF b)) (tF c)) (tF d)

theorem coeff_mono (a b c d : Fin 3) :
    ∀ n < 26, PowerSeries.coeff n (Q 8 (mono a b c d)) = (monoJet a b c d n : ℂ) :=
  coeff_mul_of _ _ _ _ (coeff_mul_of _ _ _ _ (coeff_mul_of _ _ _ _ (coeff_F a) (coeff_F b))
    (coeff_F c)) (coeff_F d)

/-- The weight-eight relation, with `F = (A, g₁, g₂)`. -/
def relation : ModularForm G37 8 :=
  mono 2 2 2 2 + (14 : ℂ) • mono 1 1 2 2 + mono 1 1 1 1 + (48 : ℂ) • mono 0 2 2 2
    - (16 : ℂ) • mono 0 1 1 2 - (16 : ℂ) • mono 0 0 2 2 + (16 : ℂ) • mono 0 0 1 1

set_option maxRecDepth 100000 in
theorem relation_jets_zero : ∀ n : Fin 26,
    monoJet 2 2 2 2 n + 14 * monoJet 1 1 2 2 n + monoJet 1 1 1 1 n + 48 * monoJet 0 2 2 2 n
      - 16 * monoJet 0 1 1 2 n - 16 * monoJet 0 0 2 2 n + 16 * monoJet 0 0 1 1 n = 0 := by
  decide +kernel

theorem gamma0_37_index : (Gamma0 37).index = 38 := by
  have h := Gamma0_index_mul_prod_primeFactors (N := 37)
  have hp : (37 : ℕ).primeFactors = {37} := Nat.Prime.primeFactors (by decide)
  rw [hp] at h
  simp at h
  omega

theorem weightEight_sturmLength : sturmLength G37 8 = 26 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, gammaDelta37_eq, gamma0_37_index]
  decide

theorem relation_zero : relation = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [weightEight_sturmLength] at hn
  change PowerSeries.coeff n (Q 8 relation) = PowerSeries.coeff n (Q 8 0)
  rw [map_zero, map_zero]
  have h := congrArg (Int.cast : ℤ → ℂ) (relation_jets_zero ⟨n, hn⟩)
  push_cast at h
  have hm := fun (a b c d : Fin 3) ↦ coeff_mono a b c d n hn
  simp only [relation, map_add, map_sub, map_smul, smul_eq_mul, hm]
  linear_combination h

/-- The relation, pointwise on `ℍ`. -/
def relPoly {R : Type*} [CommRing R] (a x y : R) : R :=
  y ^ 4 + 14 * x ^ 2 * y ^ 2 + x ^ 4 + 48 * a * y ^ 3 - 16 * a * x ^ 2 * y - 16 * a ^ 2 * y ^ 2
    + 16 * a ^ 2 * x ^ 2

theorem mono_apply (a b c d : Fin 3) (τ : ℍ) :
    mono a b c d τ = F a τ * F b τ * F c τ * F d τ := rfl

theorem relation_values (τ : ℍ) : relPoly (thA τ) (g1 τ) (g2 τ) = 0 := by
  have he := congrArg (fun f : ModularForm G37 8 ↦ f τ) relation_zero
  simp only [relation, mono_apply, F, add_apply, sub_apply, smul_apply, smul_eq_mul,
    zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at he
  rw [relPoly]
  linear_combination he

end

end Paper60.Theta37

#print axioms Paper60.Theta37.relation_zero
#print axioms Paper60.Theta37.relation_values
