import Paper60.NextCountsWork.L21Forms
import Paper60.NextCountsWork.L21Genus
import Paper60.NextCountsWork.L21Upper
import Paper60.Exceptional37Work.Model37

/-! # The model `y² = x⁷ + 69x⁴ + 1008x` on the actual curve `X_Δ(21)`, `Δ = {±1, ±8}`

`A = 1764 g₁`, `B = 1764 g₀` (weight two on `Γ₁(21)`, products of the weight-one Eisenstein
series `E j t`) and the Wronskian `W = B·DA − A·DB` are invariant under `Γ_Δ(21)`.  The
weight-fourteen form `R = λW²A − (cA⁶B + 69A³B⁴ + c̄B⁷)` (`λ = −27·1764²`, `c = −12 − 36ω`,
`c̄ = 24 + 36ω`, `c c̄ = 1008`) lies in `M₁₄(Γ_Δ(21))`, whose Sturm length is
`14 · 96 / 12 + 1 = 113`; its first `113` coefficients vanish (`L21Checks.chk_R`), so `R = 0`.
On the compact curve `X21 = Analytic.Curve H` put `a = AB⁵/Δ`, `b = B⁶/Δ`, `w = WAB²/Δ`;
then `x = κ a/b`, `y = μ w/b` with `κ³ = c`, `μ² = λκc` satisfy `y² = x⁷ + 69x⁴ + 1008x`, and
`x` is not constant (the `q⁶, q⁷` coefficients of `AB⁵` and `B⁶` are `ω, −2−7ω` and `1, −6`). -/

namespace Paper60.L21

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open TauCeti Data Polynomial
open scoped MatrixGroups ModularForm

noncomputable section

/-! ### Invariance under `Γ_Δ(21)` -/

/-- Weight-`k` invariance under `H = Γ_Δ(21)`. -/
def IsH (k : ℤ) (f : ℍ → ℂ) : Prop := ∀ γ ∈ H, f ∣[k] γ = f

theorem IsH.mul {k₁ k₂ : ℤ} {f g : ℍ → ℂ} (hf : IsH k₁ f) (hg : IsH k₂ g) :
    IsH (k₁ + k₂) (f * g) := fun γ hγ => by rw [mul_slash_SL2, hf γ hγ, hg γ hγ]

theorem IsH.add {k : ℤ} {f g : ℍ → ℂ} (hf : IsH k f) (hg : IsH k g) : IsH k (f + g) :=
  fun γ hγ => by rw [SlashAction.add_slash, hf γ hγ, hg γ hγ]

theorem IsH.sub {k : ℤ} {f g : ℍ → ℂ} (hf : IsH k f) (hg : IsH k g) : IsH k (f - g) :=
  fun γ hγ => by rw [SlashAction.sub_slash, hf γ hγ, hg γ hγ]

theorem IsH.smul {k : ℤ} (c : ℂ) {f : ℍ → ℂ} (hf : IsH k f) : IsH k (c • f) :=
  fun γ hγ => by rw [SL_smul_slash, hf γ hγ]

theorem isH_EE (j t : ℕ) (ht : t = 1 ∨ t = 3) (hj : j % 2 = 1) (j' t' : ℕ) (ht' : t' = 1 ∨ t' = 3)
    (hj' : j' % 2 = 1) : IsH (1 + 1) (⇑(E j t ht) * ⇑(E j' t' ht')) := by
  intro γ hγ
  rw [mul_slash_SL2, SL_slash, SL_slash]
  have h1 := slash_E j t ht hj γ hγ
  have h2 := slash_E j' t' ht' hj' γ hγ
  change ⇑(E j t ht) ∣[(1 : ℤ)] mapGL ℝ γ * ⇑(E j' t' ht') ∣[(1 : ℤ)] mapGL ℝ γ = _
  rw [h1, h2, smul_mul_smul_comm, ← sq, sgn_sq, one_smul]

theorem isH_A1 : IsH 2 ⇑A1 :=
  ((((((isH_EE 1 1 _ rfl 1 1 (Or.inl rfl) rfl).smul (toC (5, 4))).add
    ((isH_EE 1 1 _ rfl 1 3 (Or.inr rfl) rfl).smul (toC (30, 45)))).add
    ((isH_EE 1 3 (Or.inr rfl) rfl 1 3 (Or.inr rfl) rfl).smul (toC (-9, -45)))).add
    ((isH_EE 3 1 (Or.inl rfl) rfl 5 1 (Or.inl rfl) rfl).smul (toC (4, -4)))).add
    ((isH_EE 3 1 (Or.inl rfl) rfl 5 3 (Or.inr rfl) rfl).smul (toC (0, -12))) :)

theorem isH_B1 : IsH 2 ⇑B1 :=
  ((((isH_EE 1 1 (Or.inl rfl) rfl 5 3 (Or.inr rfl) rfl).smul (toC (21, 21))).add
    ((isH_EE 1 3 (Or.inr rfl) rfl 5 1 (Or.inl rfl) rfl).smul (toC (0, -21)))).add
    ((isH_EE 3 1 (Or.inl rfl) rfl 3 3 (Or.inr rfl) rfl).smul (toC (-12, 0))) :)

theorem isH_serre {f : ModularForm G1 2} (hf : IsH 2 ⇑f) :
    IsH (2 + 2) (Derivative.serreDerivative ((2 : ℤ) : ℂ) ⇑f) :=
  fun γ hγ => Derivative.serreDerivative_slash_invariant (ModularFormClass.holo f) (hf γ hγ)

theorem isH_W1 : IsH (2 + (2 + 2)) ⇑W1 :=
  (isH_B1.mul (isH_serre isH_A1)).sub (isH_A1.mul (isH_serre isH_B1))

/-! ### The weight-fourteen relation -/

def A2f : ModularForm G1 4 := A1.mul A1
def A3f : ModularForm G1 6 := A2f.mul A1
def A6f : ModularForm G1 12 := A3f.mul A3f
def B2f : ModularForm G1 4 := B1.mul B1
def B3f : ModularForm G1 6 := B2f.mul B1
def B4f : ModularForm G1 8 := B2f.mul B2f
def B7f : ModularForm G1 14 := B4f.mul B3f
def W2f : ModularForm G1 12 := W1.mul W1
def W2Af : ModularForm G1 14 := W2f.mul A1
def A6Bf : ModularForm G1 14 := A6f.mul B1
def A3B4f : ModularForm G1 14 := A3f.mul B4f

def R1 : ModularForm G1 14 :=
  toC (-84015792, 0) • W2Af -
    (toC (-12, -36) • A6Bf + toC (69, 0) • A3B4f + toC (24, 36) • B7f)

theorem coe_mul {k₁ k₂ : ℤ} (f : ModularForm G1 k₁) (g : ModularForm G1 k₂) :
    ⇑(f.mul g) = ⇑f * ⇑g := rfl

theorem IsH.mulMF {k₁ k₂ : ℤ} {f : ModularForm G1 k₁} {g : ModularForm G1 k₂}
    (hf : IsH k₁ ⇑f) (hg : IsH k₂ ⇑g) : IsH (k₁ + k₂) ⇑(f.mul g) := by
  rw [coe_mul]; exact hf.mul hg

theorem hA2 : IsH 4 ⇑A2f := (isH_A1.mulMF isH_A1 :)
theorem hA3 : IsH 6 ⇑A3f := (hA2.mulMF isH_A1 :)
theorem hA6 : IsH 12 ⇑A6f := (hA3.mulMF hA3 :)
theorem hB2 : IsH 4 ⇑B2f := (isH_B1.mulMF isH_B1 :)
theorem hB3 : IsH 6 ⇑B3f := (hB2.mulMF isH_B1 :)
theorem hB4 : IsH 8 ⇑B4f := (hB2.mulMF hB2 :)
theorem hB7 : IsH 14 ⇑B7f := (hB4.mulMF hB3 :)
theorem hW2 : IsH 12 ⇑W2f := (isH_W1.mulMF isH_W1 :)
theorem hW2A : IsH 14 ⇑W2Af := (hW2.mulMF isH_A1 :)
theorem hA6B : IsH 14 ⇑A6Bf := (hA6.mulMF isH_B1 :)
theorem hA3B4 : IsH 14 ⇑A3B4f := (hA3.mulMF hB4 :)

theorem isH_R1 : IsH 14 ⇑R1 := by
  have :=(hW2A.smul (toC (-84015792, 0))).sub (((hA6B.smul (toC (-12, -36))).add
    (hA3B4.smul (toC (69, 0)))).add (hB7.smul (toC (24, 36))))
  simp only [R1, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul]
  exact this

theorem tab_R1 (n : ℕ) (hn : n < 113) : Q1 ⇑R1 n = 0 := by
  have tA2 : Tab A2f (gd lA2) 113 := tab_A1.mul tab_A1 chk_A2
  have tA3 : Tab A3f (gd lA3) 113 := tA2.mul tab_A1 chk_A3
  have tA6 : Tab A6f (gd lA6) 113 := tA3.mul tA3 chk_A6
  have tB2 : Tab B2f (gd lB2) 113 := tab_B1.mul tab_B1 chk_B2
  have tB3 : Tab B3f (gd lB3) 113 := tB2.mul tab_B1 chk_B3
  have tB4 : Tab B4f (gd lB4) 113 := tB2.mul tB2 chk_B4
  have tB7 : Tab B7f (gd lB7) 113 := tB4.mul tB3 chk_B7
  have tW2 : Tab W2f (gd lW2) 113 := tab_W1.mul tab_W1 chk_W2
  have tW2A : Tab W2Af (gd lW2A) 113 := tW2.mul tab_A1 chk_W2A
  have tA6B : Tab A6Bf (gd lA6B) 113 := tA6.mul tab_B1 chk_A6B
  have tA3B4 : Tab A3B4f (gd lA3B4) 113 := tA3.mul tB4 chk_A3B4
  have hR := congrArg toC (chk_R n hn)
  simp only [combR, map_sub, map_add, toC_wmul, map_zero] at hR
  rw [R1, Q1_sub, Q1_add, Q1_add, Q1_smul, Q1_smul, Q1_smul, Q1_smul, tW2A n hn, tA6B n hn,
    tA3B4 n hn, tB7 n hn]
  exact hR

/-! ### Forms on `Γ_Δ(21)` and the Sturm bound -/

abbrev HG : Subgroup (GL (Fin 2) ℝ) := H.map (mapGL ℝ)

theorem G1_le_HG : G1 ≤ HG := Subgroup.map_mono (gamma1_le_gammaDelta 21 D21)

instance : G1.IsFiniteRelIndex HG := inferInstance

/-- An `H`-invariant form on `Γ₁(21)` as a form on `Γ_Δ(21)`. -/
def toH {k : ℤ} (f : ModularForm G1 k) (hf : IsH k ⇑f) : ModularForm HG k where
  toFun := f
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    exact hf γ hγ
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' hc.of_isFiniteRelIndex

theorem coe_toH {k : ℤ} (f : ModularForm G1 k) (hf : IsH k ⇑f) : ⇑(toH f hf) = ⇑f := rfl

theorem width_HG : HG.strictWidthInfty = 1 := by
  apply Subgroup.strictWidthInfty_eq_one_of_T_mem
  apply gamma1_le_gammaDelta
  simp [ModularGroup.coe_T]

theorem sturm_HG : sturmLength HG 14 = 113 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

theorem R1_eq_zero : toH R1 isH_R1 = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm_HG] at hn
  rw [width_HG, coe_toH, FunLike.coe_zero]
  have h0 : qExpansion 1 (0 : ℍ → ℂ) = 0 := by
    have := ModularForm.qExpansion_smul one_pos one_mem_G1 (0 : ℂ) R1
    simp only [zero_smul] at this
    exact this
  rw [h0, map_zero]
  exact tab_R1 n hn

theorem relation_values (τ : ℍ) :
    toC (-84015792, 0) * (W1 τ ^ 2 * A1 τ) =
      toC (-12, -36) * (A1 τ ^ 6 * B1 τ) + toC (69, 0) * (A1 τ ^ 3 * B1 τ ^ 4) +
        toC (24, 36) * B1 τ ^ 7 := by
  have h := congrArg (fun F : ModularForm HG 14 => F τ) R1_eq_zero
  simp only [coe_toH, FunLike.coe_zero, Pi.zero_apply] at h
  change toC (-84015792, 0) * ((W1 τ * W1 τ) * A1 τ) -
    (toC (-12, -36) * (((A1 τ * A1 τ) * A1 τ) * ((A1 τ * A1 τ) * A1 τ) * B1 τ) +
      toC (69, 0) * (((A1 τ * A1 τ) * A1 τ) * ((B1 τ * B1 τ) * (B1 τ * B1 τ))) +
      toC (24, 36) * (((B1 τ * B1 τ) * (B1 τ * B1 τ)) * ((B1 τ * B1 τ) * B1 τ))) = 0 at h
  linear_combination h

end

end Paper60.L21

#print axioms Paper60.L21.isH_R1
#print axioms Paper60.L21.R1_eq_zero
#print axioms Paper60.L21.relation_values
