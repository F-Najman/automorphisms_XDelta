import Paper60.Gamma0ThirtySevenInvolution
import Paper60.Gamma0SixtyThree

/-! The level-37 exceptional case of Paper 60: `X₀(37)` has a non-modular automorphism. -/

namespace Paper60

open NormalizerLean.IndexComputation

private theorem mem_unitResidues_residue37 (u : (ZMod 37)ˣ) :
    residue u ∈ unitResidues 37 :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩

private theorem card_BG_gamma0_37 :
    Nat.card (NormalizerLean.BG (NormalizerLean.GammaDeltaR 37 (⊤ : Subgroup (ZMod 37)ˣ))) = 2 :=
  (indices_of_checks (⊤ : Subgroup (ZMod 37)ˣ) (unitResidues 37) 1 1 2
    (fun u => iff_of_true (Subgroup.mem_top u) (mem_unitResidues_residue37 u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2

/-- The modular automorphisms of `X₀(37)`: the normalizer of `Γ₀(37)` has index two. -/
theorem gamma0_37_modularAut_count :
    Nat.card {u : Analytic.Aut (gammaDelta 37 ⊤) // Analytic.IsModular u} = 2 := by
  rw [Analytic.card_modularAut_eq_real_normalizer_relIndex _ _ (Subgroup.mem_top _),
    gammaDeltaReal_eq_normalizerLean]
  exact card_BG_gamma0_37

/-! ### Fixed points of the Fricke involution -/

namespace Fricke37

open UpperHalfPlane
open scoped MatrixGroups

/-- The fixed-point equation of an element `[[a, b], [37 c, d]]` composed with `z ↦ -1/(37 z)`
gives a quadratic equation for `z`. -/
theorem quadratic_of_fixed (z : ℍ) (a b c d : ℤ)
    (hfix : ((a : ℂ) * (-1 / (37 * z)) + b) / ((37 * c : ℂ) * (-1 / (37 * z)) + d) = z) :
    (37 * d : ℂ) * z ^ 2 - 37 * (b + c) * z + a = 0 := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hD : ((37 * c : ℂ) * (-1 / (37 * z)) + d) ≠ 0 := by
    intro h
    rw [h, div_zero] at hfix
    exact hz hfix.symm
  rw [div_eq_iff hD] at hfix
  field_simp at hfix
  linear_combination -hfix

/-- From the quadratic equation: `b = c`, `d ≠ 0`, `x = b / d` and `37 d² y² = 1`
for `z = x + i y`. -/
theorem real_of_quadratic (z : ℍ) (a b c d : ℤ) (hdet : a * d - 37 * (b * c) = 1)
    (hq : (37 * d : ℂ) * z ^ 2 - 37 * (b + c) * z + a = 0) :
    b = c ∧ 2 * (d : ℝ) * z.re = 2 * b ∧ 37 * (d : ℝ) ^ 2 * z.im ^ 2 = 1 := by
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp [pow_two] at hre him
  have hy := z.im_pos
  have h1 : 2 * (d : ℝ) * z.re = b + c := by
    have : (37 * z.im) * (2 * (d : ℝ) * z.re - (b + c)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · nlinarith
    · linarith
  have hdetR : (a : ℝ) * d - 37 * (b * c) = 1 := by exact_mod_cast hdet
  have h2 : 37 * (d : ℝ) * (z.re ^ 2 + z.im ^ 2) = a := by
    linear_combination (-1) * hre + 37 * z.re * h1
  have h3 : 4 * (37 * (d : ℝ) ^ 2 * z.im ^ 2) = 4 - 37 * ((b : ℝ) - c) ^ 2 := by
    have : 37 * (d : ℝ) ^ 2 * (z.re ^ 2 + z.im ^ 2) = a * d := by rw [← h2]; ring
    linear_combination 4 * this + 4 * hdetR - 37 * (2 * (d : ℝ) * z.re + (b + c)) * h1
  have hd0 : d ≠ 0 := by
    rintro rfl
    have : (37 : ℤ) ∣ 1 := ⟨-(b * c), by linarith⟩
    norm_num at this
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  have hbc : b = c := by
    have hpos : 0 < 4 - 37 * ((b : ℝ) - c) ^ 2 := by
      rw [← h3]
      have : 0 < (d : ℝ) ^ 2 := by positivity
      have : 0 < z.im ^ 2 := by positivity
      positivity
    by_contra hne
    have : (1 : ℝ) ≤ ((b : ℝ) - c) ^ 2 := by
      have : (b - c : ℤ) ≠ 0 := sub_ne_zero.mpr hne
      have h4 : (1 : ℤ) ≤ (b - c) ^ 2 := by nlinarith [sq_pos_of_ne_zero this]
      exact_mod_cast h4
    nlinarith
  subst hbc
  refine ⟨rfl, by linarith, ?_⟩
  nlinarith

/-! ### Reduction to the standard fundamental domain -/

/-- The transformed binary quadratic form has discriminant `-148`. -/
theorem disc_transform (a b d α β κ δ : ℤ) (hdet : a * d - 37 * (b * b) = 1)
    (hh : α * δ - β * κ = 1) :
    (2 * 37 * d * α * β - 74 * b * (α * δ + β * κ) + 2 * a * κ * δ) ^ 2 -
      4 * (37 * d * α ^ 2 - 74 * b * α * κ + a * κ ^ 2) *
        (37 * d * β ^ 2 - 74 * b * β * δ + a * δ ^ 2) = -148 := by
  linear_combination ((74 * b) ^ 2 - 4 * 37 * d * a) * (α * δ - β * κ + 1) * hh - 148 * hdet

/-- The facts about a root `z₀` of an integral quadratic form of discriminant `-148`. -/
theorem form_facts (z0 : ℍ) (A B C : ℤ)
    (h : (A : ℂ) * z0 ^ 2 + B * z0 + C = 0) (hdisc : B ^ 2 - 4 * A * C = -148) :
    A ≠ 0 ∧ (B : ℝ) = -2 * A * z0.re ∧ (C : ℝ) = A * (z0.re ^ 2 + z0.im ^ 2) ∧
      (A : ℝ) ^ 2 * z0.im ^ 2 = 37 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have hy := z0.im_pos
  have hB : (B : ℝ) = -2 * A * z0.re := by
    have : z0.im * (2 * A * z0.re + B) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hy.ne'
    · linarith
  have hC : (C : ℝ) = A * (z0.re ^ 2 + z0.im ^ 2) := by
    have : (C : ℝ) = -(A * (z0.re * z0.re - z0.im * z0.im)) - B * z0.re := by linarith
    rw [this, hB]; ring
  have hdiscR : (B : ℝ) ^ 2 - 4 * A * C = -148 := by exact_mod_cast hdisc
  have h37 : (A : ℝ) ^ 2 * z0.im ^ 2 = 37 := by
    rw [hB, hC] at hdiscR
    nlinarith
  refine ⟨?_, hB, hC, h37⟩
  rintro rfl
  simp at h37

/-- The reduced forms of discriminant `-148`. -/
theorem enum_forms (A B C : ℤ) (h1 : B ^ 2 ≤ A ^ 2) (h2 : A ^ 2 ≤ A * C)
    (hd : B ^ 2 - 4 * A * C = -148) :
    (A = 1 ∧ B = 0 ∧ C = 37) ∨ (A = -1 ∧ B = 0 ∧ C = -37) ∨ (A = 2 ∧ B = 2 ∧ C = 19) ∨
      (A = 2 ∧ B = -2 ∧ C = 19) ∨ (A = -2 ∧ B = 2 ∧ C = -19) ∨ (A = -2 ∧ B = -2 ∧ C = -19) := by
  have hA : A ^ 2 ≤ 49 := by nlinarith
  have hA' : -7 ≤ A ∧ A ≤ 7 := by constructor <;> nlinarith
  have hB' : -7 ≤ B ∧ B ≤ 7 := by constructor <;> nlinarith
  obtain ⟨hA1, hA2⟩ := hA'
  obtain ⟨hB1, hB2⟩ := hB'
  interval_cases A <;> interval_cases B <;> omega

/-! ### Congruences modulo 37 -/

theorem modcase1 : ∀ a κ δ : ZMod 37, a * κ ^ 2 = 1 → 2 * a * κ * δ = 0 → δ = 0 := by decide +kernel
theorem modcase1' : ∀ a κ δ : ZMod 37, a * κ ^ 2 = -1 → 2 * a * κ * δ = 0 → δ = 0 := by
  decide +kernel
theorem modcase2 : ∀ a κ δ : ZMod 37, a * κ ^ 2 = 2 → 2 * a * κ * δ = 2 → κ = 2 * δ := by
  decide +kernel
theorem modcase3 : ∀ a κ δ : ZMod 37, a * κ ^ 2 = 2 → 2 * a * κ * δ = -2 → κ = -2 * δ := by
  decide +kernel
theorem modcase4 : ∀ a κ δ : ZMod 37, a * κ ^ 2 = -2 → 2 * a * κ * δ = 2 → κ = -2 * δ := by
  decide +kernel
theorem modcase5 : ∀ a κ δ : ZMod 37, a * κ ^ 2 = -2 → 2 * a * κ * δ = -2 → κ = 2 * δ := by
  decide +kernel

theorem cast_formA (a b d α κ : ℤ) :
    (((37 * d * α ^ 2 - 74 * b * α * κ + a * κ ^ 2 : ℤ)) : ZMod 37) = a * κ ^ 2 := by
  have h37 : (37 : ZMod 37) = 0 := by decide
  have h74 : (74 : ZMod 37) = 0 := by decide
  push_cast
  rw [h37, h74]; ring

theorem cast_formB (a b d α β κ δ : ℤ) :
    (((2 * 37 * d * α * β - 74 * b * (α * δ + β * κ) + 2 * a * κ * δ : ℤ)) : ZMod 37) =
      2 * a * κ * δ := by
  have h37 : (37 : ZMod 37) = 0 := by decide
  have h74 : (74 : ZMod 37) = 0 := by decide
  push_cast
  rw [h74]; ring

/-! ### The three candidate fixed points -/

/-- The point `ptP x y` with real part `x` and imaginary part `y > 0`. -/
noncomputable def ptP (x y : ℝ) (hy : 0 < y) : ℍ := UpperHalfPlane.mk ⟨x, y⟩ hy

theorem sqrt37_pos : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)

noncomputable def P1 : ℍ := ptP 0 (Real.sqrt 37) sqrt37_pos
noncomputable def P2 : ℍ := ptP (1 / 2) (Real.sqrt 37 / 2) (by have := sqrt37_pos; positivity)
noncomputable def P3 : ℍ := ptP (-1 / 2) (Real.sqrt 37 / 2) (by have := sqrt37_pos; positivity)

/-- `S` -/
def M1 : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
def M2 : SL(2, ℤ) := ⟨!![-1, 0; 2, -1], by simp [Matrix.det_fin_two]⟩
def M3 : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def T1 : ℍ := M1 • P1
noncomputable def T2 : ℍ := M2 • P2
noncomputable def T3 : ℍ := M3 • P3

theorem eq_ptP (z : ℍ) (x y : ℝ) (hy : 0 < y) (hx : z.re = x) (hyy : z.im = y) : z = ptP x y hy := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [ptP, hx, hyy]

theorem ll1 (h : SL(2, ℤ)) : ((h * M1⁻¹ : SL(2, ℤ)) 1 0 : ℤ) = -(h 1 1) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  simp [M1, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem ll2 (h : SL(2, ℤ)) : ((h * M2⁻¹ : SL(2, ℤ)) 1 0 : ℤ) = -(h 1 0) - 2 * (h 1 1) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  simp [M2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem ll3 (h : SL(2, ℤ)) : ((h * M3⁻¹ : SL(2, ℤ)) 1 0 : ℤ) = h 1 0 - 2 * (h 1 1) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  simp [M3, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem im_eq (y k : ℝ) (hy : 0 < y) (hk : 0 < k) (h : k ^ 2 * y ^ 2 = 37) :
    y = Real.sqrt 37 / k := by
  have h1 : k * y = Real.sqrt 37 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ k * y)]
    congr 1; nlinarith
  field_simp
  linarith

theorem mem_gamma0_of_zmod (g : SL(2, ℤ)) (h : ((g 1 0 : ℤ) : ZMod 37) = 0) :
    g ∈ CongruenceSubgroup.Gamma0 37 := CongruenceSubgroup.Gamma0_mem.mpr h

theorem fixed_orbit (z : ℍ) (a b d : ℤ) (hdet : a * d - 37 * (b * b) = 1)
    (hq : (37 * d : ℂ) * z ^ 2 - 37 * (b + b) * z + a = 0) :
    ∃ γ ∈ CongruenceSubgroup.Gamma0 37, z = γ • T1 ∨ z = γ • T2 ∨ z = γ • T3 := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℍ, z0 = g • z := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : SL(2, ℤ), h = g⁻¹ := ⟨_, rfl⟩
  have hzh : z = h • z0 := by rw [hh, hz0, inv_smul_smul]
  rw [← hz0] at hg
  obtain ⟨α, hα⟩ : ∃ α : ℤ, α = h 0 0 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = h 0 1 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, κ = h 1 0 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = h 1 1 := ⟨_, rfl⟩
  have hhd : α * δ - β * κ = 1 := by
    have := h.det_coe
    rw [Matrix.det_fin_two] at this
    rw [hα, hβ, hκ, hδ]; exact this
  have e := UpperHalfPlane.coe_specialLinearGroup_apply h z0
  rw [← hzh] at e
  simp only [eq_intCast, Complex.ofReal_intCast] at e
  rw [← hα, ← hβ, ← hκ, ← hδ] at e
  have hden : (κ : ℂ) * z0 + δ ≠ 0 := by
    intro h0
    rw [h0, div_zero] at e
    exact z.ne_zero e
  rw [eq_div_iff hden] at e
  -- the transformed form
  set A : ℤ := 37 * d * α ^ 2 - 74 * b * α * κ + a * κ ^ 2 with hA
  set B : ℤ := 2 * 37 * d * α * β - 74 * b * (α * δ + β * κ) + 2 * a * κ * δ with hB
  set C : ℤ := 37 * d * β ^ 2 - 74 * b * β * δ + a * δ ^ 2 with hC
  have hform : (A : ℂ) * z0 ^ 2 + B * z0 + C = 0 := by
    rw [hA, hB, hC]; push_cast
    linear_combination ((κ : ℂ) * z0 + δ) ^ 2 * hq -
      (37 * d * ((α : ℂ) * z0 + β + z * (κ * z0 + δ)) - 74 * b * (κ * z0 + δ)) * e
  have hdisc : B ^ 2 - 4 * A * C = -148 := disc_transform a b d α β κ δ hdet hhd
  obtain ⟨hA0, hBr, hCr, hAy⟩ := form_facts z0 A B C hform hdisc
  have hx := hg.2
  have hn := hg.1
  rw [Complex.normSq_apply] at hn
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hn
  have hB2 : B ^ 2 ≤ A ^ 2 := by
    have : (B : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by
      rw [hBr]
      have h1 := abs_le.mp hx
      have h2 : 0 ≤ (A : ℝ) ^ 2 * (1 - 4 * z0.re ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith)
      nlinarith [h2]
    exact_mod_cast this
  have hAC : A ^ 2 ≤ A * C := by
    have : (A : ℝ) ^ 2 ≤ A * C := by
      rw [hCr]
      have h2 : 0 ≤ (A : ℝ) ^ 2 * (z0.re ^ 2 + z0.im ^ 2 - 1) :=
        mul_nonneg (sq_nonneg _) (by nlinarith)
      nlinarith [h2]
    exact_mod_cast this
  have zA : ((A : ℤ) : ZMod 37) = (a : ZMod 37) * κ ^ 2 := by rw [hA]; exact cast_formA a b d α κ
  have zB : ((B : ℤ) : ZMod 37) = 2 * (a : ZMod 37) * κ * δ := by
    rw [hB]; exact cast_formB a b d α β κ δ
  have hy0 := z0.im_pos
  have hcase : (z0 = P1 ∧ ((δ : ℤ) : ZMod 37) = 0) ∨
      (z0 = P3 ∧ ((κ : ℤ) : ZMod 37) = 2 * δ) ∨ (z0 = P2 ∧ ((κ : ℤ) : ZMod 37) = -2 * δ) := by
    rcases enum_forms A B C hB2 hAC hdisc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hAr : (A : ℝ) = 1 := by exact_mod_cast h1
      have hBz : (B : ℝ) = 0 := by exact_mod_cast h2
      have hx0 : z0.re = 0 := by rw [hAr, hBz] at hBr; linarith
      have hyy : z0.im = Real.sqrt 37 := by
        have := im_eq z0.im 1 hy0 one_pos (by rw [hAr] at hAy; linarith)
        simpa using this
      refine Or.inl ⟨eq_ptP z0 0 _ sqrt37_pos hx0 hyy, modcase1 a κ δ ?_ ?_⟩
      · rw [← zA, h1]; simp
      · rw [← zB, h2]; simp
    · have hAr : (A : ℝ) = -1 := by exact_mod_cast h1
      have hBz : (B : ℝ) = 0 := by exact_mod_cast h2
      have hx0 : z0.re = 0 := by rw [hAr, hBz] at hBr; linarith
      have hyy : z0.im = Real.sqrt 37 := by
        have := im_eq z0.im 1 hy0 one_pos (by rw [hAr] at hAy; linarith)
        simpa using this
      refine Or.inl ⟨eq_ptP z0 0 _ sqrt37_pos hx0 hyy, modcase1' a κ δ ?_ ?_⟩
      · rw [← zA, h1]; simp
      · rw [← zB, h2]; simp
    · have hAr : (A : ℝ) = 2 := by exact_mod_cast h1
      have hBz : (B : ℝ) = 2 := by exact_mod_cast h2
      have hx0 : z0.re = -1 / 2 := by rw [hAr, hBz] at hBr; linarith
      have hyy : z0.im = Real.sqrt 37 / 2 := by
        exact im_eq z0.im 2 hy0 two_pos (by rw [hAr] at hAy; linarith)
      refine Or.inr (Or.inl ⟨eq_ptP z0 (-1 / 2) _ (by have := sqrt37_pos; positivity) hx0 hyy,
        modcase2 a κ δ ?_ ?_⟩)
      · rw [← zA, h1]; simp
      · rw [← zB, h2]; simp
    · have hAr : (A : ℝ) = 2 := by exact_mod_cast h1
      have hBz : (B : ℝ) = -2 := by exact_mod_cast h2
      have hx0 : z0.re = 1 / 2 := by rw [hAr, hBz] at hBr; linarith
      have hyy : z0.im = Real.sqrt 37 / 2 := by
        exact im_eq z0.im 2 hy0 two_pos (by rw [hAr] at hAy; linarith)
      refine Or.inr (Or.inr ⟨eq_ptP z0 (1 / 2) _ (by have := sqrt37_pos; positivity) hx0 hyy,
        modcase3 a κ δ ?_ ?_⟩)
      · rw [← zA, h1]; simp
      · rw [← zB, h2]; simp
    · have hAr : (A : ℝ) = -2 := by exact_mod_cast h1
      have hBz : (B : ℝ) = 2 := by exact_mod_cast h2
      have hx0 : z0.re = 1 / 2 := by rw [hAr, hBz] at hBr; linarith
      have hyy : z0.im = Real.sqrt 37 / 2 := by
        exact im_eq z0.im 2 hy0 two_pos (by rw [hAr] at hAy; linarith)
      refine Or.inr (Or.inr ⟨eq_ptP z0 (1 / 2) _ (by have := sqrt37_pos; positivity) hx0 hyy,
        modcase4 a κ δ ?_ ?_⟩)
      · rw [← zA, h1]; simp
      · rw [← zB, h2]; simp
    · have hAr : (A : ℝ) = -2 := by exact_mod_cast h1
      have hBz : (B : ℝ) = -2 := by exact_mod_cast h2
      have hx0 : z0.re = -1 / 2 := by rw [hAr, hBz] at hBr; linarith
      have hyy : z0.im = Real.sqrt 37 / 2 := by
        exact im_eq z0.im 2 hy0 two_pos (by rw [hAr] at hAy; linarith)
      refine Or.inr (Or.inl ⟨eq_ptP z0 (-1 / 2) _ (by have := sqrt37_pos; positivity) hx0 hyy,
        modcase5 a κ δ ?_ ?_⟩)
      · rw [← zA, h1]; simp
      · rw [← zB, h2]; simp
  rcases hcase with ⟨hP, hd⟩ | ⟨hP, hk⟩ | ⟨hP, hk⟩
  · refine ⟨h * M1⁻¹, mem_gamma0_of_zmod _ ?_, Or.inl ?_⟩
    · rw [ll1, ← hδ]; push_cast; rw [hd]; simp
    · show z = (h * M1⁻¹) • (M1 • P1)
      rw [mul_smul, inv_smul_smul, hzh, hP]
  · refine ⟨h * M3⁻¹, mem_gamma0_of_zmod _ ?_, Or.inr (Or.inr ?_)⟩
    · rw [ll3, ← hδ, ← hκ]; push_cast; rw [hk]; ring
    · show z = (h * M3⁻¹) • (M3 • P3)
      rw [mul_smul, inv_smul_smul, hzh, hP]
  · refine ⟨h * M2⁻¹, mem_gamma0_of_zmod _ ?_, Or.inr (Or.inl ?_)⟩
    · rw [ll2, ← hδ, ← hκ]; push_cast; rw [hk]; ring
    · show z = (h * M2⁻¹) • (M2 • P2)
      rw [mul_smul, inv_smul_smul, hzh, hP]

/-! ### The Fricke involution as a real matrix -/

/-- The Fricke matrix `(1/√37) [[0, -1], [37, 0]]`. -/
noncomputable def wSL : SL(2, ℝ) :=
  ⟨!![0, -(Real.sqrt 37)⁻¹; Real.sqrt 37, 0], by
    have h : Real.sqrt 37 ≠ 0 := sqrt37_pos.ne'
    simp [Matrix.det_fin_two, h]⟩

theorem sqrt37_mul_self : Real.sqrt 37 * Real.sqrt 37 = 37 := Real.mul_self_sqrt (by norm_num)

theorem coe_wSL_smul (z : ℍ) : ((wSL • z : ℍ) : ℂ) = -1 / (37 * z) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have h : (Real.sqrt 37 : ℂ) ≠ 0 := by exact_mod_cast sqrt37_pos.ne'
  have h2 : (Real.sqrt 37 : ℂ) * Real.sqrt 37 = 37 := by exact_mod_cast sqrt37_mul_self
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  simp [wSL]
  field_simp
  linear_combination h2

theorem fixed_of_gamma (z : ℍ) (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 37)
    (hfix : γ • (wSL • z) = z) :
    ∃ γ' ∈ CongruenceSubgroup.Gamma0 37, z = γ' • T1 ∨ z = γ' • T2 ∨ z = γ' • T3 := by
  have h1 : (((γ 1 0 : ℤ) : ZMod 37)) = 0 := CongruenceSubgroup.Gamma0_mem.mp hγ
  have h2 : ((37 : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mp h1
  obtain ⟨c, hc⟩ := h2
  have hdet : γ 0 0 * γ 1 1 - 37 * (γ 0 1 * c) = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two, hc] at this
    push_cast at this
    linarith
  have e := UpperHalfPlane.coe_specialLinearGroup_apply γ (wSL • z)
  rw [hfix, coe_wSL_smul] at e
  simp only [eq_intCast, Complex.ofReal_intCast, hc] at e
  have hq := quadratic_of_fixed z (γ 0 0) (γ 0 1) c (γ 1 1) (by push_cast at e ⊢; exact e.symm)
  obtain ⟨hbc, -⟩ := real_of_quadratic z _ _ _ _ hdet hq
  rw [← hbc] at hq hdet
  exact fixed_orbit z _ _ _ hdet hq

/-! ### Fricke conjugation preserves `Γ₀(37)` -/

theorem conj_wSL (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = 37 * c) :
    ∃ γ' : SL(2, ℤ), (γ' 1 0 : ℤ) = 37 * (-γ 0 1) ∧
      wSL * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * wSL⁻¹ =
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ' := by
  have hdet : γ 0 0 * γ 1 1 - 37 * (γ 0 1 * c) = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two, hc] at this
    push_cast at this
    linarith
  obtain ⟨γ', hγ'e⟩ : ∃ γ' : SL(2, ℤ), (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 1 1, -c; -37 * γ 0 1, γ 0 0] :=
    ⟨⟨!![γ 1 1, -c; -37 * γ 0 1, γ 0 0], by
      rw [Matrix.det_fin_two]; simp; linarith⟩, rfl⟩
  refine ⟨γ', by simp [hγ'e], ?_⟩
  have hs : Real.sqrt 37 ≠ 0 := sqrt37_pos.ne'
  have hss := sqrt37_mul_self
  have hcR : ((γ 1 0 : ℤ) : ℝ) = 37 * c := by exact_mod_cast hc
  have hmap : ∀ g : SL(2, ℤ),
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![(g 0 0 : ℝ), g 0 1; g 1 0, g 1 1] := by
    intro g
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hw : ((wSL : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -(Real.sqrt 37)⁻¹; Real.sqrt 37, 0] := rfl
  have hwinv : ((wSL⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, (Real.sqrt 37)⁻¹; -Real.sqrt 37, 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [wSL]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hw, hmap, hwinv,
    hmap, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  have hsq : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [hcR, hγ'e] <;> field_simp <;>
    first | ring1 | (rw [hsq]; done) | (rw [hsq]; ring1) | nlinarith [hss]

/-! ### The Fricke involution in the projective normalizer -/

open TauCeti Matrix.SpecialLinearGroup in
theorem psl_smul_int (γ : SL(2, ℤ)) (y : ℍ) : (sl2zToPSL2R γ) • y = γ • y := by
  rw [sl2zToPSL2R_apply, UpperHalfPlane.pslMk_smul]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

open TauCeti Matrix.SpecialLinearGroup in
/-- The Fricke involution as an element of `PSL(2, ℝ)`. -/
noncomputable def wP : PSL(2, ℝ) := QuotientGroup.mk wSL

open TauCeti Matrix.SpecialLinearGroup in
theorem wSL_mul_self : wSL * wSL = -1 := by
  have hs : Real.sqrt 37 ≠ 0 := sqrt37_pos.ne'
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  have hw : ((wSL : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -(Real.sqrt 37)⁻¹; Real.sqrt 37, 0] := rfl
  rw [hw, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hs]

open TauCeti Matrix.SpecialLinearGroup in
theorem wP_mul_self : wP * wP = 1 := by
  unfold wP
  rw [← QuotientGroup.mk_mul, wSL_mul_self]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl))

open TauCeti Matrix.SpecialLinearGroup in
theorem wP_conj_mem {g : PSL(2, ℝ)} (hg : g ∈ Analytic.projectiveGroup (gammaDelta 37 ⊤)) :
    wP * g * wP⁻¹ ∈ Analytic.projectiveGroup (gammaDelta 37 ⊤) := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
  rw [gammaDelta_top] at hγ
  have h1 : (((γ 1 0 : ℤ) : ZMod 37)) = 0 := CongruenceSubgroup.Gamma0_mem.mp hγ
  have h2 : ((37 : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mp h1
  obtain ⟨c, hc⟩ := h2
  obtain ⟨γ', hγ'1, hγ'⟩ := conj_wSL γ c (by exact_mod_cast hc)
  refine Subgroup.mem_map.mpr ⟨γ', ?_, ?_⟩
  · rw [gammaDelta_top]
    exact CongruenceSubgroup.Gamma0_mem.mpr (by rw [hγ'1]; push_cast; rw [show (37 : ZMod 37) = 0 from by decide]; simp)
  · rw [sl2zToPSL2R_apply, sl2zToPSL2R_apply, ← hγ']
    unfold wP
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]

open TauCeti Matrix.SpecialLinearGroup in
theorem wP_mem_normalizer :
    wP ∈ Subgroup.normalizer (Analytic.projectiveGroup (gammaDelta 37 ⊤) : Set PSL(2, ℝ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => wP_conj_mem hh, fun hh => ?_⟩
  have hinv : wP⁻¹ = wP := inv_eq_of_mul_eq_one_right wP_mul_self
  have := wP_conj_mem hh
  rw [hinv] at this hh
  have e : wP * (wP * h * wP) * wP = h := by
    calc wP * (wP * h * wP) * wP = (wP * wP) * h * (wP * wP) := by group
      _ = h := by rw [wP_mul_self]; group
  rwa [e] at this

open TauCeti Matrix.SpecialLinearGroup in
/-- The Fricke involution of `X₀(37)`, as a modular automorphism. -/
noncomputable def Uw : Analytic.Aut (gammaDelta 37 ⊤) :=
  Analytic.normalizerAut ⟨wP, wP_mem_normalizer⟩

open TauCeti Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient in
theorem fixed_interior (z : ℍ)
    (h : Uw (ofQuotient (Quotient.mk'' z)) = ofQuotient (Quotient.mk'' z)) :
    ∃ i : Fin 3, (ofQuotient (Quotient.mk'' z) : Analytic.Curve (gammaDelta 37 ⊤)) =
      ofQuotient (Quotient.mk'' (![T1, T2, T3] i)) := by
  have hU : Uw (ofQuotient (Quotient.mk'' z) : Analytic.Curve (gammaDelta 37 ⊤)) =
      ofQuotient (Quotient.mk'' (wP • z)) := rfl
  rw [hU] at h
  have h' := ofQuotient_injective h
  have hrel := MulAction.orbitRel_apply.mp (Quotient.exact h')
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hrel
  obtain ⟨γ, hγ, hγg⟩ := Subgroup.mem_map.mp g.2
  have hγz : γ • z = wSL • z := by
    rw [← psl_smul_int, hγg]
    exact hg
  have hfix : γ⁻¹ • (wSL • z) = z := by rw [← hγz, inv_smul_smul]
  rw [gammaDelta_top] at hγ
  obtain ⟨γ', hγ', hz⟩ := fixed_of_gamma z γ⁻¹ (inv_mem hγ) hfix
  have hmem : sl2zToPSL2R γ' ∈ Analytic.projectiveGroup (gammaDelta 37 ⊤) :=
    Subgroup.mem_map.mpr ⟨γ', by rw [gammaDelta_top]; exact hγ', rfl⟩
  have key : ∀ T : ℍ, z = γ' • T →
      (ofQuotient (Quotient.mk'' z) : Analytic.Curve (gammaDelta 37 ⊤)) =
        ofQuotient (Quotient.mk'' T) := by
    intro T hT
    congr 1
    apply Quotient.sound
    refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨_, hmem⟩, ?_⟩)
    show sl2zToPSL2R γ' • T = z
    rw [psl_smul_int, hT]
  rcases hz with hz | hz | hz
  · exact ⟨0, key _ hz⟩
  · exact ⟨1, key _ hz⟩
  · exact ⟨2, key _ hz⟩

end Fricke37

open Subgroup.CompactifiedQuotient in
/-- The Fricke involution of `X₀(37)` fixes at most five points: the two cusps and at most three
points of the upper half plane. -/
theorem fricke37_fixed_card_le (S : Finset X37) (hS : ∀ x ∈ S, Fricke37.Uw x = x) :
    S.card ≤ 5 := by
  classical
  have hc : Nat.card (Analytic.projectiveGroup (gammaDelta 37 ⊤)).CuspOrbit = 2 := by
    rw [gammaDelta_top]; exact gamma0_37_cusps
  haveI : Finite (Analytic.projectiveGroup (gammaDelta 37 ⊤)).CuspOrbit :=
    Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  letI := Fintype.ofFinite (Analytic.projectiveGroup (gammaDelta 37 ⊤)).CuspOrbit
  let A : Finset X37 := Finset.univ.image fun i : Fin 3 =>
    (ofQuotient (Quotient.mk'' (![Fricke37.T1, Fricke37.T2, Fricke37.T3] i)) : X37)
  let B : Finset X37 := Finset.univ.image (fun c => (ofCusp c : X37))
  have hsub : S ⊆ A ∪ B := by
    intro x hx
    cases x with
    | ofQuotient q =>
      induction q using Quotient.inductionOn with
      | _ z =>
        obtain ⟨i, hi⟩ := Fricke37.fixed_interior z (hS _ hx)
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)
    | ofCusp c =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
  have hA : A.card ≤ 3 := (Finset.card_image_le).trans (by simp)
  have hB : B.card ≤ 2 := (Finset.card_image_le).trans (by
    rw [Finset.card_univ, Fintype.card_eq_nat_card, hc])
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

open scoped Manifold in
/-- **Level 37.** `X₀(37)` has a non-modular automorphism: its hyperelliptic involution. -/
theorem exists_nonmodular_gamma0_37 :
    ∃ u : Analytic.Aut (gammaDelta 37 ⊤), ¬ Analytic.IsModular u := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  obtain ⟨ι, hι1, S, hS, hfix⟩ := exists_involution_fixing_six_points
  have hcount := gamma0_37_modularAut_count
  have hU1 : Fricke37.Uw ≠ Diffeomorph.refl _ _ _ := fun h => by
    have := fricke37_fixed_card_le S (fun x _ => by rw [h]; rfl)
    omega
  have hU2 : Fricke37.Uw ≠ ι := fun h => by
    have := fricke37_fixed_card_le S (fun x hx => by rw [h]; exact hfix x hx)
    omega
  haveI : Finite {u : Analytic.Aut (gammaDelta 37 ⊤) // Analytic.IsModular u} :=
    Nat.finite_of_card_ne_zero (by rw [hcount]; norm_num)
  letI := Fintype.ofFinite {u : Analytic.Aut (gammaDelta 37 ⊤) // Analytic.IsModular u}
  have h3 : 2 < Fintype.card {u : Analytic.Aut (gammaDelta 37 ⊤) // Analytic.IsModular u} :=
    Fintype.two_lt_card_iff.mpr
      ⟨⟨Diffeomorph.refl _ _ _, hall _⟩, ⟨Fricke37.Uw, hall _⟩, ⟨ι, hall _⟩,
        fun h => hU1 (congrArg Subtype.val h).symm, fun h => hι1 (congrArg Subtype.val h).symm,
        fun h => hU2 (congrArg Subtype.val h)⟩
  rw [Fintype.card_eq_nat_card, hcount] at h3
  omega

#print axioms Paper60.gamma0_37_modularAut_count
#print axioms Paper60.Fricke37.fixed_of_gamma
#print axioms Paper60.fricke37_fixed_card_le
#print axioms Paper60.exists_nonmodular_gamma0_37

end Paper60
