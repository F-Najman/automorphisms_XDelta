import Paper60.OpusBases.X96T

/-! The modular stabilizer of infinity on X₀(96). The argument follows
`T2Row17Inf`, with 96 dividing x² forcing 24 to divide x. -/

namespace Paper60.OpusBases.X96Inf

open Matrix Matrix.SpecialLinearGroup TauCeti NormalizerLean
open scoped MatrixGroups OnePoint
open Paper60.OpusBases.G96 (H mem_H_iff neg_one_mem_Da)
open Paper60.OpusBases.X96T (X K0 RS tAut gT x0 piZ comap_image_K0 image_K0 mem_K0_of tAut_x0
  orderOf_tAut k_genus)

noncomputable section

local instance : CompactSpace X := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X := H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

abbrev NH := Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ))

/-- `T(i) = [[1, i/4], [0, 1]]`. -/
def TT (i : ℤ) : SL(2, ℝ) := ⟨!![1, i / 4; 0, 1], by rw [det_fin_two_of]; ring⟩

theorem TT_mul (i j : ℤ) : TT i * TT j = TT (i + j) := by
  apply Subtype.ext
  rw [coe_mul]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [TT, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem TT_nat (r : ℕ) : TT r = S 4 ^ r := by
  apply Subtype.ext
  rw [coe_S_pow]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [TT]; ring

theorem TT4_mem (q : ℤ) : TT (4 * q) ∈ K0 := by
  refine mem_K0_of _ 1 q 0 1 (by ring) ?_ (by simp) (by decide +kernel)
  change !![(1 : ℝ), ((4 * q : ℤ) : ℝ) / 4; 0, 1] = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp

theorem entry_of_mem {x : SL(2, ℝ)} (hx : x ∈ K0) :
    ∃ γ : SL(2, ℤ), γ ∈ H ∧ ∀ i j, (x : Matrix (Fin 2) (Fin 2) ℝ) i j = ((γ i j : ℤ) : ℝ) := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hx
  exact ⟨γ, hγ, fun i j ↦ by simp⟩

def T1 : SL(2, ℝ) := ⟨!![1, 1; 0, 1], by rw [det_fin_two_of]; norm_num⟩
def L1 : SL(2, ℝ) := ⟨!![1, 0; 96, 1], by rw [det_fin_two_of]; norm_num⟩

theorem T1_mem : T1 ∈ K0 :=
  mem_K0_of _ 1 1 0 1 (by norm_num) (by ext i j; fin_cases i <;> fin_cases j <;> simp [T1]) (by simp)
    (by decide +kernel)

theorem L1_mem : L1 ∈ K0 :=
  mem_K0_of _ 1 0 96 1 (by norm_num) (by ext i j; fin_cases i <;> fin_cases j <;> simp [L1])
    (by decide) (by decide +kernel)

theorem dvd24 (x : ℤ) (h : (96 : ℤ) ∣ x ^ 2) : (24 : ℤ) ∣ x := by
  have hn : 96 ∣ x.natAbs ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    rwa [Int.natAbs_pow] at this
  have key : ∀ r < 96, r ^ 2 % 96 = 0 → r % 24 = 0 := by decide +kernel
  have h1 : (x.natAbs % 96) ^ 2 % 96 = 0 := by
    rw [← Nat.pow_mod]
    exact Nat.mod_eq_zero_of_dvd hn
  have h2 := key _ (Nat.mod_lt _ (by norm_num)) h1
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 24 ∣ 96)] at h2
  exact Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mod_eq_zero h2)

theorem fix_inf (h : SL(2, ℝ)) (hN : h ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)))
    (hc0 : (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) :
    ∃ i : ℤ, h = TT i ∨ h = -TT i := by
  have hNi : h⁻¹ ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := Subgroup.inv_mem _ hN
  have h1 : h * T1 * h⁻¹ ∈ K0 := (Subgroup.mem_normalizer_iff.mp hN _).mp T1_mem
  have h2 : h⁻¹ * T1 * h ∈ K0 := by
    have := (Subgroup.mem_normalizer_iff.mp hNi _).mp T1_mem
    rwa [inv_inv] at this
  have h3 : h * L1 * h⁻¹ ∈ K0 := (Subgroup.mem_normalizer_iff.mp hN _).mp L1_mem
  have hdet : (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  obtain ⟨γ₁, -, e₁⟩ := entry_of_mem h1
  obtain ⟨γ₂, -, e₂⟩ := entry_of_mem h2
  obtain ⟨γ₃, hγ₃, e₃⟩ := entry_of_mem h3
  have E : ∀ (x y : SL(2, ℝ)) (i j : Fin 2), ((x * y * x⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((x : Matrix (Fin 2) (Fin 2) ℝ) * (y : Matrix (Fin 2) (Fin 2) ℝ) *
        adjugate (x : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
    intro x y i j
    rw [coe_mul, coe_mul, coe_inv]
  have E' : ∀ (x y : SL(2, ℝ)) (i j : Fin 2), ((x⁻¹ * y * x : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (adjugate (x : Matrix (Fin 2) (Fin 2) ℝ) * (y : Matrix (Fin 2) (Fin 2) ℝ) *
        (x : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
    intro x y i j
    rw [coe_mul, coe_mul, coe_inv]
  set a := (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with ha
  set b := (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hb
  set c := (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 with hc
  set d := (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 with hd
  have hH : (h : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; c, d] := Matrix.eta_fin_two _
  rw [hc0] at hdet
  have hH' : (h : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; 0, d] := by rw [hH, hc0]
  have m01 : ((γ₁ 0 1 : ℤ) : ℝ) = a ^ 2 := by
    rw [← e₁, E, hH', adjugate_fin_two_of]
    simp [T1, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have n01 : ((γ₂ 0 1 : ℤ) : ℝ) = d ^ 2 := by
    rw [← e₂, E', hH', adjugate_fin_two_of]
    simp [T1, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have l00 : ((γ₃ 0 0 : ℤ) : ℝ) = 1 + 96 * b * d := by
    rw [← e₃, E, hH', adjugate_fin_two_of]
    simp [L1, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hdet
  have l01 : ((γ₃ 0 1 : ℤ) : ℝ) = -(96 * b ^ 2) := by
    rw [← e₃, E, hH', adjugate_fin_two_of]
    simp [L1, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hmm : γ₁ 0 1 * γ₂ 0 1 = 1 := by
    have : ((γ₁ 0 1 * γ₂ 0 1 : ℤ) : ℝ) = 1 := by
      push_cast
      rw [m01, n01]
      linear_combination (a * d + 1) * hdet
    exact_mod_cast this
  have hm0 : 0 ≤ γ₁ 0 1 := by
    have : (0 : ℝ) ≤ ((γ₁ 0 1 : ℤ) : ℝ) := by rw [m01]; positivity
    exact_mod_cast this
  have hm1 : γ₁ 0 1 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmm with h | h
    · exact h
    · omega
  have ha2 : a ^ 2 = 1 := by rw [← m01, hm1]; norm_num
  have hda : d = a := by
    have : a * (d - a) = 0 := by linear_combination hdet - ha2
    rcases mul_eq_zero.mp this with h | h
    · rw [h] at ha2; norm_num at ha2
    · linarith
  -- `x = 96 b d` is an integer with `96 ∣ x²`
  set x : ℤ := γ₃ 0 0 - 1 with hxdef
  have hx : (x : ℝ) = 96 * b * d := by rw [hxdef]; push_cast; rw [l00]; ring
  have hx2 : (96 : ℤ) ∣ x ^ 2 := by
    refine ⟨-(γ₃ 0 1), ?_⟩
    have : ((x ^ 2 : ℤ) : ℝ) = ((96 * -(γ₃ 0 1) : ℤ) : ℝ) := by
      push_cast
      rw [hx, l01]
      have hd2 : d ^ 2 = 1 := by rw [hda, ha2]
      linear_combination (96 * b ^ 2 * 96) * hd2
    exact_mod_cast this
  obtain ⟨i, hi⟩ := dvd24 x hx2
  have hbd : b * d = i / 4 := by
    have : (x : ℝ) = 24 * i := by rw [hi]; push_cast; ring
    rw [hx] at this
    field_simp
    linarith
  have ha1 : a = 1 ∨ a = -1 := by
    have : (a - 1) * (a + 1) = 0 := by linear_combination ha2
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases ha1 with h1' | h1'
  · refine ⟨i, Or.inl (Subtype.ext ?_)⟩
    rw [hH']
    have hb' : b = i / 4 := by rw [hda, h1', mul_one] at hbd; exact hbd
    ext p q
    fin_cases p <;> fin_cases q <;> simp [TT, hb'] <;> linarith
  · refine ⟨i, Or.inr (Subtype.ext ?_)⟩
    rw [hH', coe_neg]
    have hb' : b = -(i / 4) := by rw [hda, h1'] at hbd; linarith
    ext p q
    fin_cases p <;> fin_cases q <;> simp [TT, hb'] <;> linarith

theorem normalizer_K0_iff (s : SL(2, ℝ)) :
    s ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) ↔ piZ s ∈ NH := by
  have e : (Subgroup.normalizer ((K0.map piZ : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))).comap piZ =
      Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
    rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
      comap_image_K0]
  rw [← e, Subgroup.mem_comap, image_K0]

theorem nAut_eq {s s' : SL(2, ℝ)} (hs : piZ s ∈ NH) (hs' : piZ s' ∈ NH) (hK : s⁻¹ * s' ∈ K0) :
    Analytic.normalizerAut (⟨piZ s, hs⟩ : NH) = Analytic.normalizerAut (⟨piZ s', hs'⟩ : NH) := by
  rw [Analytic.normalizerAut_eq_iff, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  change (piZ s)⁻¹ * piZ s' ∈ Analytic.projectiveGroup H
  rw [← map_inv, ← map_mul, ← image_K0]
  exact Subgroup.mem_map_of_mem _ hK

/-- **`hstab` at `∞`: modular automorphisms fixing `∞` are powers of `tAut`.** -/
theorem hstab : ∀ v : Analytic.Aut H, Analytic.IsModular v → v x0 = x0 →
    v ∈ Subgroup.zpowers tAut := by
  rintro v ⟨g, rfl⟩ hx
  change Subgroup.compactifiedQuotientConj _
    (Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z 1)) =
      Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z 1) at hx
  rw [Subgroup.compactifiedQuotientConj_ofCusp] at hx
  unfold Subgroup.cuspOrbitOfSL2Z at hx
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk] at hx
  have hx2 := Subgroup.CompactifiedQuotient.ofCusp.inj hx
  rw [Subgroup.cuspOrbitMk_eq_iff, MulAction.mem_orbit_iff] at hx2
  obtain ⟨γ, hγ⟩ := hx2
  have hγ' : (γ : PSL(2, ℝ)) • (sl2zToPSL2R 1 • (∞ : OnePoint ℝ)) =
      (g : PSL(2, ℝ)) • (sl2zToPSL2R 1 • (∞ : OnePoint ℝ)) := hγ
  simp only [map_one, one_smul] at hγ'
  obtain ⟨ĝ, hĝ⟩ := QuotientGroup.mk_surjective (g : PSL(2, ℝ))
  have hγP : (γ : PSL(2, ℝ)) ∈ K0.map piZ := by rw [image_K0]; exact γ.2
  obtain ⟨γh, hγhK, hγh⟩ := Subgroup.mem_map.mp hγP
  have hĝN : ĝ ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
    rw [normalizer_K0_iff]
    change (QuotientGroup.mk ĝ : PSL(2, ℝ)) ∈ NH
    rw [hĝ]; exact g.2
  set ĥ := γh⁻¹ * ĝ with hĥ
  have hĥN : ĥ ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.le_normalizer hγhK)) hĝN
  have hpĥ : piZ ĥ = (γ : PSL(2, ℝ))⁻¹ * g := by
    rw [hĥ, map_mul, map_inv, hγh]
    change _ * (QuotientGroup.mk ĝ : PSL(2, ℝ)) = _
    rw [hĝ]
  have hfixP : (piZ ĥ : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞ := by
    rw [hpĥ, mul_smul, ← hγ', inv_smul_smul]
  have h10 := (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff ĥ).mp hfixP
  obtain ⟨j, hj⟩ := fix_inf ĥ hĥN h10
  have hgĥ : Analytic.normalizerAut g =
      Analytic.normalizerAut (⟨piZ ĥ, (normalizer_K0_iff ĥ).mp hĥN⟩ : NH) := by
    have e : g = (⟨piZ ĝ, (normalizer_K0_iff ĝ).mp hĝN⟩ : NH) := by
      apply Subtype.ext
      change (g : PSL(2, ℝ)) = QuotientGroup.mk ĝ
      rw [hĝ]
    rw [e]
    apply nAut_eq
    rw [hĥ, ← mul_assoc]
    have hinv : ĝ⁻¹ ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := Subgroup.inv_mem _ hĝN
    have := (Subgroup.mem_normalizer_iff.mp hinv γh⁻¹).mp (K0.inv_mem hγhK)
    rwa [inv_inv] at this
  set r := (j % 4).toNat with hrdef
  have hr : 0 ≤ j % 4 := Int.emod_nonneg _ (by norm_num)
  have hj' : TT j = S 4 ^ r * TT (4 * (j / 4)) := by
    have hd : j % 4 + 4 * (j / 4) = j := by omega
    rw [← TT_nat, TT_mul, hrdef, Int.toNat_of_nonneg hr, hd]
  have hMN : TT j ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
    rw [hj']
    refine Subgroup.mul_mem _ (Subgroup.pow_mem _ ?_ _) (Subgroup.le_normalizer (TT4_mem _))
    rw [normalizer_K0_iff]; exact gT.2
  have h2 : Analytic.normalizerAut (⟨piZ ĥ, (normalizer_K0_iff ĥ).mp hĥN⟩ : NH) =
      Analytic.normalizerAut (⟨piZ (TT j), (normalizer_K0_iff _).mp hMN⟩ : NH) := by
    apply nAut_eq
    rcases hj with hj | hj
    · rw [hj, inv_mul_cancel]; exact K0.one_mem
    · have hm : (-TT j)⁻¹ * TT j = -1 := by
        have hi : (-TT j)⁻¹ = -(TT j)⁻¹ :=
          inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
        rw [hi, neg_mul, inv_mul_cancel]
      rw [hj, hm]
      exact neg_one_mem_gammaDeltaReal 96 _ neg_one_mem_Da
  have h3 : Analytic.normalizerAut (⟨piZ (TT j), (normalizer_K0_iff _).mp hMN⟩ : NH) = tAut ^ r := by
    rw [X96T.tAut, ← L36.normalizerAut_pow]
    have e : gT ^ r = (⟨piZ (S 4 ^ r), by rw [map_pow]; exact Subgroup.pow_mem _ gT.2 _⟩ : NH) :=
      Subtype.ext (by change (piZ (S 4)) ^ r = piZ (S 4 ^ r); rw [map_pow])
    rw [e]
    apply nAut_eq
    rw [hj', _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact K0.inv_mem (TT4_mem _)
  rw [hgĥ, h2, h3]
  exact Subgroup.npow_mem_zpowers tAut r

end
end Paper60.OpusBases.X96Inf
