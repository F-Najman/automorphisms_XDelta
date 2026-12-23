import Paper60.NearHurwitzWork.Level32
import Paper60.NearHurwitzWork.L128Eight

/-! # The half-translation, Fricke involution and the cusp at 1/4

We use the real normalizer of the subgroup of Table 1 at index 10.
As at level 128, conjugating by a translation shifts the diagonal
entries by multiples of 16. Here the translation is by 1/2.
-/

namespace Paper60.Row32

open NearHurwitzWork.L32

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup NormalizerLean
open scoped MatrixGroups OnePoint

set_option maxHeartbeats 800000

noncomputable section

abbrev K0 : Subgroup SL(2, ℝ) := gammaDeltaReal 32 D32

/-- An integral matrix of determinant one with the congruences of `Γ_Δ(32)` lies in `K0`. -/
theorem mem_K0_of (g : SL(2, ℝ)) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; c, d])
    (hc : ((c : ℤ) : ZMod 32) = 0) (hd : ((d : ℤ) : ZMod 32) ∈ S32) : g ∈ K0 := by
  let h' : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact hdet⟩
  have h'10 : h' 1 0 = c := rfl
  have h'11 : h' 1 1 = d := rfl
  refine Subgroup.mem_map.mpr ⟨h', (mem_H_iff h').mpr ⟨by rw [h'10]; exact hc,
    by rw [h'11]; exact hd⟩, ?_⟩
  apply Subtype.ext
  rw [hg]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Conjugation by `t^{±1}` preserves `Γ_Δ(32)`. -/
theorem conj_mem {γ : SL(2, ℝ)} (hγ : γ ∈ K0) :
    S 2 * γ * (S 2)⁻¹ ∈ K0 ∧ (S 2)⁻¹ * γ * S 2 ∈ K0 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hγ
  obtain ⟨h0, h1⟩ := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 32) hdetZ
  push_cast at hdet
  have had : ((h 0 0 : ℤ) : ZMod 32) * ((h 1 1 : ℤ) : ZMod 32) = 1 := by
    linear_combination hdet + ((h 0 1 : ℤ) : ZMod 32) * h0
  have check : ∀ d ∈ S32, ∀ a : ZMod 32, a * d = 1 →
      16 * (d - a) = 0 ∧ ∀ x : ZMod 32, d - 16 * x ∈ S32 ∧ d + 16 * x ∈ S32 := by
    decide +kernel
  obtain ⟨hae, hres⟩ := check _ h1 _ had
  obtain ⟨c₀, hc₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mp h0
  have hae' : ((16 * (h 1 1 - h 0 0) : ℤ) : ZMod 32) = 0 := by push_cast; exact hae
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mp hae'
  have hd : h 1 1 = h 0 0 + 2 * k := by push_cast at hk; omega
  push_cast at hc₀
  obtain ⟨e2, e4⟩ := hres ((c₀ : ℤ) : ZMod 32)
  constructor
  · refine mem_K0_of _ (h 0 0 + 16 * c₀) (h 0 1 + k - 8 * c₀) (32 * c₀) (h 1 1 - 16 * c₀)
      ?_ ?_ ?_ ?_
    · linear_combination hdetZ + h 0 1 * hc₀ + 16 * c₀ * hd
    · rw [coe_mul, coe_mul, NearHurwitzWork.L128.coe_map, coe_S, coe_S_inv,
        hc₀, hd, mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · push_cast
      rw [show (32 : ZMod 32) = 0 by decide]
      ring
    · push_cast
      exact e2
  · refine mem_K0_of _ (h 0 0 - 16 * c₀) (h 0 1 - k - 8 * c₀) (32 * c₀) (h 1 1 + 16 * c₀)
      ?_ ?_ ?_ ?_
    · linear_combination hdetZ + h 0 1 * hc₀ - 16 * c₀ * hd
    · rw [coe_mul, coe_mul, NearHurwitzWork.L128.coe_map, coe_S, coe_S_inv,
        hc₀, hd, mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · push_cast
      rw [show (32 : ZMod 32) = 0 by decide]
      ring
    · push_cast
      exact e4

theorem S2_mem_normalizer : S 2 ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ (conj_mem hh).1, fun hh ↦ ?_⟩
  have := (conj_mem hh).2
  simpa [mul_assoc] using this

/-! ### Passing to `PSL₂(ℝ)` -/

abbrev piZ : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

theorem ker_piZ_le : piZ.ker ≤ K0 := by
  rw [QuotientGroup.ker_mk']
  intro g hg
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
  · exact K0.one_mem
  · exact neg_one_mem_gammaDeltaReal 32 D32 neg_one_mem_D32

theorem image_K0 : K0.map piZ = Analytic.projectiveGroup H := by
  change (gammaDeltaReal 32 D32).map piZ = _
  rw [gammaDeltaReal, Subgroup.map_map]
  rfl

theorem comap_image_K0 : (K0.map piZ).comap piZ = K0 :=
  Subgroup.comap_map_eq_self ker_piZ_le

/-- The normalizer of `Γ_Δ(32)` in `SL₂(ℝ)`. -/
abbrev NK : Subgroup SL(2, ℝ) := Subgroup.normalizer (K0 : Set SL(2, ℝ))

theorem piZ_mem {g : SL(2, ℝ)} (hg : g ∈ NK) : piZ g ∈
    Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) := by
  rw [← image_K0]
  change g ∈
    (Subgroup.normalizer ((K0.map piZ : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))).comap piZ
  rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    comap_image_K0]
  exact hg

/-- The modular automorphism induced by a normalizing real matrix. -/
def psi : NK →* Analytic.Aut H where
  toFun g := Analytic.normalizerAut ⟨piZ g, piZ_mem g.2⟩
  map_one' := by
    rw [← L36.normalizerAut_one]
    congr 1
  map_mul' a b := by
    rw [← L36.normalizerAut_mul]
    congr 1

theorem psi_apply (g : NK) : psi g = Analytic.normalizerAut ⟨piZ g, piZ_mem g.2⟩ := rfl

theorem psi_isModular (g : NK) : Analytic.IsModular (psi g) :=
  Analytic.normalizerAut_isModular _

theorem psi_eq_one_iff (g : NK) : psi g = 1 ↔ (g : SL(2, ℝ)) ∈ K0 := by
  rw [psi_apply, ← L36.normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, ← comap_image_K0, image_K0]
  rw [Subgroup.mem_comap]

theorem psi_eq_iff (a b : NK) :
    psi a = psi b ↔ ((a : SL(2, ℝ))⁻¹ * (b : SL(2, ℝ))) ∈ K0 := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, psi_eq_one_iff]
  rfl

/-- Elements of `Γ_Δ(32)` have integral entries with the defining congruences. -/
theorem entries_of_mem {g : SL(2, ℝ)} (hg : g ∈ K0) :
    ∃ h : SL(2, ℤ), (∀ i j, (g : Matrix (Fin 2) (Fin 2) ℝ) i j = ((h i j : ℤ) : ℝ)) ∧
      (32 : ℤ) ∣ h 1 0 ∧ ((h 1 1 : ℤ) : ZMod 32) ∈ S32 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨h0, h1⟩ := (mem_H_iff h).mp hh
  exact ⟨h, fun i j ↦ by simp, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mp h0, h1⟩

/-- A matrix and its inverse normalize the group if conjugation by each
preserves the bottom-row congruences. -/
private theorem mem_NK_of {g : SL(2, ℝ)}
    (h : ∀ γ ∈ K0, g * γ * g⁻¹ ∈ K0 ∧ g⁻¹ * γ * g ∈ K0) : g ∈ NK := by
  rw [Subgroup.mem_normalizer_iff]
  intro γ
  refine ⟨fun hγ ↦ (h _ hγ).1, fun hγ ↦ ?_⟩
  simpa [mul_assoc] using (h _ hγ).2

def W : SL(2, ℝ) :=
  ⟨(Real.sqrt 32)⁻¹ • !![0, -1; 32, 0], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

theorem coe_W : (W : Matrix (Fin 2) (Fin 2) ℝ) =
    (Real.sqrt 32)⁻¹ • !![0, -1; 32, 0] := rfl

theorem coe_W_inv : ((W⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    (Real.sqrt 32)⁻¹ • !![0, 1; -32, 0] := by
  rw [NormalizerLean.coe_inv_of_coe_eq_smul coe_W, neg_neg]

def C : SL(2, ℝ) := ⟨!![5, -1;16, -3], by norm_num [det_fin_two]⟩

theorem coe_C : (C : Matrix (Fin 2) (Fin 2) ℝ) = !![5, -1;16, -3] := rfl

theorem coe_C_inv : ((C⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![-3, 1;-16, 5] := by
  rw [coe_inv, coe_C, adjugate_fin_two_of, neg_neg]

private theorem entries (γ : SL(2, ℝ)) (hγ : γ ∈ K0) :
    ∃ a b k d : ℤ, (γ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(a : ℝ), b; 32 * (k : ℝ), d] ∧ a * d - b * (32 * k) = 1 ∧
      (d : ZMod 32) ∈ S32 ∧ (a : ZMod 32) = (d : ZMod 32) := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hγ
  obtain ⟨h0, h1⟩ := (mem_H_iff h).mp hh
  have hd := h.det_coe
  rw [det_fin_two] at hd
  have ha := congrArg (Int.cast : ℤ → ZMod 32) hd
  push_cast at ha
  rw [h0, mul_zero, sub_zero] at ha
  have test : ∀ d ∈ S32, ∀ a : ZMod 32, a * d = 1 → a = d := by decide +kernel
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mp h0
  push_cast at hk
  refine ⟨h 0 0, h 0 1, k, h 1 1, ?_, by rwa [← hk], h1, test _ h1 _ ha⟩
  rw [NearHurwitzWork.L128.coe_map, hk]
  push_cast
  rfl

theorem W_mem : W ∈ NK := by
  apply mem_NK_of
  intro γ hγ
  obtain ⟨a, b, k, d, hg, hd, hd', ha⟩ := entries γ hγ
  constructor <;> refine mem_K0_of _ d (-k) (-32 * b) a (by linear_combination hd) ?_
    (by push_cast; rw [show (32 : ZMod 32) = 0 by decide]; ring) (ha ▸ hd')
  all_goals
    rw [coe_mul, coe_mul, coe_W, coe_W_inv, hg]
    refine NormalizerLean.smul_mul_mul_smul_eq (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32))
      (by norm_num) ?_
    rw [mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem C_mem : C ∈ NK := by
  apply mem_NK_of
  intro γ hγ
  obtain ⟨a, b, k, d, hg, hd, hd', ha⟩ := entries γ hγ
  have hres : ∀ x ∈ S32, ∀ y : ZMod 32, x + 16 * y ∈ S32 := by decide +kernel
  have h32 : (32 : ZMod 32) = 0 := by decide
  constructor
  · refine mem_K0_of _ (-15 * a + 96 * k - 80 * b + 16 * d) (5 * a - 32 * k + 25 * b - 5 * d)
      (-48 * a + 288 * k - 256 * b + 48 * d) (16 * a - 96 * k + 80 * b - 15 * d)
      (by linear_combination hd) ?_ ?_ ?_
    · rw [coe_mul, coe_mul, coe_C, coe_C_inv, hg, mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · push_cast
      rw [ha]
      linear_combination (9 * (k : ZMod 32) - 8 * b) * h32
    · push_cast
      rw [ha]
      convert hres _ hd' (5 * b - 6 * k) using 1
      ring
  · refine mem_K0_of _ (-15 * a + 160 * k - 48 * b + 16 * d) (3 * a - 32 * k + 9 * b - 3 * d)
      (-80 * a + 800 * k - 256 * b + 80 * d) (16 * a - 160 * k + 48 * b - 15 * d)
      (by linear_combination hd) ?_ ?_ ?_
    · rw [coe_mul, coe_mul, coe_C, coe_C_inv, hg, mul_fin_two, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · push_cast
      rw [ha]
      linear_combination (25 * (k : ZMod 32) - 8 * b) * h32
    · push_cast
      rw [ha]
      convert hres _ hd' (3 * b - 10 * k) using 1
      ring

def wN : NK := ⟨W, W_mem⟩
def tN : NK := ⟨S 2, S2_mem_normalizer⟩
def cN : NK := ⟨C, C_mem⟩
def rN : NK := wN * tN

def w := psi wN
def r := psi rN
def c := psi cN

/-- The order-four element is represented by a conjugate of translation by -1. -/
theorem c_fixed : ∃ x : X32, c x = x := by
  let g : SL(2, ℤ) := ⟨!![1, 0; 4, 1], by norm_num [det_fin_two]⟩
  let m := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g
  let T : SL(2, ℝ) := ⟨!![1, -1;0, 1], by norm_num [det_fin_two]⟩
  have h : C * m = m * T := by
    apply Subtype.ext
    have hm : (m : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 4, 1] := by
      unfold m
      rw [NearHurwitzWork.L128.coe_map]
      norm_num [g]
    rw [coe_mul, coe_mul, hm, coe_C]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, mul_fin_two]
  refine ⟨Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z g), ?_⟩
  change Subgroup.compactifiedQuotientConj _
    (Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z g)) = _
  rw [Subgroup.compactifiedQuotientConj_ofCusp]
  unfold Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  change piZ C • (piZ m • (OnePoint.infty : OnePoint ℝ)) = piZ m • OnePoint.infty
  rw [← mul_smul, ← map_mul, h, map_mul, mul_smul]
  exact congrArg (fun x : OnePoint ℝ => piZ m • x)
    ((Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff T).mpr rfl)

end

end Paper60.Row32
