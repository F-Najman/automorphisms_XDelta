import Paper60.OpusFour.TripleCovers
import Paper60.ClaudeWork.DescentCorollaries
import Paper60.NormalizerOrder
import NormalizerDelta.StarNorm
import NormalizerDelta.HDeltaCases
import NormalizerLean.T1General

/-! # Table 1, row 27: the modular automorphisms of `X_Δ(54)`

* `normalizer_le`: the normalizer of `Γ_Δ(54)` in `PSL₂(ℝ)` normalizes `Γ₀(54)`. It lies in
  `M_Δ = D⁻¹ Γ₀(n_Δ)⁺ D` (`normG_GammaDeltaR_le_MDelta'`), and `h_Δ = h(54) = 3` because
  `3⁴ ∤ 54` (`hDelta_eq_hPart_iff'`), so its elements have Newman's form and normalize `Γ₀(54)`
  (`newmanForm_mem_normalizer'`). Hence every modular automorphism of `X_Δ(54)` lies over
  `X₀(54)` and normalizes the deck group (`modular_mem_norm`).
* `T = (1 1/3; 0 1)` and `U = (1 0; 18 1)` normalize `Γ_Δ(54)`; their automorphisms `tA`, `uA`
  have order dividing `3`, and they do not commute: `U⁻¹T⁻¹UT = (−5 −2; 108 43)` has lower right
  entry `43 ∉ Δ = {±1, ±17, ±19} mod 54` (`tA_uA`). -/

namespace Paper60.OpusBases.T1R27

open TauCeti Analytic Matrix
open Paper60.NearHurwitzWork.L54 (D54 S54 neg_one_mem_D54 mem_D54_iff)
open Paper60.ClaudeWork
open Paper60.SectionEight
open scoped MatrixGroups

noncomputable section

/-- The automorphism group of `X_Δ(54)`. -/
abbrev G54 := Analytic.Aut (gammaDelta 54 D54)

theorem h54 : D54 ≤ (⊤ : Subgroup (ZMod 54)ˣ) := le_top

theorem hDelta54 : NormalizerLean.hDelta 54 D54 = NormalizerLean.hPart 54 := by
  rw [NormalizerLean.hDelta_eq_hPart_iff']
  rintro (⟨p, hp, h5, hp2, -⟩ | ⟨h81, -⟩ | ⟨h256, -⟩)
  · have hle : p ^ 2 ≤ 54 := Nat.le_of_dvd (by norm_num) hp2
    have : p ≤ 7 := by nlinarith
    interval_cases p <;> norm_num at hp2
  · norm_num at h81
  · norm_num at h256

/-- **The normalizer of `Γ_Δ(54)` normalizes `Γ₀(54)`.** -/
theorem normalizer_le :
    Subgroup.normalizer (projectiveGroup (gammaDelta 54 D54) : Set PSL(2, ℝ)) ≤
      Subgroup.normalizer (projectiveGroup (gammaDelta 54 ⊤) : Set PSL(2, ℝ)) := by
  intro g hg
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℝ)) g
  have hs := DescentCorollaries.mem_normalizer_of_proj_mem 54 D54 neg_one_mem_D54 s hg
  rw [gammaDeltaReal_eq_normalizerLean] at hs
  have hM := NormalizerLean.normG_GammaDeltaR_le_MDelta' 54 D54 hs
  rw [NormalizerLean.mem_MDelta_iff, hDelta54] at hM
  have h0 : s ∈ NormalizerLean.Norm0 54 :=
    NormalizerLean.newmanForm_mem_normalizer' ((NormalizerLean.isNewmanFormH_hPart_iff' 54 s).mp hM)
  apply DescentCorollaries.proj_mem_normalizer
  have hR : gammaDeltaReal 54 ⊤ = NormalizerLean.Gamma0R 54 := by
    rw [gammaDeltaReal, DescentCorollaries.gammaDelta_top']
    rfl
  rwa [hR]

/-- **Every modular automorphism normalizes the deck group.** -/
theorem modular_mem_norm (u : G54) (hu : IsModular u) : u ∈ DiamondDeck.norm h54 := by
  obtain ⟨g, rfl⟩ := hu
  exact DiamondDeck.mem_norm_of_descends h54 _ _
    (DescentCorollaries.normalizerAut_descends h54 g (normalizer_le g.2))

/-! ### Two non-commuting modular automorphisms of order three -/

theorem three_dvd_sub {a b c d : ℤ} (h : a * d - b * (54 * c) = 1) : (3 : ℤ) ∣ d - a := by
  have h3 : ((a * d - b * (54 * c) : ℤ) : ZMod 3) = 1 := by rw [h]; simp
  push_cast at h3
  have key : ∀ x y z w : ZMod 3, x * y - z * (54 * w) = 1 → y - x = 0 := by decide
  have := key _ _ _ _ h3
  rw [← Int.cast_sub] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this

theorem exists_unit {e : ℤ} (he : ((e : ℤ) : ZMod 54) ∈ S54) :
    ∃ v ∈ D54, (v : ZMod 54) = (e : ZMod 54) := by
  have key : ∀ x ∈ S54, ∃ y : ZMod 54, x * y = 1 := by decide
  obtain ⟨y, hy⟩ := key _ he
  exact ⟨⟨e, y, hy, by rw [mul_comm]; exact hy⟩, mem_D54_iff.mpr he, rfl⟩

theorem S54_add {d e : ℤ} (hd : ((d : ℤ) : ZMod 54) ∈ S54) :
    ((d + 18 * e : ℤ) : ZMod 54) ∈ S54 := by
  have key : ∀ x ∈ S54, ∀ y : ZMod 54, x + 18 * y ∈ S54 := by decide
  push_cast
  exact key _ hd _

/-- `T = (1 1/3; 0 1)`. -/
def Tm : SL(2, ℝ) := ⟨!![1, 1 / 3; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- `U = (1 0; 18 1)`. -/
def Um : SL(2, ℝ) := ⟨!![1, 0; 18, 1], by simp [Matrix.det_fin_two_of]⟩

theorem coe_Tm : (Tm : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1 / 3; 0, 1] := rfl
theorem coe_Um : (Um : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 18, 1] := rfl

theorem coe_Tm_inv : ((Tm⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, -(1 / 3); 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, coe_Tm, Matrix.adjugate_fin_two_of, neg_zero]

theorem coe_Um_inv : ((Um⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; -18, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, coe_Um, Matrix.adjugate_fin_two_of, neg_zero]

/-- Conjugation of an element of `Γ_Δ(54)` into `Γ_Δ(54)`, given the integer entries of the
conjugate in terms of those of the element. -/
theorem conj_mem_of {g γ : SL(2, ℝ)} (hγ : γ ∈ NormalizerLean.GammaDeltaR 54 D54)
    (hg : ∀ a b c d m : ℤ, a * d - b * (54 * c) = 1 → d - a = 3 * m →
      (γ : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; 54 * c, d] →
      ∃ a' b' c' e : ℤ, a' * (d + 18 * e) - b' * (54 * c') = 1 ∧
        ((g * γ * g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          !![(a' : ℝ), b'; 54 * c', ((d + 18 * e : ℤ) : ℝ)]) :
    g * γ * g⁻¹ ∈ NormalizerLean.GammaDeltaR 54 D54 := by
  obtain ⟨a, b, c, d, u, hu, hud, hdet, hγm, -⟩ := NormalizerLean.exists_entries_of_mem_GammaDeltaR hγ
  have hdet' : a * d - b * (54 * c) = 1 := by exact_mod_cast hdet
  obtain ⟨m, hm⟩ := three_dvd_sub hdet'
  have hγm' : (γ : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; 54 * c, d] := by
    rw [hγm]; push_cast; rfl
  obtain ⟨a', b', c', e, hdet'', hmat⟩ := hg a b c d m hdet' hm hγm'
  have hd : ((d : ℤ) : ZMod 54) ∈ S54 := by rw [← hud]; exact mem_D54_iff.mp hu
  obtain ⟨v, hv, hvd⟩ := exists_unit (S54_add (e := e) hd)
  refine NormalizerLean.mem_GammaDeltaR_of_entries (a := a') (b := b') (c := c')
    (d := d + 18 * e) (by exact_mod_cast hdet'') ?_ hv hvd
  rw [hmat]
  push_cast
  rfl

set_option maxHeartbeats 400000 in
theorem Tm_mem : Tm ∈ NormalizerLean.NormG (NormalizerLean.GammaDeltaR 54 D54) := by
  apply NormalizerLean.mem_normG_of_conj
  · intro γ hγ
    refine conj_mem_of hγ fun a b c d m hdet hm hγm ↦
      ⟨a + 18 * c, b + m - 6 * c, c, -c, by linear_combination hdet + 18 * c * hm, ?_⟩
    have hmR : (d : ℝ) - a = 3 * m := by exact_mod_cast hm
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hγm, coe_Tm,
      coe_Tm_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (1 / 3 : ℝ) * hmR
  · intro γ hγ
    refine conj_mem_of hγ fun a b c d m hdet hm hγm ↦
      ⟨a - 18 * c, b - m - 6 * c, c, c, by linear_combination hdet - 18 * c * hm, ?_⟩
    have hmR : (d : ℝ) - a = 3 * m := by exact_mod_cast hm
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hγm, inv_inv,
      coe_Tm, coe_Tm_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (-1 / 3 : ℝ) * hmR

set_option maxHeartbeats 400000 in
theorem Um_mem : Um ∈ NormalizerLean.NormG (NormalizerLean.GammaDeltaR 54 D54) := by
  apply NormalizerLean.mem_normG_of_conj
  · intro γ hγ
    refine conj_mem_of hγ fun a b c d m hdet hm hγm ↦
      ⟨a - 18 * b, b, c - 6 * b - m, b, by linear_combination hdet - 18 * b * hm, ?_⟩
    have hmR : (d : ℝ) - a = 3 * m := by exact_mod_cast hm
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hγm, coe_Um,
      coe_Um_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (-18 : ℝ) * hmR
  · intro γ hγ
    refine conj_mem_of hγ fun a b c d m hdet hm hγm ↦
      ⟨a + 18 * b, b, c - 6 * b + m, -b, by linear_combination hdet + 18 * b * hm, ?_⟩
    have hmR : (d : ℝ) - a = 3 * m := by exact_mod_cast hm
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hγm, inv_inv,
      coe_Um, coe_Um_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (18 : ℝ) * hmR

/-- The real normalizer of the projective image of `Γ_Δ(54)`. -/
abbrev NP := Subgroup.normalizer (projectiveGroup (gammaDelta 54 D54) : Set PSL(2, ℝ))

theorem mem_NP {g : SL(2, ℝ)} (hg : g ∈ NormalizerLean.NormG (NormalizerLean.GammaDeltaR 54 D54)) :
    DescentCorollaries.projSL g ∈ NP := by
  apply DescentCorollaries.proj_mem_normalizer
  rw [gammaDeltaReal_eq_normalizerLean]
  exact hg

theorem proj_mem_iff (X : SL(2, ℝ)) :
    DescentCorollaries.projSL X ∈ projectiveGroup (gammaDelta 54 D54) ↔
      X ∈ NormalizerLean.GammaDeltaR 54 D54 := by
  rw [← DescentCorollaries.map_gammaDeltaReal, ← Subgroup.mem_comap,
    DescentCorollaries.comap_map_gammaDeltaReal 54 D54 neg_one_mem_D54,
    gammaDeltaReal_eq_normalizerLean]

theorem normalizerAut_mul' (a b : NP) :
    normalizerAut (H := gammaDelta 54 D54) (a * b) =
      normalizerAut (H := gammaDelta 54 D54) a * normalizerAut (H := gammaDelta 54 D54) b := by
  apply Diffeomorph.ext
  intro x
  have ha := Subgroup.conjAct_pointwise_smul_eq_self a.2
  have hb := Subgroup.conjAct_pointwise_smul_eq_self b.2
  have hab := Subgroup.conjAct_pointwise_smul_eq_self (a * b).2
  change Subgroup.compactifiedQuotientConj hab x =
    Subgroup.compactifiedQuotientConj ha (Subgroup.compactifiedQuotientConj hb x)
  rw [← Subgroup.compactifiedQuotientConj_comp hb ha]
  rfl

theorem normalizerAut_one' : normalizerAut (H := gammaDelta 54 D54) (1 : NP) = 1 := by
  apply Diffeomorph.ext
  intro x
  have hD := Subgroup.conjAct_pointwise_smul_eq_self (1 : NP).property
  change Subgroup.compactifiedQuotientConj hD x = x
  rw [Subgroup.compactifiedQuotientConj_of_mem (projectiveGroup (gammaDelta 54 D54)).one_mem hD]
  rfl

theorem normalizerAut_eq_one_of {a : NP} (h : (a : PSL(2, ℝ)) ∈ projectiveGroup (gammaDelta 54 D54)) :
    normalizerAut (H := gammaDelta 54 D54) a = 1 := by
  rw [← normalizerAut_one', normalizerAut_eq_iff, QuotientGroup.eq]
  change ((a : PSL(2, ℝ)))⁻¹ * 1 ∈ projectiveGroup (gammaDelta 54 D54)
  rw [mul_one]
  exact inv_mem h

def tN : NP := ⟨DescentCorollaries.projSL Tm, mem_NP Tm_mem⟩
def uN : NP := ⟨DescentCorollaries.projSL Um, mem_NP Um_mem⟩

/-- The modular automorphism induced by `T`. -/
def tA : G54 := normalizerAut tN

/-- The modular automorphism induced by `U`. -/
def uA : G54 := normalizerAut uN

theorem tA_modular : IsModular tA := normalizerAut_isModular _
theorem uA_modular : IsModular uA := normalizerAut_isModular _

theorem pow_three_eq (a : NP) :
    normalizerAut (H := gammaDelta 54 D54) a ^ 3 = normalizerAut (H := gammaDelta 54 D54) (a ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul, normalizerAut_mul']

theorem tA_cube : tA ^ 3 = 1 := by
  rw [tA, pow_three_eq]
  apply normalizerAut_eq_one_of
  change DescentCorollaries.projSL Tm ^ 3 ∈ _
  rw [← map_pow, proj_mem_iff]
  refine NormalizerLean.mem_GammaDeltaR_of_entries (a := 1) (b := 1) (c := 0) (d := 1)
    (by norm_num) ?_ (one_mem D54) (by simp)
  simp only [pow_succ, pow_zero, one_mul, Matrix.SpecialLinearGroup.coe_mul, coe_Tm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

theorem uA_cube : uA ^ 3 = 1 := by
  rw [uA, pow_three_eq]
  apply normalizerAut_eq_one_of
  change DescentCorollaries.projSL Um ^ 3 ∈ _
  rw [← map_pow, proj_mem_iff]
  refine NormalizerLean.mem_GammaDeltaR_of_entries (a := 1) (b := 0) (c := 1) (d := 1)
    (by norm_num) ?_ (one_mem D54) (by simp)
  simp only [pow_succ, pow_zero, one_mul, Matrix.SpecialLinearGroup.coe_mul, coe_Um]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- **`tA` and `uA` do not commute.** -/
theorem tA_uA : tA * uA ≠ uA * tA := by
  intro h
  rw [tA, uA, ← normalizerAut_mul', ← normalizerAut_mul', normalizerAut_eq_iff,
    QuotientGroup.eq] at h
  change ((tN * uN : NP) : PSL(2, ℝ))⁻¹ * ((uN * tN : NP) : PSL(2, ℝ)) ∈
    projectiveGroup (gammaDelta 54 D54) at h
  have e : ((tN * uN : NP) : PSL(2, ℝ))⁻¹ * ((uN * tN : NP) : PSL(2, ℝ)) =
      DescentCorollaries.projSL (Um⁻¹ * Tm⁻¹ * Um * Tm) := by
    simp only [Subgroup.coe_mul, tN, uN, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc]
  rw [e, proj_mem_iff] at h
  have hX : ((Um⁻¹ * Tm⁻¹ * Um * Tm : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((-5 : ℤ) : ℝ), ((-2 : ℤ) : ℝ); ((108 : ℤ) : ℝ), ((43 : ℤ) : ℝ)] := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, coe_Um_inv, coe_Tm_inv, coe_Um, coe_Tm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨u, hu, hud⟩ := NormalizerLean.exists_mem_of_mem_GammaDeltaR hX h
  have hmem := mem_D54_iff.mp hu
  rw [hud] at hmem
  revert hmem
  decide

end

end Paper60.OpusBases.T1R27
