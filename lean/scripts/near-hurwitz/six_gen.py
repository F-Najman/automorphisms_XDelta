import sys
TEMPLATE = r'''import Paper60.NearHurwitzWork.L{N}Genus
import Paper60.AutomorphismLiftingWork.L36Six
import Paper60.Congruence
import NormalizerLean.AtkinLehner

/-! # An order-six modular automorphism of `X_Δ({N})` with a fixed point in `ℍ`

`M = (1/√{N}) ({H3} -1; {N} 0) ∈ SL₂(ℝ)` is the conjugate, by `z ↦ z/{H}`, of the order-six
elliptic element `(1/√3) (3 -1; 3 0)` of `Γ₀(3)+`.  For `γ = (a b; {N}c₀ d) ∈ Γ_Δ({N})` write
`a - d = {H} e` (`ad ≡ 1 mod {N}` and `Δ ⊆ {d : d² ≡ 1 mod {H}}`).  Then

* `M γ M⁻¹ = (d - {H3} b, e + 3b - c₀; -{N} b, a + {H3} b)`,
* `M⁻¹ γ M = ({H3} c₀ + d, -c₀; {N} (3c₀ - b - e), a - {H3} c₀)`,

and the lower-right entries are `≡ a mod {H3}`; as `Δ` is a union of classes modulo `{H3}`, `M`
normalizes `Γ_Δ({N})`.  As `M² = (2, -1/{H}; {H3}, -1)` and `M³ = (1/√{N})({H3} -2; {N2} -{H3})`
have non-integral entries and `M⁶ = -1`, the induced automorphism has exact order six.  It fixes
the image of `τ₀ = 1/{H2} + i√3/{H6}`, the root of `{N} τ² - {H3} τ + 1 = 0` in `ℍ`. -/

namespace Paper60.NearHurwitzWork.L{N}

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup
open scoped MatrixGroups UpperHalfPlane

noncomputable section

/-! ### The real matrix -/

/-- `√{N}`. -/
def sN : ℝ := Real.sqrt {N}

theorem sN_mul_self : sN * sN = {N} := Real.mul_self_sqrt (by norm_num)

theorem sN_ne_zero : sN ≠ 0 := by
  intro h
  have := sN_mul_self
  rw [h] at this
  norm_num at this

/-- The order-six elliptic element. -/
def Mr : SL(2, ℝ) :=
  ⟨sN⁻¹ • !![{H3}, -1; {N}, 0], by
    rw [det_smul, Fintype.card_fin, det_fin_two_of, inv_pow, sq, sN_mul_self]
    norm_num⟩

theorem coe_Mr : (Mr : Matrix (Fin 2) (Fin 2) ℝ) = sN⁻¹ • !![{H3}, -1; {N}, 0] := rfl

theorem coe_Mr_inv : ((Mr⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    sN⁻¹ • !![0, 1; -{N}, {H3}] := by
  rw [NormalizerLean.coe_inv_of_coe_eq_smul coe_Mr, neg_neg]

/-! ### `Γ_Δ({N})` inside `SL₂(ℝ)` -/

abbrev K0 : Subgroup SL(2, ℝ) := gammaDeltaReal {N} D{N}

/-- An integral matrix of determinant one with the congruences of `Γ_Δ({N})` lies in `K0`. -/
theorem mem_K0_of (g : SL(2, ℝ)) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), b; c, d])
    (hc : ((c : ℤ) : ZMod {N}) = 0) (hd : ((d : ℤ) : ZMod {N}) ∈ S{N}) : g ∈ K0 := by
  let h' : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact hdet⟩
  have h'10 : h' 1 0 = c := rfl
  have h'11 : h' 1 1 = d := rfl
  refine Subgroup.mem_map.mpr ⟨h', (mem_H_iff h').mpr ⟨by rw [h'10]; exact hc,
    by rw [h'11]; exact hd⟩, ?_⟩
  apply Subtype.ext
  rw [hg]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem coe_map (h : SL(2, ℤ)) :
    ((map (Int.castRingHom ℝ) h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![((h 0 0 : ℤ) : ℝ), (h 0 1 : ℝ); (h 1 0 : ℝ), (h 1 1 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem conj_key (a b c d c₀ e : ℤ) (hc : c = {N} * c₀) (ha : a = d + {H} * e) :
    !![({H3} : ℝ), -1; {N}, 0] * !![(a : ℝ), b; c, d] * !![(0 : ℝ), 1; -{N}, {H3}] =
      ({N} : ℝ) • !![((d - {H3} * b : ℤ) : ℝ), ((e + 3 * b - c₀ : ℤ) : ℝ);
        ((-{N} * b : ℤ) : ℝ), ((a + {H3} * b : ℤ) : ℝ)] := by
  subst hc
  subst ha
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem conj_key' (a b c d c₀ e : ℤ) (hc : c = {N} * c₀) (ha : a = d + {H} * e) :
    !![(0 : ℝ), 1; -{N}, {H3}] * !![(a : ℝ), b; c, d] * !![({H3} : ℝ), -1; {N}, 0] =
      ({N} : ℝ) • !![(({H3} * c₀ + d : ℤ) : ℝ), ((-c₀ : ℤ) : ℝ);
        (({N} * (3 * c₀ - b - e) : ℤ) : ℝ), ((a - {H3} * c₀ : ℤ) : ℝ)] := by
  subst hc
  subst ha
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Conjugation by `M^{±1}` preserves `Γ_Δ({N})`. -/
theorem conj_mem {γ : SL(2, ℝ)} (hγ : γ ∈ K0) :
    Mr * γ * Mr⁻¹ ∈ K0 ∧ Mr⁻¹ * γ * Mr ∈ K0 := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hγ
  obtain ⟨h0, h1⟩ := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod {N}) hdetZ
  push_cast at hdet
  have had : ((h 0 0 : ℤ) : ZMod {N}) * ((h 1 1 : ℤ) : ZMod {N}) = 1 := by
    linear_combination hdet + ((h 0 1 : ℤ) : ZMod {N}) * h0
  have check : ∀ d ∈ S{N}, ∀ a : ZMod {N}, a * d = 1 →
      {NH} * (a - d) = 0 ∧ ∀ b : ZMod {N}, a + {H3} * b ∈ S{N} ∧ a - {H3} * b ∈ S{N} := by
    decide +kernel
  obtain ⟨hae, hres⟩ := check _ h1 _ had
  obtain ⟨c₀, hc₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ {N}).mp h0
  have hae' : (({NH} * (h 0 0 - h 1 1) : ℤ) : ZMod {N}) = 0 := by push_cast; exact hae
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ {N}).mp hae'
  have ha : h 0 0 = h 1 1 + {H} * k := by push_cast at hk; omega
  have hs := sN_mul_self
  have hN : ({N} : ℝ) ≠ 0 := by norm_num
  constructor
  · obtain ⟨e2, -⟩ := hres ((h 0 1 : ℤ) : ZMod {N})
    refine mem_K0_of _ (h 1 1 - {H3} * h 0 1) (k + 3 * h 0 1 - c₀) (-{N} * h 0 1)
      (h 0 0 + {H3} * h 0 1) ?_ ?_ ?_ ?_
    · push_cast at hc₀
      linear_combination hdetZ + h 0 1 * hc₀ - {H3} * h 0 1 * ha
    · rw [coe_mul, coe_mul, coe_Mr, coe_Mr_inv, coe_map]
      exact NormalizerLean.smul_mul_mul_smul_eq hs hN (conj_key _ _ _ _ c₀ k hc₀ ha)
    · push_cast
      rw [show ({N} : ZMod {N}) = 0 by decide]
      ring
    · push_cast
      exact e2
  · refine mem_K0_of _ ({H3} * c₀ + h 1 1) (-c₀) ({N} * (3 * c₀ - h 0 1 - k))
      (h 0 0 - {H3} * c₀) ?_ ?_ ?_ ?_
    · push_cast at hc₀
      linear_combination hdetZ + h 0 1 * hc₀ + {H3} * c₀ * ha
    · rw [coe_mul, coe_mul, coe_Mr, coe_Mr_inv, coe_map]
      exact NormalizerLean.smul_mul_mul_smul_eq hs hN (conj_key' _ _ _ _ c₀ k hc₀ ha)
    · push_cast
      rw [show ({N} : ZMod {N}) = 0 by decide]
      ring
    · obtain ⟨-, e4⟩ := hres ((c₀ : ℤ) : ZMod {N})
      push_cast
      exact e4

theorem Mr_mem_normalizer : Mr ∈ Subgroup.normalizer (K0 : Set SL(2, ℝ)) := by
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
  · exact neg_one_mem_gammaDeltaReal {N} D{N} neg_one_mem_D{N}

theorem image_K0 : K0.map piZ = Analytic.projectiveGroup H := by
  change (gammaDeltaReal {N} D{N}).map piZ = _
  rw [gammaDeltaReal, Subgroup.map_map]
  rfl

theorem comap_image_K0 : (K0.map piZ).comap piZ = K0 :=
  Subgroup.comap_map_eq_self ker_piZ_le

theorem piMr_mem : piZ Mr ∈
    Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) := by
  rw [← image_K0]
  change Mr ∈ (Subgroup.normalizer ((K0.map piZ : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))).comap piZ
  rw [Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective _),
    comap_image_K0]
  exact Mr_mem_normalizer

abbrev gE : Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  ⟨piZ Mr, piMr_mem⟩

/-- The modular automorphism induced by `M`. -/
def eAut : Analytic.Aut H := Analytic.normalizerAut gE

theorem eAut_isModular : Analytic.IsModular eAut := Analytic.normalizerAut_isModular gE

theorem eAut_pow_eq_one_iff (k : ℕ) : eAut ^ k = 1 ↔ Mr ^ k ∈ K0 := by
  rw [eAut, ← L36.normalizerAut_pow, ← L36.normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, ← comap_image_K0, image_K0]
  rw [Subgroup.mem_comap, Subgroup.coe_pow, map_pow]

/-! ### The order of `M` modulo `Γ_Δ({N})` -/

theorem int_entry {g : SL(2, ℝ)} (hg : g ∈ K0) (i j : Fin 2) :
    ∃ n : ℤ, (g : Matrix (Fin 2) (Fin 2) ℝ) i j = n := by
  obtain ⟨h, -, rfl⟩ := Subgroup.mem_map.mp hg
  exact ⟨h i j, by simp⟩

theorem coe_Mr_sq : ((Mr ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![2, -1 / {H}; {H3}, -1] := by
  rw [sq, coe_mul, coe_Mr]
  refine NormalizerLean.smul_mul_smul_eq sN_mul_self (by norm_num) ?_
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem coe_Mr_cube : ((Mr ^ 3 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    sN⁻¹ • !![{H3}, -2; {N2}, -{H3}] := by
  rw [pow_succ, coe_mul, coe_Mr_sq, coe_Mr, Matrix.mul_smul, mul_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem Mr_pow_six : Mr ^ 6 = -1 := by
  have h : Mr ^ 6 = Mr ^ 3 * Mr ^ 3 := by rw [← pow_add]
  rw [h]
  apply Subtype.ext
  rw [coe_mul, coe_Mr_cube,
    NormalizerLean.smul_mul_smul_eq sN_mul_self (by norm_num)
      (X := !![-1, 0; 0, -1]) (by
        rw [mul_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem Mr_sq_not_mem : Mr ^ 2 ∉ K0 := by
  intro h
  obtain ⟨n, hn⟩ := int_entry h 0 1
  rw [coe_Mr_sq] at hn
  simp at hn
  have : (({H} * n : ℤ) : ℝ) = -1 := by
    push_cast
    rw [← hn]
    field_simp
  have h' : {H} * n = -1 := by exact_mod_cast this
  omega

theorem Mr_cube_not_mem : Mr ^ 3 ∉ K0 := by
  intro h
  obtain ⟨n, hn⟩ := int_entry h 0 0
  rw [coe_Mr_cube] at hn
  simp at hn
  have hsq : ((n ^ 2 : ℤ) : ℝ) = 3 := by
    push_cast
    rw [← hn]
    field_simp
    rw [show sN ^ 2 = {N} by nlinarith [sN_mul_self]]
    norm_num
  have h3 : n ^ 2 = 3 := by exact_mod_cast hsq
  have h1 : -2 < n := by nlinarith
  have h2 : n < 2 := by nlinarith
  interval_cases n <;> norm_num at h3

/-- **`M` has order six modulo `Γ_Δ({N})`.** -/
theorem orderOf_eAut : orderOf eAut = 6 := by
  have h6 : eAut ^ 6 = 1 := by
    rw [eAut_pow_eq_one_iff, Mr_pow_six]
    exact neg_one_mem_gammaDeltaReal {N} D{N} neg_one_mem_D{N}
  have hd : orderOf eAut ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have h2 : ¬ orderOf eAut ∣ 2 := fun h ↦
    Mr_sq_not_mem ((eAut_pow_eq_one_iff 2).mp (orderOf_dvd_iff_pow_eq_one.mp h))
  have h3 : ¬ orderOf eAut ∣ 3 := fun h ↦
    Mr_cube_not_mem ((eAut_pow_eq_one_iff 3).mp (orderOf_dvd_iff_pow_eq_one.mp h))
  generalize orderOf eAut = n at hd h2 h3
  have hn : n ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  interval_cases n <;> revert h2 h3 hd <;> decide

/-! ### The fixed point -/

/-- `τ₀ = 1/{H2} + i √3/{H6}`, the fixed point of `M` in `ℍ`. -/
def τ0 : ℍ :=
  UpperHalfPlane.mk ((1 / {H2} : ℂ) + ((Real.sqrt 3 / {H6} : ℝ) : ℂ) * Complex.I) (by
    simp)

theorem coe_τ0 : (τ0 : ℂ) = (1 / {H2} : ℂ) + ((Real.sqrt 3 / {H6} : ℝ) : ℂ) * Complex.I := rfl

theorem τ0_quadratic : ({N} : ℂ) * (τ0 : ℂ) ^ 2 - {H3} * (τ0 : ℂ) + 1 = 0 := by
  have hr : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [coe_τ0]
  push_cast
  linear_combination ((Real.sqrt 3 : ℂ) ^ 2 / 12) * Complex.I_mul_I - (1 / 12 : ℂ) * hr

theorem Mr_smul_τ0 : Mr • τ0 = τ0 := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have e00 : (Mr : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = sN⁻¹ * {H3} := by rw [coe_Mr]; simp
  have e01 : (Mr : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -sN⁻¹ := by rw [coe_Mr]; simp
  have e10 : (Mr : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = sN⁻¹ * {N} := by rw [coe_Mr]; simp
  have e11 : (Mr : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by rw [coe_Mr]; simp
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [e00, e01, e10, e11]
  have hs0 : (sN : ℂ) ≠ 0 := by exact_mod_cast sN_ne_zero
  have hz0 : (τ0 : ℂ) ≠ 0 := τ0.ne_zero
  have hq := τ0_quadratic
  rw [div_eq_iff (by push_cast; simp [hs0, hz0])]
  push_cast
  linear_combination (-(sN : ℂ)⁻¹) * hq

/-- The image of `τ₀` on `X_Δ({N})`. -/
abbrev x1 : Analytic.Curve H := .ofQuotient (Quotient.mk'' τ0)

/-- **`M` fixes the image of `τ₀`.** -/
theorem eAut_x1 : eAut x1 = x1 := by
  change Subgroup.compactifiedQuotientConj _ (.ofQuotient (Quotient.mk'' τ0)) = _
  rw [Subgroup.compactifiedQuotientConj_ofQuotient]
  congr 1
  change Quotient.mk _ ((piZ Mr : PSL(2, ℝ)) • τ0) = Quotient.mk _ τ0
  congr 1
  exact Mr_smul_τ0

end

end Paper60.NearHurwitzWork.L{N}
'''
for h in map(int, sys.argv[2:]):
    N=3*h*h
    rep=dict(N=N,H=h,H3=3*h,H2=2*h,H6=6*h,N2=2*N,NH=N//h)
    s=TEMPLATE
    for k,v in sorted(rep.items(), key=lambda kv:-len(kv[0])):
        s=s.replace("{"+k+"}",str(v))
    open(f"{sys.argv[1]}/L{N}Six.lean","w").write(s)
