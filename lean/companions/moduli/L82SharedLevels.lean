import L82SharedCM
import L82SharedSep
import L82SharedHecke
import L82SharedRank
import Paper60.NearHurwitzWork.L128Genus
import Paper60.NearHurwitzWork.L144Genus
import Paper60.X0Batch.Level128
import Paper60.X0Batch.Level144

/-! # Lemma 8.2(b) at N = 128 and N = 144 (conditional)

Main endpoints: `descent_128_of_cusp`, `descent_144_of_cusp` (and `smallShared_*_of_cusp`),
conditional on the cusp-form statements `Cusp128`, `Cusp144` (ten Hecke identities and one rank
bound on `S₂(Γ_Δ(N))` each, all verified in Magma: w3/magma/verify_identities.log). The per-field
CM parts are Hecke-kernel cuts (`ker T₃`, `ker T₅` at 128; `ker T₅`, `ker T₁₉` at 144), not the
library's whole-CM operator. The older `*_of` versions (conditional on `CMSplit`, whole-CM operator
plus one Frobenius cut) and `*_of_data` versions (Tate-level `Data128/144`) are kept.

Rows 39 and 40 of Table 1: `Δ = ⟨-1, 25, 127⟩ ≤ (ℤ/128)ˣ` (genus 17) and
`Δ = ⟨-1, 11, 71⟩ ≤ (ℤ/144)ˣ` (genus 25), both with `Δ' = (ℤ/Nℤ)ˣ`, so that
`X_{Δ'}(N) = X_0(N)` (genus 9, resp. 13).

The remaining hypothesis is `CMSplit N Δ ⊤ k` (L82SharedCM.lean) with `k = 7`, resp. `k = 8`:
the part of `J_Δ(N)` with CM by the non-shared field `F'` (`Q(√-2)` at 128, `Q(i)` at 144) is
cut out by a Frobenius-separated Hecke polynomial and lies in `A`, the non-CM part lies in `J^H`,
and the part with CM by the shared field `F` (`Q(i)`, resp. `Q(√-3)`) has Tate rank `≤ 2k`.
Magma (w3/magma/cmdims.log): non-CM 4, `Q(i)` 7, `Q(√-2)` 6 at 128; non-CM 9, `Q(√-3)` 8,
`Q(i)` 8 at 144; the non-CM parts lie entirely in `J^H = J_0(N)`. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Paper60.Lemma82

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree Paper60.Forget Paper60.Descent
open Paper60.OggPort Paper60.OggHecke Paper60.SectionSeven
open Paper60.NearHurwitzWork

local notation "Qb" => AlgebraicClosure ℚ

theorem genusFF_128 : genusFF Qb ↥(xHFunctionFieldBar 128 L128.D128) = 17 :=
  (Paper60.Specialization.genusFF_eq_analyticGenus 128 L128.D128).trans L128.genus_H

theorem genusFF_144 : genusFF Qb ↥(xHFunctionFieldBar 144 L144.D144) = 25 :=
  (Paper60.Specialization.genusFF_eq_analyticGenus 144 L144.D144).trans L144.genus_H

theorem genusFF_X0_128 : genusFF Qb ↥(xHFunctionFieldBar 128 (⊤ : Subgroup (ZMod 128)ˣ)) = 9 :=
  (Paper60.Specialization.genusFF_eq_analyticGenus 128 ⊤).trans Paper60.X0Batch.genus128

theorem genusFF_X0_144 : genusFF Qb ↥(xHFunctionFieldBar 144 (⊤ : Subgroup (ZMod 144)ˣ)) = 13 :=
  (Paper60.Specialization.genusFF_eq_analyticGenus 144 ⊤).trans Paper60.X0Batch.genus144

theorem D128_lt_top : L128.D128 < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun h => ?_
  have := L128.D128_index
  rw [h, Subgroup.index_top] at this
  exact absurd this (by norm_num)

theorem D144_lt_top : L144.D144 < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun h => ?_
  have := L144.D144_index
  rw [h, Subgroup.index_top] at this
  exact absurd this (by norm_num)

/-- **Row 39 (N = 128), Lemma 8.2(b) hypothesis**, conditional on `CMSplit 128 Δ ⊤ 7`. -/
theorem smallShared_128_of {κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 128 L128.D128 κ) (h : CMSplit 128 L128.D128 ⊤ 7) :
    SmallShared R ⊤ :=
  smallShared_of_cmSplit R h (by rw [genusFF_128]; norm_num)

/-- **Row 40 (N = 144), Lemma 8.2(b) hypothesis**, conditional on `CMSplit 144 Δ ⊤ k` for some
`k ≤ 11` (the paper has `k = 8`). -/
theorem smallShared_144_of {κ : CyclotomicField 144 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 144 L144.D144 κ) {k : ℕ} (hk : k ≤ 11) (h : CMSplit 144 L144.D144 ⊤ k) :
    SmallShared R ⊤ :=
  smallShared_of_cmSplit R h (by rw [genusFF_144]; omega)

/-- **Lemma 8.2 conclusion at N = 128** (descent to `X_0(128)`), conditional on `CMSplit`. -/
theorem descent_128_of {κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 128 L128.D128 κ) (S : RationalCurve 128 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ)
    (h : CMSplit 128 L128.D128 ⊤ 7) :
    DescentConclusion D128_lt_top.le R S ι :=
  lemma82b D128_lt_top R S L128.neg_one_mem_D128 ι (by rw [genusFF_X0_128]; norm_num)
    (by rw [Subgroup.relIndex_top_right, L128.D128_index]) (smallShared_128_of R h)

/-- **Lemma 8.2 conclusion at N = 144** (descent to `X_0(144)`), conditional on `CMSplit`. -/
theorem descent_144_of {κ : CyclotomicField 144 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 144 L144.D144 κ) (S : RationalCurve 144 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ)
    {k : ℕ} (hk : k ≤ 11) (h : CMSplit 144 L144.D144 ⊤ k) :
    DescentConclusion D144_lt_top.le R S ι :=
  lemma82b D144_lt_top R S L144.neg_one_mem_D144 ι (by rw [genusFF_X0_144]; norm_num)
    (by rw [Subgroup.relIndex_top_right, L144.D144_index]) (smallShared_144_of R hk h)

/-! ### Explicit Hecke data (no CM operator) -/

section Explicit
open MvPolynomial Paper60.CMComparison

/-- `N = 128`: `(T₃² - 4)(T₃² + 4)(T₃² + 8)`, `-128 ×` the projector onto `ker T₃`
(the part with CM by `Q(i)`). -/
def P128a : PolynomialAt 128 :=
  let t : PolynomialAt 128 := tVar 128 (p := 3) (by norm_num) (by norm_num)
  (t ^ 2 - 4) * (t ^ 2 + 4) * (t ^ 2 + 8)

/-- `N = 128`: `(T₅² - 4)(T₅² + 16)`, `-64 ×` the projector onto `ker T₅`
(the part with CM by `Q(√-2)`). -/
def P128b : PolynomialAt 128 :=
  let t : PolynomialAt 128 := tVar 128 (p := 5) (by norm_num) (by norm_num)
  (t ^ 2 - 4) * (t ^ 2 + 16)

/-- `N = 144`: `(T₅² - 4)(T₅² + 2)(T₅² + 18)`, `-144 ×` the projector onto `ker T₅`
(the part with CM by `Q(√-3)`). -/
def P144a : PolynomialAt 144 :=
  let t : PolynomialAt 144 := tVar 144 (p := 5) (by norm_num) (by norm_num)
  (t ^ 2 - 4) * (t ^ 2 + 2) * (t ^ 2 + 18)

/-- `N = 144`: `(T₁₉² - 16)(T₁₉² - 64)(T₁₉² + 12)`, `12288 ×` the projector onto `ker T₁₉`
(the part with CM by `Q(i)`). -/
def P144b : PolynomialAt 144 :=
  let t : PolynomialAt 144 := tVar 144 (p := 19) (by norm_num) (by norm_num)
  (t ^ 2 - 16) * (t ^ 2 - 64) * (t ^ 2 + 12)

/-- **Remaining hypotheses at N = 128** (all Hecke / Tate-module statements; Magma:
w3/magma/heckepoly*.log). For the evaluations `w₁` of `P128a` and `w₂` of `P128b`:
1. `w₁² = -128 w₁` and `w₂² = -64 w₂` (minimal polynomials of `T₃`, `T₅` on `J`);
2. Frobenius at 3 / 5 on `V₂`: `Frob⁴ = 9` on `w₁ = -128` and
   `(F⁴+2F²+9)(F⁴-2F²+9) = 0` on `ker w₁`; `Frob⁴ = 25` on `w₂ = -64` and `F⁴+6F²+25 = 0` on
   `ker w₂` (Eichler–Shimura with `⟨3⟩ = ⟨5⟩ = δ`);
3. `norm ∘ w₂ = 0` (`ker T₅` lies in `A`);
4. `complement ∘ (-128 - w₁)(-64 - w₂) = 0` (the non-CM part lies in `J^H = J₀(128)`);
5. Tate rank of `w₁` is at most `14` (`dim ker T₃ = 7`). -/
def Data128 : Prop :=
  ∃ w₁ w₂ : AddMonoid.End (JH 128 L128.D128),
    Evaluates L128.D128 P128a w₁ ∧ Evaluates L128.D128 P128b w₂ ∧
    w₁ * w₁ = (-128 : ℤ) • w₁ ∧ w₂ * w₂ = (-64 : ℤ) • w₂ ∧
    QuadSeparates 128 L128.D128 w₁ (-128) 3 [2, -2] ∧
    QuadSeparates 128 L128.D128 w₂ (-64) 5 [6] ∧
    Images.norm 128 L128.D128 ⊤ * w₂ = 0 ∧
    Images.complement 128 L128.D128 ⊤ *
      (((-128 : ℤ) • (1 : AddMonoid.End (JH 128 L128.D128)) - w₁) *
        ((-64 : ℤ) • (1 : AddMonoid.End (JH 128 L128.D128)) - w₂)) = 0 ∧
    Module.finrank (PadicAlgCl 2)
      (LinearMap.range (extendedAction L128.D128 2 (PadicAlgCl 2) w₁)) ≤ 14

/-- **Remaining hypotheses at N = 144**, as for `Data128`, with `T₅` (`Q(√-3)`, shared, rank
`16`) and `T₁₉` (`Q(i)`, in `A`); `⟨5⟩ = ⟨19⟩ = δ`. -/
def Data144 : Prop :=
  ∃ w₁ w₂ : AddMonoid.End (JH 144 L144.D144),
    Evaluates L144.D144 P144a w₁ ∧ Evaluates L144.D144 P144b w₂ ∧
    w₁ * w₁ = (-144 : ℤ) • w₁ ∧ w₂ * w₂ = (12288 : ℤ) • w₂ ∧
    QuadSeparates 144 L144.D144 w₁ (-144) 5 [6, -8, 8] ∧
    QuadSeparates 144 L144.D144 w₂ 12288 19 [22, -26] ∧
    Images.norm 144 L144.D144 ⊤ * w₂ = 0 ∧
    Images.complement 144 L144.D144 ⊤ *
      (((-144 : ℤ) • (1 : AddMonoid.End (JH 144 L144.D144)) - w₁) *
        ((12288 : ℤ) • (1 : AddMonoid.End (JH 144 L144.D144)) - w₂)) = 0 ∧
    Module.finrank (PadicAlgCl 2)
      (LinearMap.range (extendedAction L144.D144 2 (PadicAlgCl 2) w₁)) ≤ 16

theorem heckeSplit_128 (h : Data128) : HeckeSplit 128 L128.D128 ⊤ 7 := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hs₁, hs₂, hq₁, hq₂, hW, hnon, hk⟩ := h
  exact heckeSplit_of_quad (by norm_num) (by norm_num) hw₁ hw₂ hs₁ hs₂ (by norm_num)
    (by norm_num) (by decide) (by decide) hq₁ hq₂ hW hnon hk

theorem heckeSplit_144 (h : Data144) : HeckeSplit 144 L144.D144 ⊤ 8 := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hs₁, hs₂, hq₁, hq₂, hW, hnon, hk⟩ := h
  exact heckeSplit_of_quad (by norm_num) (by norm_num) hw₁ hw₂ hs₁ hs₂ (by norm_num)
    (by norm_num) (by decide) (by decide) hq₁ hq₂ hW hnon hk

/-- **Row 39 (N = 128), Lemma 8.2(b) hypothesis** from the explicit Hecke data. -/
theorem smallShared_128_of_data {κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 128 L128.D128 κ) (h : Data128) : SmallShared R ⊤ :=
  smallShared_of_heckeSplit R (heckeSplit_128 h) (by rw [genusFF_128]; norm_num)

/-- **Row 40 (N = 144), Lemma 8.2(b) hypothesis** from the explicit Hecke data. -/
theorem smallShared_144_of_data {κ : CyclotomicField 144 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 144 L144.D144 κ) (h : Data144) : SmallShared R ⊤ :=
  smallShared_of_heckeSplit R (heckeSplit_144 h) (by rw [genusFF_144]; norm_num)

/-- **Lemma 8.2 conclusion at N = 128** from the explicit Hecke data. -/
theorem descent_128_of_data {κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 128 L128.D128 κ) (S : RationalCurve 128 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ)
    (h : Data128) : DescentConclusion D128_lt_top.le R S ι :=
  lemma82b D128_lt_top R S L128.neg_one_mem_D128 ι (by rw [genusFF_X0_128]; norm_num)
    (by rw [Subgroup.relIndex_top_right, L128.D128_index]) (smallShared_128_of_data R h)

/-- **Lemma 8.2 conclusion at N = 144** from the explicit Hecke data. -/
theorem descent_144_of_data {κ : CyclotomicField 144 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 144 L144.D144 κ) (S : RationalCurve 144 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ)
    (h : Data144) : DescentConclusion D144_lt_top.le R S ι :=
  lemma82b D144_lt_top R S L144.neg_one_mem_D144 ι (by rw [genusFF_X0_144]; norm_num)
    (by rw [Subgroup.relIndex_top_right, L144.D144_index]) (smallShared_144_of_data R h)

/-! ### Reduction to identities of Hecke operators on cusp forms -/

theorem p3 : Nat.Prime 3 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num
theorem p19 : Nat.Prime 19 := by norm_num
theorem n3 : ¬ 3 ∣ 128 := by norm_num
theorem n5 : ¬ 5 ∣ 128 := by norm_num
theorem n5' : ¬ 5 ∣ 144 := by norm_num
theorem n19 : ¬ 19 ∣ 144 := by norm_num

local notation "E128" => cuspHeckeEval 128 L128.D128 ∅
local notation "E144" => cuspHeckeEval 144 L144.D144 ∅

/-- **The remaining hypotheses at N = 128**: ten identities of Hecke operators on
`S₂(Γ_Δ(128))` (all verified in Magma, w3/magma/verify_identities.{m,log}) and the Tate rank of
the `T₃`-kernel projector on cusp forms (`dim ker T₃ = 7`, Magma); the Tate rank `≤ 14` follows by
`tate_rank_eq`. Here `t_p = T_p`, `d_p = ⟨p⟩`. -/
def Cusp128 : Prop :=
  E128 (dVar 128 p3 n3 ^ 2 - 1) = 0 ∧
  E128 (tVar 128 p3 n3 * P128a) = 0 ∧
  E128 (([2, -2].map (plusFactor 128 p3 n3)).prod * (MvPolynomial.C (-128) - P128a)) = 0 ∧
  E128 (P128a * P128a - MvPolynomial.C (-128) * P128a) = 0 ∧
  E128 (dVar 128 p5 n5 ^ 2 - 1) = 0 ∧
  E128 (tVar 128 p5 n5 * P128b) = 0 ∧
  E128 (([6].map (plusFactor 128 p5 n5)).prod * (MvPolynomial.C (-64) - P128b)) = 0 ∧
  E128 (P128b * P128b - MvPolynomial.C (-64) * P128b) = 0 ∧
  E128 ((1 + dVar 128 p5 n5) * P128b) = 0 ∧
  E128 ((1 - dVar 128 p5 n5) *
    ((MvPolynomial.C (-128) - P128a) * (MvPolynomial.C (-64) - P128b))) = 0 ∧
  Module.finrank ℂ (LinearMap.range (E128 P128a)) ≤ 7

/-- **The remaining hypotheses at N = 144** (as `Cusp128`, with `T₅`, `T₁₉`, `⟨5⟩`, `⟨19⟩`). -/
def Cusp144 : Prop :=
  E144 (dVar 144 p5 n5' ^ 2 - 1) = 0 ∧
  E144 (tVar 144 p5 n5' * P144a) = 0 ∧
  E144 (([6, -8, 8].map (plusFactor 144 p5 n5')).prod * (MvPolynomial.C (-144) - P144a)) = 0 ∧
  E144 (P144a * P144a - MvPolynomial.C (-144) * P144a) = 0 ∧
  E144 (dVar 144 p19 n19 ^ 2 - 1) = 0 ∧
  E144 (tVar 144 p19 n19 * P144b) = 0 ∧
  E144 (([22, -26].map (plusFactor 144 p19 n19)).prod * (MvPolynomial.C 12288 - P144b)) = 0 ∧
  E144 (P144b * P144b - MvPolynomial.C 12288 * P144b) = 0 ∧
  E144 ((1 + dVar 144 p5 n5') * P144b) = 0 ∧
  E144 ((1 - dVar 144 p5 n5') *
    ((MvPolynomial.C (-144) - P144a) * (MvPolynomial.C 12288 - P144b))) = 0 ∧
  Module.finrank ℂ (LinearMap.range (E144 P144a)) ≤ 8

theorem u5_not_mem_D128 :
    ZMod.unitOfCoprime 5 (p5.coprime_iff_not_dvd.mpr n5) ∉ L128.D128 := by
  rw [L128.mem_D128_iff]
  decide +kernel

theorem u5_not_mem_D144 :
    ZMod.unitOfCoprime 5 (p5.coprime_iff_not_dvd.mpr n5') ∉ L144.D144 := by
  rw [L144.mem_D144_iff]
  decide +kernel

theorem data128_of_cusp (h : Cusp128) : Data128 := by
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, hk⟩ := h
  obtain ⟨w₁, hw₁⟩ := exists_evaluation L128.D128 P128a
  obtain ⟨w₂, hw₂⟩ := exists_evaluation L128.D128 P128b
  have hc : Nat.card (Deck.group 128 L128.D128 ⊤) = 2 :=
    (Deck.card_group L128.neg_one_mem_D128).trans
      (by rw [Subgroup.relIndex_top_right, L128.D128_index])
  exact ⟨w₁, w₂, hw₁, hw₂, sq_of_cusp hw₁ _ a4, sq_of_cusp hw₂ _ b4,
    quadSeparates_of_cusp p3 n3 (by norm_num) hw₁ (by norm_num) _ a1 a2 a3,
    quadSeparates_of_cusp p5 n5 (by norm_num) hw₂ (by norm_num) _ b1 b2 b3,
    norm_mul_of_cusp L128.neg_one_mem_D128 hc (Subgroup.mem_top _) u5_not_mem_D128 hw₂ c1,
    complement_mul_of_cusp L128.neg_one_mem_D128 hc (Subgroup.mem_top _) u5_not_mem_D128
      hw₁ hw₂ _ _ c2, by rw [tate_rank_eq hw₁]; omega⟩

theorem data144_of_cusp (h : Cusp144) : Data144 := by
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, hk⟩ := h
  obtain ⟨w₁, hw₁⟩ := exists_evaluation L144.D144 P144a
  obtain ⟨w₂, hw₂⟩ := exists_evaluation L144.D144 P144b
  have hc : Nat.card (Deck.group 144 L144.D144 ⊤) = 2 :=
    (Deck.card_group L144.neg_one_mem_D144).trans
      (by rw [Subgroup.relIndex_top_right, L144.D144_index])
  exact ⟨w₁, w₂, hw₁, hw₂, sq_of_cusp hw₁ _ a4, sq_of_cusp hw₂ _ b4,
    quadSeparates_of_cusp p5 n5' (by norm_num) hw₁ (by norm_num) _ a1 a2 a3,
    quadSeparates_of_cusp p19 n19 (by norm_num) hw₂ (by norm_num) _ b1 b2 b3,
    norm_mul_of_cusp L144.neg_one_mem_D144 hc (Subgroup.mem_top _) u5_not_mem_D144 hw₂ c1,
    complement_mul_of_cusp L144.neg_one_mem_D144 hc (Subgroup.mem_top _) u5_not_mem_D144
      hw₁ hw₂ _ _ c2, by rw [tate_rank_eq hw₁]; omega⟩

/-- **Row 39 (N = 128): Lemma 8.2 conclusion**, conditional on `Cusp128`. -/
theorem descent_128_of_cusp {κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 128 L128.D128 κ) (S : RationalCurve 128 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ)
    (h : Cusp128) : DescentConclusion D128_lt_top.le R S ι :=
  descent_128_of_data R S ι (data128_of_cusp h)

/-- **Row 40 (N = 144): Lemma 8.2 conclusion**, conditional on `Cusp144`. -/
theorem descent_144_of_cusp {κ : CyclotomicField 144 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 144 L144.D144 κ) (S : RationalCurve 144 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ)
    (h : Cusp144) : DescentConclusion D144_lt_top.le R S ι :=
  descent_144_of_data R S ι (data144_of_cusp h)

theorem smallShared_128_of_cusp {κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 128 L128.D128 κ) (h : Cusp128) : SmallShared R ⊤ :=
  smallShared_128_of_data R (data128_of_cusp h)

theorem smallShared_144_of_cusp {κ : CyclotomicField 144 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 144 L144.D144 κ) (h : Cusp144) : SmallShared R ⊤ :=
  smallShared_144_of_data R (data144_of_cusp h)

end Explicit

#print axioms smallShared_128_of_cusp
#print axioms smallShared_144_of_cusp
#print axioms descent_128_of_cusp
#print axioms descent_144_of_cusp

#print axioms smallShared_128_of_data
#print axioms smallShared_144_of_data
#print axioms descent_128_of_data
#print axioms descent_144_of_data
#print axioms smallShared_128_of
#print axioms smallShared_144_of
#print axioms descent_128_of
#print axioms descent_144_of

end Paper60.Lemma82
