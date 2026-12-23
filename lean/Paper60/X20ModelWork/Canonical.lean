import Paper60.X20ModelWork.CyclicCover
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism
import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus

/-! # The canonical linear system of the cyclic quartic cover `w⁴ = 8s³ - 8s² + 1`

For a field `F / ℂ` with a `CyclicCover.Model s w`, the divisor `H = 4 P₁` (four times the pole of
`s`) is canonical and `L(H) = ⟨1, s, w⟩`.  A place `Q` with `ℓ(4 Q) ≥ 3` is one of the four
ramified places of `F / ℂ(s)` (the hyperflexes of the plane quartic).  Hence every automorphism of
`F / ℂ` permutes these four places, the stabilizer of `P₁` fixes `s`, and `F` has at most
`4 · 4 = 16` automorphisms. -/

namespace Paper60.X20ModelWork.CyclicCover

open TauCeti Polynomial
open scoped IntermediateField

noncomputable section

section Vanish

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {Q : Place k F}


/-- **No hyperflex at an unramified point.** If `w = w₀ + (h - β t)` with `t` a uniformizer and
`h` vanishing to order four, and `w ^ 4 = q₀ + q₁ t + q₂ t² + q₃ t³` with `w₀ ^ 4 = q₀`, then the
Taylor coefficients satisfy the relations of a point of contact of order four. -/
theorem hyperflex_relations {t h : F} (ht : Q.ord t = 1) (hh : Vanish Q 4 h)
    {w₀ β q₀ q₁ q₂ q₃ : k}
    (hrel : (algebraMap k F w₀ + (h - algebraMap k F β * t)) ^ 4 =
      algebraMap k F q₀ + algebraMap k F q₁ * t + algebraMap k F q₂ * t ^ 2 +
        algebraMap k F q₃ * t ^ 3)
    (hq₀ : w₀ ^ 4 = q₀) :
    3 * q₁ ^ 2 = 8 * q₀ * q₂ ∧ q₁ * q₂ = 6 * q₀ * q₃ := by
  set W := algebraMap k F w₀ with hW
  set B := algebraMap k F β with hB
  set D := W - B * t with hD
  set R := 4 * D ^ 3 + 6 * D ^ 2 * h + 4 * D * h ^ 2 + h ^ 3 with hR
  have hq₀' : W ^ 4 = algebraMap k F q₀ := by rw [hW, ← map_pow, hq₀]
  have hmain : algebraMap k F (-4 * w₀ ^ 3 * β - q₁) * t +
      algebraMap k F (6 * w₀ ^ 2 * β ^ 2 - q₂) * t ^ 2 +
      algebraMap k F (-4 * w₀ * β ^ 3 - q₃) * t ^ 3 = -(B ^ 4 * t ^ 4) - h * R := by
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat, ← hW, ← hB]
    rw [hR, hD]
    linear_combination hrel - hq₀'
  have ht1 := vanish_of_ord_eq_one ht
  have hD0 : Vanish Q 0 D := by
    rw [hD]
    exact (vanish_zero_algebraMap w₀).sub ((vanish_zero_algebraMap β).zero_mul_left
      (ht1.mono (by norm_num)))
  have hh0 : Vanish Q 0 h := hh.mono (by norm_num)
  have hR0 : Vanish Q 0 R := by
    rw [hR]
    exact ((((vanish_zero_ofNat 4).zero_mul_left (hD0.pow_zero 3)).add
      (((vanish_zero_ofNat 6).zero_mul_left (hD0.pow_zero 2)).mul_zero_right hh0)).add
      (((vanish_zero_ofNat 4).zero_mul_left hD0).mul_zero_right (hh0.pow_zero 2))).add
      (hh0.pow_zero 3)
  have hrhs : Vanish Q 4 (-(B ^ 4 * t ^ 4) - h * R) := by
    refine Vanish.sub ?_ (hh.mul_zero_right hR0)
    refine Vanish.neg ?_
    have := ((vanish_zero_algebraMap β).pow_zero 4).zero_mul_left (ht1.pow 4)
    simpa using this
  rw [← hmain] at hrhs
  have hE : Vanish Q (3 + 1) (t * (algebraMap k F (-4 * w₀ ^ 3 * β - q₁) +
      algebraMap k F (6 * w₀ ^ 2 * β ^ 2 - q₂) * t +
      algebraMap k F (-4 * w₀ * β ^ 3 - q₃) * t ^ 2)) := by
    convert hrhs using 1 <;> simp; ring
  obtain ⟨h1, h2, h3⟩ := coeffs_eq_zero_of_vanish_three ht (hE.of_mul_left ht)
  constructor
  · linear_combination (-3 * q₁ + 12 * w₀ ^ 3 * β) * h1 + 8 * w₀ ^ 4 * h2 + 8 * q₂ * hq₀
  · linear_combination (-q₂) * h1 + 4 * w₀ ^ 3 * β * h2 + 6 * w₀ ^ 4 * h3 + 6 * q₃ * hq₀



end Vanish

variable {F : Type*} [Field F] [Algebra ℂ F]

namespace Model

variable {s w : F} (m : Model s w)

include m


/-! ### The canonical divisor `4 P₁` -/

section Canonical

theorem genus_eq_three' : genus ℂ F = 3 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ℂ) (by norm_num : 0 < 2)
  exact m.genus_eq_three hr

/-- The divisor `4 P₁` cut out by the tangent line at the pole. -/
def H : Divisor ℂ F := (4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint m.polePlace

theorem coeff_H [DecidableEq (Place ℂ F)] (Q : Place ℂ F) :
    AlgebraicGeometry.WeilDivisor.coeff m.H Q = if Q = m.polePlace then 4 else 0 := by
  rw [H, AlgebraicGeometry.WeilDivisor.coeff_zsmul, coeff_ofPoint_eq_ite]
  split_ifs <;> norm_num

theorem H_nonneg : 0 ≤ m.H := by
  classical
  rw [AlgebraicGeometry.WeilDivisor.nonneg_iff]
  intro Q
  rw [m.coeff_H]
  split_ifs <;> norm_num

theorem degree_H : Divisor.degree m.H = 4 := by
  rw [H, Divisor.degree_zsmul, Divisor.degree_ofPoint, m.degree_eq_one]
  norm_num

theorem one_mem_H : (1 : F) ∈ riemannRochSpace m.H :=
  (one_mem_riemannRochSpace_iff).mpr m.H_nonneg

theorem s_mem_H : s ∈ riemannRochSpace m.H := by
  classical
  rw [mem_riemannRochSpace_iff_neg_le_ord m.s_ne_zero]
  intro Q
  rw [m.coeff_H]
  split_ifs with h
  · rw [h, m.ord_s_polePlace]
  · simpa using m.ord_s_nonneg h

theorem w_mem_H : w ∈ riemannRochSpace m.H := by
  classical
  rw [mem_riemannRochSpace_iff_neg_le_ord m.w_ne_zero]
  intro Q
  rw [m.coeff_H]
  split_ifs with h
  · rw [h, m.ord_w_polePlace]; norm_num
  · simpa using m.ord_w_nonneg h

/-- The sections `1, s, w` of `L(4 P₁)`. -/
def basis (_m : Model s w) : Fin 3 → F := ![1, s, w]

theorem basis_linearIndependent : LinearIndependent ℂ m.basis := by
  apply m.polePlace.linearIndependent_of_injective_ord
  · intro i
    fin_cases i
    · exact one_ne_zero
    · exact m.s_ne_zero
    · exact m.w_ne_zero
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [basis, Place.ord_one, m.ord_s_polePlace, m.ord_w_polePlace] at hij ⊢

theorem span_basis_le : Submodule.span ℂ (Set.range m.basis) ≤ riemannRochSpace m.H := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact m.one_mem_H
  · exact m.s_mem_H
  · exact m.w_mem_H

theorem three_le_dim_H : 3 ≤ m.H.dim := by
  have := finiteDimensional_riemannRochSpace m.hF m.H
  rw [Divisor.dim_def]
  have h := Submodule.finrank_mono m.span_basis_le
  rwa [finrank_span_eq_card m.basis_linearIndependent, Fintype.card_fin] at h

theorem H_canonical : (Place.orderSystem m.hF).divisorClass m.H = canonicalClass m.hF m.hex := by
  rw [divisorClass_eq_canonicalClass_iff m.hF m.hex, m.degree_H, m.genus_eq_three']
  exact ⟨by norm_num, m.three_le_dim_H⟩

theorem H_isRiemannRochDivisor : m.H.IsRiemannRochDivisor (genus ℂ F) :=
  isRiemannRochDivisor_of_divisorClass_eq_canonicalClass m.hF m.hex m.H_canonical

theorem dim_H : m.H.dim = 3 := by
  rw [m.H_isRiemannRochDivisor.dim_eq m.hF m.hex, m.genus_eq_three']

theorem span_basis_eq : Submodule.span ℂ (Set.range m.basis) = riemannRochSpace m.H := by
  have := finiteDimensional_riemannRochSpace m.hF m.H
  refine Submodule.eq_of_le_of_finrank_eq m.span_basis_le ?_
  rw [finrank_span_eq_card m.basis_linearIndependent, Fintype.card_fin, ← Divisor.dim_def, m.dim_H]

/-- Every section of `L(4 P₁)` is a linear combination of `1, s, w`. -/
theorem exists_eq_of_mem_H {h : F} (hh : h ∈ riemannRochSpace m.H) :
    ∃ a : Fin 3 → ℂ, h = algebraMap ℂ F (a 0) + algebraMap ℂ F (a 1) * s +
      algebraMap ℂ F (a 2) * w := by
  rw [← m.span_basis_eq, Submodule.mem_span_range_iff_exists_fun] at hh
  obtain ⟨a, ha⟩ := hh
  refine ⟨a, ?_⟩
  rw [← ha, Fin.sum_univ_three]
  simp [basis, Algebra.smul_def]

/-- The Riemann–Roch identity for the divisor `4 Q`. -/
theorem dim_four_ofPoint (Q : Place ℂ F) :
    (Divisor.dim ((4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q : Divisor ℂ F) : ℤ) =
      2 + Divisor.dim (m.H - (4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q : Divisor ℂ F) := by
  have h := m.H_isRiemannRochDivisor ((4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q)
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, m.degree_eq_one, m.genus_eq_three'] at h
  push_cast at h
  omega

omit m in
theorem four_ofPoint_nonneg (Q : Place ℂ F) :
    (0 : Divisor ℂ F) ≤ (4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q :=
  zsmul_nonneg (AlgebraicGeometry.WeilDivisor.ofPoint_nonneg Q) (by norm_num)

omit m [Algebra ℂ F] in
/-- The Taylor expansion of the cubic. -/
theorem qPoly_add (a t : F) :
    qPoly (a + t) = qPoly a + (24 * a ^ 2 - 16 * a) * t + (24 * a - 8) * t ^ 2 + 8 * t ^ 3 := by
  unfold qPoly; ring

/-- **The points of contact of order four are the four ramified places.**  If `ℓ(4 Q) ≥ 3`, then
`Q` is the pole of `s` or one of the places over the roots of the cubic. -/
theorem eq_ramified_of_three_le_dim {Q : Place ℂ F}
    (hQ : 3 ≤ Divisor.dim ((4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q : Divisor ℂ F)) :
    Q = m.polePlace ∨ ∃ (c : ℂ) (hc : qPoly c = 0), Q = m.zeroPlace hc := by
  classical
  by_cases hP : Q = m.polePlace
  · exact Or.inl hP
  right
  have hRR := m.dim_four_ofPoint Q
  have h1 : 1 ≤ Divisor.dim (m.H - (4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q : Divisor ℂ F) := by omega
  rw [Divisor.one_le_dim_iff_riemannRochSpace_ne_bot m.hF] at h1
  obtain ⟨h, hmem, hne⟩ := (Submodule.ne_bot_iff _).mp h1
  have hmemH : h ∈ riemannRochSpace m.H :=
    riemannRochSpace_mono (sub_le_self _ (four_ofPoint_nonneg Q)) hmem
  obtain ⟨a, ha⟩ := m.exists_eq_of_mem_H hmemH
  have hord : 4 ≤ Q.ord h := by
    have := (mem_riemannRochSpace_iff_neg_le_ord hne).mp hmem Q
    rw [AlgebraicGeometry.WeilDivisor.coeff_sub, m.coeff_H, ite_eq_right hP,
      AlgebraicGeometry.WeilDivisor.coeff_zsmul,
      AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self] at this
    omega
  have hvan : Vanish Q 4 h := Or.inr hord
  obtain ⟨s₀, hs₀⟩ := m.exists_value (m.ord_s_nonneg hP)
  obtain ⟨w₀, hw₀⟩ := m.exists_value (m.ord_w_nonneg hP)
  set s₀' := algebraMap ℂ F s₀ with hs₀'
  set w₀' := algebraMap ℂ F w₀ with hw₀'
  set t := s - s₀' with ht
  have ht0 : t ≠ 0 := (m.transcendental_sub s₀).ne_zero
  have ht1 : Vanish Q 1 t := hs₀
  have htpos : 0 < Q.ord t := by
    rcases ht1 with h0 | h0
    · exact absurd h0 ht0
    · omega
  by_cases hw0 : w₀ = 0
  · -- `w` vanishes at `Q`, so `Q` lies over a root of the cubic.
    simp only [hw₀', hw0, map_zero, sub_zero] at hw₀
    by_contra hZ
    push Not at hZ
    have := m.ord_w_eq_zero_of_ne hP hZ
    rcases hw₀ with h0 | h0
    · exact m.w_ne_zero h0
    · omega
  -- `w` is a unit at `Q`, so `t` is a uniformizer and the line `h` has contact of order four.
  exfalso
  have hwunit : Q.ord w = 0 := by
    have : w = w₀' + (w - w₀') := by ring
    rw [this]
    exact ord_algebraMap_add_of_vanish hw0 hw₀
  have hfd := m.finiteDimensional
  have htord : Q.ord t = 1 := m.ord_sub_eq_one hwunit htpos
  -- The constant term of the line vanishes.
  have hline : h = algebraMap ℂ F (a 0 + a 1 * s₀ + a 2 * w₀) +
      (algebraMap ℂ F (a 1) * t + algebraMap ℂ F (a 2) * (w - w₀')) := by
    rw [ha, ht, hs₀', hw₀']; simp only [map_add, map_mul]; ring
  have hrest : Vanish Q 1 (algebraMap ℂ F (a 1) * t + algebraMap ℂ F (a 2) * (w - w₀')) :=
    ((vanish_zero_algebraMap _).zero_mul_left ht1).add
      ((vanish_zero_algebraMap _).zero_mul_left hw₀)
  have hconst : a 0 + a 1 * s₀ + a 2 * w₀ = 0 :=
    eq_zero_of_vanish_algebraMap_add hrest (hline ▸ hvan.mono (by norm_num))
  rw [hconst, map_zero, zero_add] at hline
  have ha2 : a 2 ≠ 0 := by
    intro h2
    rw [h2, map_zero, zero_mul, add_zero] at hline
    have : Vanish Q (3 + 1) (t * algebraMap ℂ F (a 1)) := by
      rw [mul_comm, ← hline]; exact hvan
    have h1 := eq_zero_of_vanish_algebraMap ((this.of_mul_left htord).mono (by norm_num))
    rw [h1, map_zero, zero_mul] at hline
    exact hne hline
  -- Normalize the line so that the coefficient of `w` is one.
  set h' := algebraMap ℂ F (a 2)⁻¹ * h with hh'
  have hh'van : Vanish Q 4 h' := (vanish_zero_algebraMap _).zero_mul_left hvan
  have hw : w = w₀' + (h' - algebraMap ℂ F (a 1 / a 2) * t) := by
    have hA : algebraMap ℂ F (a 2)⁻¹ * algebraMap ℂ F (a 2) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha2, map_one]
    rw [hh', hline, div_eq_mul_inv, map_mul]
    linear_combination (w₀' - w) * hA
  have hrel : (w₀' + (h' - algebraMap ℂ F (a 1 / a 2) * t)) ^ 4 =
      algebraMap ℂ F (qPoly s₀) + algebraMap ℂ F (24 * s₀ ^ 2 - 16 * s₀) * t +
        algebraMap ℂ F (24 * s₀ - 8) * t ^ 2 + algebraMap ℂ F 8 * t ^ 3 := by
    rw [← hw, m.pow, show s = s₀' + t by rw [ht]; ring, qPoly_add, map_qPoly]
    simp only [map_sub, map_mul, map_pow, map_ofNat, hs₀']
  -- The value of `w` is a fourth root of the value of the cubic.
  have hq₀ : w₀ ^ 4 = qPoly s₀ := by
    have hA : Vanish Q 1 (w ^ 4 - w₀' ^ 4) := by
      have : w ^ 4 - w₀' ^ 4 = (w - w₀') * (w ^ 3 + w ^ 2 * w₀' + w * w₀' ^ 2 + w₀' ^ 3) := by ring
      rw [this]
      refine hw₀.mul_zero_right ?_
      have hw0' : Vanish Q 0 w := vanish_zero_iff.mpr (m.ord_w_nonneg hP)
      have hc := vanish_zero_algebraMap (Q := Q) w₀
      exact (((hw0'.pow_zero 3).add ((hw0'.pow_zero 2).mul_zero_right hc)).add
        (hw0'.mul_zero_right (hc.pow_zero 2))).add (hc.pow_zero 3)
    have hB : Vanish Q 1 (qPoly s - qPoly s₀') := by
      have : qPoly s - qPoly s₀' = t * ((24 * s₀' ^ 2 - 16 * s₀') + (24 * s₀' - 8) * t + 8 * t ^ 2) := by
        rw [show s = s₀' + t by rw [ht]; ring, qPoly_add]; ring
      rw [this]
      refine ht1.mul_zero_right ?_
      have hc := vanish_zero_algebraMap (Q := Q) s₀
      have ht0' : Vanish Q 0 t := ht1.mono (by norm_num)
      exact ((((vanish_zero_ofNat 24).zero_mul_left (hc.pow_zero 2)).sub
        ((vanish_zero_ofNat 16).zero_mul_left hc)).add
        ((((vanish_zero_ofNat 24).zero_mul_left hc).sub (vanish_zero_ofNat 8)).mul_zero_right
          ht0')).add ((vanish_zero_ofNat 8).zero_mul_left (ht0'.pow_zero 2))
    have hC : Vanish Q 1 (algebraMap ℂ F (w₀ ^ 4 - qPoly s₀)) := by
      have : algebraMap ℂ F (w₀ ^ 4 - qPoly s₀) = (qPoly s - qPoly s₀') - (w ^ 4 - w₀' ^ 4) := by
        rw [map_sub, map_pow, map_qPoly, m.pow]; ring
      rw [this]
      exact hB.sub hA
    exact sub_eq_zero.mp (eq_zero_of_vanish_algebraMap hC)
  obtain ⟨hC₁, hC₂⟩ := hyperflex_relations htord hh'van hrel hq₀
  -- The two relations have no common root: a Bézout certificate.
  have : (1 : ℂ) = 0 := by
    unfold qPoly at hC₁ hC₂
    linear_combination (3 / 20 * s₀ ^ 2 - 3 / 110 * s₀ + 13 / 220) * hC₁ +
      (-3 / 20 * s₀ ^ 3 + 17 / 220 * s₀ ^ 2 - 13 / 110 * s₀ + 51 / 880) * hC₂
  exact one_ne_zero this

end Canonical


end Model

end

end Paper60.X20ModelWork.CyclicCover
