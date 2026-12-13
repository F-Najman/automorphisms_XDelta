import Paper60.X20ModelWork.Canonical

/-! # Automorphisms of the cyclic quartic cover `w⁴ = 8s³ - 8s² + 1`

Let `F / ℂ` carry a `CyclicCover.Model s w`.  Every automorphism `σ` of `F / ℂ` permutes the four
places `Q` with `ℓ(4 Q) = 3`: the pole `P₁` of `s` and the places over the three roots of the
cubic.  If `σ` fixes `P₁`, then `σ s` is a section `a₀ + a₁ s + a₂ w` of `L(4 P₁)`; its contact of
order four with the other three places forces `a₂ = 0` and makes `x ↦ a₀ + a₁ x` permute the roots
of the cubic, which is only possible for the identity.  Hence the stabilizer of `P₁` fixes `ℂ(s)`
and has at most `[F : ℂ(s)] = 4` elements, the orbit of `P₁` has at most four elements, and
`#Aut(F / ℂ) ≤ 16`. -/

namespace Paper60.X20ModelWork.CyclicCover

open TauCeti Polynomial
open scoped IntermediateField

noncomputable section

/-- An affine substitution `x ↦ a₀ + a₁ x` that maps roots of the cubic onto three distinct roots
is the identity. -/
theorem affine_eq_id {K : Type*} [Field K] [CharZero K] {a₀ a₁ c₁ c₂ c₃ d₁ d₂ d₃ : K}
    (hc₁ : qPoly c₁ = 0) (hc₂ : qPoly c₂ = 0) (hc₃ : qPoly c₃ = 0)
    (hd₁ : qPoly d₁ = 0) (hd₂ : qPoly d₂ = 0) (hd₃ : qPoly d₃ = 0)
    (h₁ : c₁ = a₀ + a₁ * d₁) (h₂ : c₂ = a₀ + a₁ * d₂) (h₃ : c₃ = a₀ + a₁ * d₃)
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) : a₀ = 0 ∧ a₁ = 1 := by
  have ha₁ : a₁ ≠ 0 := by
    rintro rfl
    apply h₁₂
    rw [h₁, h₂]
    ring
  have hd₁₂ : d₁ - d₂ ≠ 0 := fun h ↦ h₁₂ (by rw [h₁, h₂, sub_eq_zero.mp h])
  have hd₁₃ : d₁ - d₃ ≠ 0 := fun h ↦ h₁₃ (by rw [h₁, h₃, sub_eq_zero.mp h])
  have hd₂₃ : d₂ - d₃ ≠ 0 := fun h ↦ h₂₃ (by rw [h₂, h₃, sub_eq_zero.mp h])
  -- The quadratic `q(a₀ + a₁ x) - a₁³ q(x)` vanishes at `d₁, d₂, d₃`.
  have E (c d : K) (hc : qPoly c = 0) (hd : qPoly d = 0) (h : c = a₀ + a₁ * d) :
      (24 * a₀ * a₁ ^ 2 - 8 * a₁ ^ 2 + 8 * a₁ ^ 3) * d ^ 2 +
        (24 * a₀ ^ 2 * a₁ - 16 * a₀ * a₁) * d + (8 * a₀ ^ 3 - 8 * a₀ ^ 2 + 1 - a₁ ^ 3) = 0 := by
    subst h
    unfold qPoly at hc hd
    linear_combination hc - a₁ ^ 3 * hd
  have E₁ := E c₁ d₁ hc₁ hd₁ h₁
  have E₂ := E c₂ d₂ hc₂ hd₂ h₂
  have E₃ := E c₃ d₃ hc₃ hd₃ h₃
  have hAB₁₂ : (24 * a₀ * a₁ ^ 2 - 8 * a₁ ^ 2 + 8 * a₁ ^ 3) * (d₁ + d₂) +
      (24 * a₀ ^ 2 * a₁ - 16 * a₀ * a₁) = 0 := by
    apply mul_left_cancel₀ hd₁₂
    linear_combination E₁ - E₂
  have hAB₁₃ : (24 * a₀ * a₁ ^ 2 - 8 * a₁ ^ 2 + 8 * a₁ ^ 3) * (d₁ + d₃) +
      (24 * a₀ ^ 2 * a₁ - 16 * a₀ * a₁) = 0 := by
    apply mul_left_cancel₀ hd₁₃
    linear_combination E₁ - E₃
  have hA : 24 * a₀ * a₁ ^ 2 - 8 * a₁ ^ 2 + 8 * a₁ ^ 3 = 0 := by
    apply mul_left_cancel₀ hd₂₃
    linear_combination hAB₁₂ - hAB₁₃
  have hB : 24 * a₀ ^ 2 * a₁ - 16 * a₀ * a₁ = 0 := by
    linear_combination hAB₁₂ - (d₁ + d₂) * hA
  have hC : 8 * a₀ ^ 3 - 8 * a₀ ^ 2 + 1 - a₁ ^ 3 = 0 := by
    linear_combination E₁ - d₁ ^ 2 * hA - d₁ * hB
  have h3 : 3 * a₀ - 1 + a₁ = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha₁)
    linear_combination hA / 8
  have h4 : a₀ * (3 * a₀ - 2) = 0 := by
    apply mul_left_cancel₀ ha₁
    linear_combination hB / 8
  rcases mul_eq_zero.mp h4 with h0 | h0
  · exact ⟨h0, by linear_combination h3 - 3 * h0⟩
  · exfalso
    have ha₀ : a₀ = 2 / 3 := by linear_combination h0 / 3
    have ha₁' : a₁ = -1 := by linear_combination h3 - h0
    rw [ha₀, ha₁'] at hC
    norm_num at hC

variable {F : Type*} [Field F] [Algebra ℂ F]

namespace Model

variable {s w : F} (m : Model s w)

include m

/-! ### The four places with `ℓ(4 Q) = 3` -/

/-- The divisor of `s - c` is `4 Z_c - 4 P₁`. -/
theorem four_zeroPlace_sub_principal {c : ℂ} (hc : qPoly c = 0) :
    ((4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint (m.zeroPlace hc) : Divisor ℂ F) -
      Divisor.principal m.hF (Units.mk0 (s - algebraMap ℂ F c) (m.transcendental_sub c).ne_zero) =
        m.H := by
  classical
  apply AlgebraicGeometry.WeilDivisor.ext
  intro Q
  rw [AlgebraicGeometry.WeilDivisor.coeff_sub, Divisor.coeff_principal, Units.val_mk0,
    AlgebraicGeometry.WeilDivisor.coeff_zsmul, coeff_ofPoint_eq_ite, m.coeff_H]
  by_cases hP : Q = m.polePlace
  · rw [ite_eq_left hP, hP, ite_eq_right (m.zeroPlace_ne_polePlace hc).symm, m.ord_sub_polePlace]
    norm_num
  · rw [ite_eq_right hP]
    by_cases hZ : Q = m.zeroPlace hc
    · rw [ite_eq_left hZ, hZ, m.ord_sub_zeroPlace]
      norm_num
    · rw [ite_eq_right hZ, m.ord_sub_of_ne hP hc hZ]
      norm_num

theorem dim_four_polePlace :
    Divisor.dim ((4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint m.polePlace : Divisor ℂ F) = 3 :=
  m.dim_H

theorem dim_four_zeroPlace {c : ℂ} (hc : qPoly c = 0) :
    Divisor.dim ((4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint (m.zeroPlace hc) : Divisor ℂ F) =
      3 := by
  rw [← Divisor.dim_sub_principal m.hF
    (Units.mk0 (s - algebraMap ℂ F c) (m.transcendental_sub c).ne_zero),
    m.four_zeroPlace_sub_principal hc, m.dim_H]

/-- An automorphism maps a place `Q` with `ℓ(4 Q) = 3` to the pole of `s` or to a place over a
root of the cubic. -/
theorem smul_eq_polePlace_or (σ : F ≃ₐ[ℂ] F) {Q : Place ℂ F}
    (hQ : Divisor.dim ((4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q : Divisor ℂ F) = 3) :
    σ • Q = m.polePlace ∨ ∃ (c : ℂ) (hc : qPoly c = 0), σ • Q = m.zeroPlace hc := by
  apply m.eq_ramified_of_three_le_dim
  have h : ((4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint (σ • Q) : Divisor ℂ F) =
      σ • ((4 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q : Divisor ℂ F) := by
    rw [smul_comm, AlgebraicGeometry.WeilDivisor.smul_ofPoint]
  rw [h, Divisor.dim_smul, hQ]

/-! ### Lines with contact of order two at a ramified zero -/

/-- A section `α + β s + γ w` vanishing to order two at the place over a root `c` of the cubic has
`γ = 0` and vanishes at `s = c`. -/
theorem line_at_zeroPlace {c : ℂ} (hc : qPoly c = 0) {α β γ : ℂ}
    (h : Vanish (m.zeroPlace hc) 2
      (algebraMap ℂ F α + algebraMap ℂ F β * s + algebraMap ℂ F γ * w)) :
    γ = 0 ∧ α + β * c = 0 := by
  have ht : Vanish (m.zeroPlace hc) 4 (s - algebraMap ℂ F c) :=
    Or.inr (m.ord_sub_zeroPlace hc).ge
  have hw : Vanish (m.zeroPlace hc) 1 w := Or.inr (m.ord_w_zeroPlace hc).ge
  have hβ : Vanish (m.zeroPlace hc) 4 (algebraMap ℂ F β * (s - algebraMap ℂ F c)) :=
    (vanish_zero_algebraMap β).zero_mul_left ht
  have hsplit : algebraMap ℂ F α + algebraMap ℂ F β * s + algebraMap ℂ F γ * w =
      algebraMap ℂ F (α + β * c) +
        (algebraMap ℂ F β * (s - algebraMap ℂ F c) + algebraMap ℂ F γ * w) := by
    rw [map_add, map_mul]
    ring
  rw [hsplit] at h
  have hrest : Vanish (m.zeroPlace hc) 1
      (algebraMap ℂ F β * (s - algebraMap ℂ F c) + algebraMap ℂ F γ * w) :=
    (hβ.mono (by norm_num)).add ((vanish_zero_algebraMap γ).zero_mul_left hw)
  have h0 : α + β * c = 0 := eq_zero_of_vanish_algebraMap_add hrest (h.mono (by norm_num))
  rw [h0, map_zero, zero_add] at h
  have hγ : Vanish (m.zeroPlace hc) (1 + 1) (w * algebraMap ℂ F γ) := by
    have e : w * algebraMap ℂ F γ =
        (algebraMap ℂ F β * (s - algebraMap ℂ F c) + algebraMap ℂ F γ * w) -
          algebraMap ℂ F β * (s - algebraMap ℂ F c) := by ring
    rw [e]
    exact (h.sub (hβ.mono (by norm_num))).mono (by norm_num)
  exact ⟨eq_zero_of_vanish_algebraMap (hγ.of_mul_left (m.ord_w_zeroPlace hc)), h0⟩

/-! ### The stabilizer of the pole -/

/-- An automorphism fixing the pole of `s` fixes `s`. -/
theorem apply_s_of_smul_polePlace {σ : F ≃ₐ[ℂ] F} (hσ : σ • m.polePlace = m.polePlace) :
    σ s = s := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ℂ) (by norm_num : 0 < 2)
  have hH : σ • m.H = m.H := by
    rw [H, smul_comm, AlgebraicGeometry.WeilDivisor.smul_ofPoint, hσ]
  have hmem : σ s ∈ riemannRochSpace m.H := by
    have := (mem_riemannRochSpace_smul_iff σ m.H).mpr m.s_mem_H
    rwa [hH] at this
  obtain ⟨a, ha⟩ := m.exists_eq_of_mem_H hmem
  have key : ∀ (c : ℂ) (hc : qPoly c = 0),
      a 2 = 0 ∧ ∃ d : ℂ, qPoly d = 0 ∧ c = a 0 + a 1 * d := by
    intro c hc
    rcases m.smul_eq_polePlace_or σ (m.dim_four_zeroPlace hc) with h | ⟨d, hd, h⟩
    · exfalso
      rw [← hσ] at h
      exact m.zeroPlace_ne_polePlace hc (smul_left_cancel σ h)
    · have hord : (m.zeroPlace hd).ord (σ (s - algebraMap ℂ F c)) = 4 := by
        rw [← h, Place.ord_smul_apply, m.ord_sub_zeroPlace hc]
      have hexp : σ (s - algebraMap ℂ F c) = algebraMap ℂ F (a 0 - c) +
          algebraMap ℂ F (a 1) * s + algebraMap ℂ F (a 2) * w := by
        rw [map_sub, AlgEquiv.commutes, ha, map_sub]
        ring
      rw [hexp] at hord
      obtain ⟨h2, h0⟩ := m.line_at_zeroPlace hd (Or.inr (by rw [hord]; norm_num))
      exact ⟨h2, d, hd, by linear_combination -h0⟩
  obtain ⟨h2, d₁, hd₁, e₁⟩ := key _ qPoly_half
  obtain ⟨-, d₂, hd₂, e₂⟩ := key _ (qPoly_root₃ hr)
  obtain ⟨-, d₃, hd₃, e₃⟩ := key _ (qPoly_root₄ hr)
  obtain ⟨h0, h1⟩ := affine_eq_id qPoly_half (qPoly_root₃ hr) (qPoly_root₄ hr) hd₁ hd₂ hd₃
    e₁ e₂ e₃ (root_ne₂₃ hr).symm (root_ne₂₄ hr).symm (root_ne₃₄ hr).symm
  rw [ha, h0, h1, h2]
  simp

omit m in
/-- An automorphism fixing `s` fixes the rational subfield `ℂ(s)`. -/
theorem mem_fixingSubgroup_of_apply_eq {σ : F ≃ₐ[ℂ] F} (h : σ s = s) :
    σ ∈ ℂ⟮s⟯.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  let E : IntermediateField ℂ F :=
    (AlgHom.equalizer (σ : F →ₐ[ℂ] F) (AlgHom.id ℂ F)).toIntermediateField (fun x hx ↦ by
      rw [AlgHom.mem_equalizer] at hx ⊢
      simp only [AlgHom.coe_id, id_eq] at hx ⊢
      rw [map_inv₀, hx])
  have hle : ℂ⟮s⟯ ≤ E := IntermediateField.adjoin_simple_le_iff.mpr h
  exact fun x hx ↦ hle hx

/-! ### The bound -/

theorem finite_algEquiv : Finite (F ≃ₐ[ℂ] F) :=
  finite_algEquiv_of_two_le_genus m.hF m.hex (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [m.genus_eq_three']; norm_num)

/-- **A field with a model `w⁴ = 8s³ - 8s² + 1` has at most sixteen automorphisms.** -/
theorem card_algEquiv_le : Nat.card (F ≃ₐ[ℂ] F) ≤ 16 := by
  classical
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ℂ) (by norm_num : 0 < 2)
  have hfin := m.finite_algEquiv
  have hfd := m.finiteDimensional
  have horb : (MulAction.orbit (F ≃ₐ[ℂ] F) m.polePlace).ncard ≤ 4 := by
    have hsub : MulAction.orbit (F ≃ₐ[ℂ] F) m.polePlace ⊆ Set.range (m.ramified hr) := by
      rintro _ ⟨σ, rfl⟩
      rcases m.smul_eq_polePlace_or σ m.dim_four_polePlace with h | ⟨c, hc, h⟩
      · exact ⟨0, h.symm⟩
      · obtain ⟨i, hi⟩ := m.zeroPlace_mem_ramified hr hc
        exact ⟨i, (h.trans hi).symm⟩
    refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
    rw [Set.ncard_range_of_injective (m.ramified_injective hr), Nat.card_fin]
  have hSt : Nat.card (MulAction.stabilizer (F ≃ₐ[ℂ] F) m.polePlace) ≤ 4 := by
    have hle : MulAction.stabilizer (F ≃ₐ[ℂ] F) m.polePlace ≤ ℂ⟮s⟯.fixingSubgroup :=
      fun σ hσ ↦ mem_fixingSubgroup_of_apply_eq
        (m.apply_s_of_smul_polePlace (MulAction.mem_stabilizer_iff.mp hσ))
    have hN : Nat.card ℂ⟮s⟯.fixingSubgroup ≤ 4 := by
      rw [Nat.card_congr (IntermediateField.fixingSubgroupEquiv ℂ⟮s⟯).toEquiv,
        Nat.card_eq_fintype_card, ← m.finrank_eq_four]
      exact AlgEquiv.card_le
    exact (Subgroup.card_le_of_le hle).trans hN
  have h := Subgroup.index_mul_card (MulAction.stabilizer (F ≃ₐ[ℂ] F) m.polePlace)
  rw [MulAction.index_stabilizer] at h
  rw [← h]
  exact Nat.mul_le_mul horb hSt

end Model

end

end Paper60.X20ModelWork.CyclicCover
