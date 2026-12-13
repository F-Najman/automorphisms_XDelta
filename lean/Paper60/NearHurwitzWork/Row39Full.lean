import Paper60.NearHurwitzWork.Level128
import Paper60.NearHurwitzWork.Row39Group
import Paper60.NearHurwitzWork.Row39Orbit
import Paper60.NearHurwitzWork.Row39Modular

/-! # Table 1, row 39 (zero based): `X_Δ(128)`, `Δ = ⟨-1, 25, 127⟩` — the full statement

`Level128` shows `g = 17`, `256` modular automorphisms and `#Aut ∈ {256, 768}`, and that
`#Aut = 768` forces the signature `(0; 2, 3, 8)` with the cusp `∞` of ramification index `8`.
Here `768` is excluded.

Suppose `#Aut = 768` and let `A = Aut(X_Δ(128))`, `G ≤ A` the modular subgroup (order `256`).

1. The modular element `y` (`Row39Modular`, order `4`) fixes the image `x₁` of
   `τ₀ = (-1 + i)/16`, so `4 ∣ e(x₁) ∈ {2, 3, 8}` and `e(x₁) = 8 = e(∞)`.
2. The branch triple `(2, 3, 8)` contains `8` once, so `∞` and `x₁` lie over the same point of
   `X/A`, hence in one `A`-orbit; the stabilizer of `∞` has order `8` and contains `t` of order
   `8`, so the stabilizer of `x₁` is a conjugate of `⟨t⟩` (`Row39Orbit`).  Thus `y = a tᵏ a⁻¹`,
   and comparing orders, `y² = a t⁴ a⁻¹`.
3. `t⁴` commutes with `65` elements of `G`, so `|C_G(t⁴)| ≥ 128`, whereas `y²` has at least five
   `G`-conjugates.  This contradicts `[A : G] = 3` (`Row39Group`): `|C_A(y²)| = |C_A(t⁴)| ≥ 128`
   gives `|C_G(y²)| ≥ 768 / 18 > 42`, hence `≥ 64`, and at most four `G`-conjugates. -/

namespace Paper60.NearHurwitzWork.L128

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

/-- **If `#Aut = 768`, the image of `τ₀ = (-1 + i)/16` has ramification index `8`**: it is fixed
by the modular automorphism `y` of order four, and the indices are `2`, `3`, `8`. -/
theorem ramificationIdx_x1_of_768 (h768 : Nat.card (Analytic.Aut H) = 768) :
    Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (K128 ≃ₐ[ℂ] K128))) (place x1) = 8 := by
  have hd := PlaceStab.dvd_ramificationIdx_of_fixed yAut x1 yAut_x1
  rw [orderOf_yAut] at hd
  have hpos : 0 < Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (K128 ≃ₐ[ℂ] K128))) (place x1) := by
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have h4 := Nat.le_of_dvd hpos hd
  have hm := ramificationIdx_of_768 h768 (place x1) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h <;> rw [h] at hd <;> first | exact h | norm_num at hd

theorem triple_768_32_once : ∀ a ∈ D768, ∀ b ∈ D768, ∀ c ∈ D768,
    768 / a + 768 / b + 768 / c + 32 = 768 →
      ¬ (a = 8 ∧ b = 8) ∧ ¬ (a = 8 ∧ c = 8) ∧ ¬ (b = 8 ∧ c = 8) := by
  decide +kernel

/-- **If `#Aut = 768`, then `y²` is conjugate to `t⁴` in `Aut(X_Δ(128))`.** -/
theorem yAut_sq_conj_of_768 (h768 : Nat.card (Analytic.Aut H) = 768) :
    ∃ a : Analytic.Aut H, yAut ^ 2 = a * tAut ^ 4 * a⁻¹ := by
  have hcard : Nat.card (K128 ≃ₐ[ℂ] K128) = 768 := by rw [← card_aut_eq_card_fieldAut, h768]
  obtain ⟨a, k, hk⟩ := exists_conj_pow_of_branch (X := X128) D768 8 mem_D768 triple_768_32_once
    (by norm_num) (by norm_num) (by norm_num) hcard two_genus_sub_two (by norm_num)
    tAut yAut x0 x1 tAut_x0 yAut_x1 orderOf_tAut
    (ramificationIdx_x0_of_768 h768) (ramificationIdx_x1_of_768 h768)
  refine ⟨a, ?_⟩
  have hy4 : yAut ^ 4 = 1 := by
    rw [← orderOf_yAut]
    exact pow_orderOf_eq_one _
  have hy2 : yAut ^ 2 ≠ 1 := fun h ↦ by
    have := orderOf_dvd_of_pow_eq_one h
    rw [orderOf_yAut] at this
    norm_num at this
  rw [hk, conj_pow, conj_eq_one_iff, ← pow_mul] at hy4
  rw [hk, conj_pow, Ne, conj_eq_one_iff, ← pow_mul] at hy2
  have h1 : 8 ∣ k * 4 := by
    rw [← orderOf_tAut]
    exact orderOf_dvd_of_pow_eq_one hy4
  have h2 : ¬ 8 ∣ k * 2 := by
    rw [← orderOf_tAut]
    exact fun h ↦ hy2 (orderOf_dvd_iff_pow_eq_one.mp h)
  have h3 : k * 2 % 8 = 4 := by omega
  rw [hk, conj_pow, ← pow_mul, ← pow_mod_orderOf tAut (k * 2), orderOf_tAut, h3]

/-- **`X_Δ(128)` does not have `768` automorphisms.** -/
theorem card_aut_ne_768 : Nat.card (Analytic.Aut H) ≠ 768 := by
  intro h768
  obtain ⟨a, ha⟩ := yAut_sq_conj_of_768 h768
  have hG : Nat.card (Analytic.modularAutSubgroup H) = 256 := modular_card
  exact false_of_conj_centralizer_gap h768 (Analytic.modularAutSubgroup H) hG
    (tAut ^ 4) (yAut ^ 2) a ha
    (le_of_eq card_fz_index.symm) fz fz_injective fz_isModular fz_comm
    (le_of_eq card_gc_index.symm) gc gc_isModular gc_conj_injective

/-- **`#Aut(X_Δ(128)) = 256`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 256 :=
  card_aut_cases.resolve_right card_aut_ne_768

end Paper60.NearHurwitzWork.L128

namespace Paper60.NearHurwitzWork

/-- **Table 1, row 39**: `X_Δ(128)` with `Δ = ⟨−1, 25, 127⟩` has genus `17` and exactly `256`
automorphisms, all of them modular. -/
theorem table1_row39_genus_full_aut :
    let r := NormalizerLean.Table1.entries (39 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 17 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 256 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) //
      Analytic.IsModular u} = 256 := L128.modular_card
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 256 := L128.card_aut
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L128.finiteAut
  refine ⟨L128.genus_H, heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60.NearHurwitzWork
