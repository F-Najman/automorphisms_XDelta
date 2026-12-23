import Paper60.OpusFour.Gap128
import Paper60.OpusFour.X128Modular

/-! # The full automorphism group of `X₀(128)`

`X₀(128)` has genus 9 and 128 modular automorphisms, and `#Aut ∈ {128, 384}`
(`X0Batch.X0_128_candidates`). Here 384 is excluded, following the proof for Table 1, row 39
(`NearHurwitzWork/Row39Full.lean`) on the ordinary curve.

Suppose `#Aut = 384`, let `A = Aut(X₀(128))` and `G ≤ A` the modular subgroup (order 128).

1. Riemann–Hurwitz with `2g - 2 = 16` forces the signature `(0; 2, 3, 8)` (`triple_384_16`).
   The translation `t` (order 8) fixes the cusp `∞`, so `e(∞) = 8`. The elliptic element `y`
   (order 4) fixes the image `x₁` of `(-1 + i)/16`, so `4 ∣ e(x₁) ∈ {2, 3, 8}` and `e(x₁) = 8`.
2. The index 8 occurs once in the signature (`triple_384_16_once`), so `y = a tᵏ a⁻¹` for some
   `a ∈ A` (`exists_conj_pow_of_branch`), and comparing orders `y² = a t⁴ a⁻¹`.
3. `t⁴` commutes with the 64 modular elements `tⁱ uʲ`, while `y²` has five distinct conjugates
   under modular elements. `centralizer_gap` shows this is impossible in a group of order 384
   with a subgroup of order 128.

So `#Aut = 128` and every automorphism is modular. -/

namespace Paper60.OpusFour.X128

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Paper60.NearHurwitzWork Paper60.X0Batch

noncomputable instance finiteFieldAut : Finite (X0Batch.K0 128 ≃ₐ[ℂ] X0Batch.K0 128) :=
  finite_fieldAut genus128 (by norm_num)

noncomputable instance finiteAut : Finite (Analytic.Aut H) :=
  finite_aut genus128 (by norm_num)

theorem two_genus_sub_two : 2 * (genus ℂ (X0Batch.K0 128) : ℚ) - 2 = 16 := by
  rw [k_genus genus128]
  norm_num

/-- **If `#Aut = 384`, the signature is `(0; 2, 3, 8)`.** -/
theorem ramificationIdx_of_384 (h384 : Nat.card (Analytic.Aut H) = 384)
    (P : Place ℂ (X0Batch.K0 128))
    (hP : 1 < Place.ramificationIdx (IntermediateField.fixedField
      (⊤ : Subgroup (X0Batch.K0 128 ≃ₐ[ℂ] X0Batch.K0 128))) P) :
    Place.ramificationIdx (IntermediateField.fixedField
      (⊤ : Subgroup (X0Batch.K0 128 ≃ₐ[ℂ] X0Batch.K0 128))) P ∈ ([2, 3, 8] : List ℕ) := by
  rw [card_aut_eq_card_fieldAut] at h384
  obtain ⟨e, -, heS, hmem⟩ := branch_mem (X := X0Batch.X0 128) [2, 3, 8] D384 mem_D384
    triple_384_16 (by norm_num) (by norm_num) (by norm_num) h384 two_genus_sub_two
  exact heS _ (hmem P hP)

/-- A point fixed by an automorphism of order `4` or `8` has ramification index `8`. -/
theorem ramificationIdx_eq_eight_of_384 (h384 : Nat.card (Analytic.Aut H) = 384)
    (u : Analytic.Aut H) (x : X0Batch.X0 128) (hx : u x = x) (hu : 4 ∣ orderOf u) :
    Place.ramificationIdx (IntermediateField.fixedField
      (⊤ : Subgroup (X0Batch.K0 128 ≃ₐ[ℂ] X0Batch.K0 128))) (place x) = 8 := by
  have hd := PlaceStab.dvd_ramificationIdx_of_fixed u x hx
  have hpos : 0 < Place.ramificationIdx (IntermediateField.fixedField
      (⊤ : Subgroup (X0Batch.K0 128 ≃ₐ[ℂ] X0Batch.K0 128))) (place x) := by
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have h4 := Nat.le_of_dvd hpos (hu.trans hd)
  have hm := ramificationIdx_of_384 h384 (place x) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have h4d := hu.trans hd
  rcases hm with h | h | h <;> rw [h] at h4d <;> first | exact h | norm_num at h4d

/-- **If `#Aut = 384`, then `y²` is conjugate to `t⁴`.** -/
theorem yAut_sq_conj_of_384 (h384 : Nat.card (Analytic.Aut H) = 384) :
    ∃ a : Analytic.Aut H, yAut ^ 2 = a * tAut ^ 4 * a⁻¹ := by
  have hcard : Nat.card (X0Batch.K0 128 ≃ₐ[ℂ] X0Batch.K0 128) = 384 := by
    rw [← card_aut_eq_card_fieldAut, h384]
  obtain ⟨a, k, hk⟩ := exists_conj_pow_of_branch (X := X0Batch.X0 128) D384 8 mem_D384
    triple_384_16_once (by norm_num) (by norm_num) (by norm_num) hcard two_genus_sub_two
    (by norm_num) tAut yAut x0 x1 tAut_x0 yAut_x1 orderOf_tAut
    (ramificationIdx_eq_eight_of_384 h384 tAut x0 tAut_x0 (by rw [orderOf_tAut]; norm_num))
    (ramificationIdx_eq_eight_of_384 h384 yAut x1 yAut_x1 (by rw [orderOf_yAut]))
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

/-- **`X₀(128)` does not have 384 automorphisms.** -/
theorem card_aut_ne_384 : Nat.card (Analytic.Aut H) ≠ 384 := by
  intro h384
  obtain ⟨a, ha⟩ := yAut_sq_conj_of_384 h384
  have hG : Nat.card (Analytic.modularAutSubgroup H) = 128 := modular128
  exact centralizer_gap h384 (Analytic.modularAutSubgroup H) hG (tAut ^ 4) (yAut ^ 2) a ha
    (by rw [card_fz_index]; norm_num) fz fz_injective fz_isModular fz_comm
    (le_of_eq card_gc_index.symm) gc gc_isModular gc_conj_injective

end Paper60.OpusFour.X128

namespace Paper60.OpusFour

open Paper60.X0Batch

/-- **`X₀(128)` has exactly 128 automorphisms.** -/
theorem X0_128_card_aut : Nat.card (Analytic.Aut (gammaDelta 128 ⊤)) = 128 :=
  X0_128_candidates.resolve_right X128.card_aut_ne_384

/-- **The full automorphism group of `X₀(128)`**: genus 9, exactly 128 automorphisms, all
modular. -/
theorem X0_128_full_aut : Full 128 9 128 :=
  X0_128_full_of_card X0_128_card_aut

/-- Every automorphism of `X₀(128)` is modular. -/
theorem X0_128_all_modular (u : Analytic.Aut (gammaDelta 128 ⊤)) : Analytic.IsModular u :=
  X0_128_full_aut.2.2 u

end Paper60.OpusFour

#print axioms Paper60.OpusFour.X128.card_aut_ne_384
#print axioms Paper60.OpusFour.X0_128_card_aut
#print axioms Paper60.OpusFour.X0_128_full_aut
#print axioms Paper60.OpusFour.X0_128_all_modular
