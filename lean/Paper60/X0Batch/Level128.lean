import Paper60.X0Batch.Basic
import Paper60.NearHurwitzWork.Exclude

/-! # `X₀(128)`: genus nine and two candidate orders

`X₀(128)` has genus 9 (index 192, no elliptic points, 16 cusps) and 128 modular automorphisms
(`modular128`, `h = 8`).

* The Hurwitz gap gives `#Aut = 84 · 8 = 672` or `#Aut ≤ 48 · 8 = 384`.
* `128 ∣ #Aut` excludes 672 and leaves 128, 256 and 384.
* The branch-data check `NearHurwitzWork.triple_256_16` excludes 256, as for `X₀(96)`.

So `#Aut ∈ {128, 384}` (`X0_128_candidates`), and every automorphism is modular exactly when the
order is 128 (`all_modular_iff`). Excluding 384 remains open: the parabolic element of order 8
fixing a cusp only gives `#Aut ≤ 384` through the fixed-point bound. -/

namespace Paper60.X0Batch

open TauCeti TauCeti.RiemannSurface MeromorphicFunction CongruenceSubgroup
open NormalizerLean NearHurwitzWork

/-- **`X₀(128)` has genus 9.** -/
theorem genus128 : Analytic.genus (gammaDelta 128 ⊤) = 9 := by
  apply genus_of_checks 128 9 192 0 0 16
  · have h := Gamma0_index_mul_prod_primeFactors (N := 128)
    rw [show (128 : ℕ).primeFactors = {2} by decide +kernel] at h
    simp at h
    omega
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · decide +kernel
  · decide

/-- **`#Aut(X₀(128)) ∈ {128, 384}`.** -/
theorem X0_128_candidates :
    Nat.card (Analytic.Aut (gammaDelta 128 ⊤)) = 128 ∨
    Nat.card (Analytic.Aut (gammaDelta 128 ⊤)) = 384 := by
  have := finite_fieldAut genus128 (by norm_num)
  have := finite_aut genus128 (by norm_num)
  have hk := k_genus genus128
  have gap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := K0 128)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [hk]; decide)
  rw [← card_aut_eq_card_fieldAut, hk] at gap
  have h256 : Nat.card (Analytic.Aut (gammaDelta 128 ⊤)) ≠ 256 := by
    rw [card_aut_eq_card_fieldAut]
    exact card_ne_of_nil (X := X0 128) Dv256 mem_Dv256 triple_256_16
      (by norm_num) (by norm_num) (by norm_num) (by rw [hk]; norm_num)
  have hd := modular_dvd_card_aut (N := 128)
  rw [modular128] at hd
  have hp : 0 < Nat.card (Analytic.Aut (gammaDelta 128 ⊤)) := Nat.card_pos
  obtain ⟨k, hk'⟩ := hd
  rw [hk'] at gap h256 hp ⊢
  have hk5 : k ≤ 5 := by omega
  interval_cases k <;> omega

/-- If `X₀(128)` has 128 automorphisms, they are all modular. -/
theorem X0_128_full_of_card (h : Nat.card (Analytic.Aut (gammaDelta 128 ⊤)) = 128) :
    Full 128 9 128 :=
  full_of_card_eq genus128 (by norm_num) modular128 h

/-- Every automorphism of `X₀(128)` is modular exactly when there are 128 of them. -/
theorem X0_128_all_modular_iff :
    (∀ a : Analytic.Aut (gammaDelta 128 ⊤), Analytic.IsModular a) ↔
      Nat.card (Analytic.Aut (gammaDelta 128 ⊤)) = 128 := by
  constructor
  · intro hm
    rw [← Nat.card_congr (Equiv.subtypeUnivEquiv hm), modular128]
  · intro h
    exact (X0_128_full_of_card h).2.2

end Paper60.X0Batch

#print axioms Paper60.X0Batch.genus128
#print axioms Paper60.X0Batch.X0_128_candidates
#print axioms Paper60.X0Batch.X0_128_full_of_card
#print axioms Paper60.X0Batch.X0_128_all_modular_iff
