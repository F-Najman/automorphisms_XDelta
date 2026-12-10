import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import Mathlib.Data.Fin.VecNotation

/-!
# A degree bound from the leading monomials of the level-63 quadrics

Use the order of variables (x_2,ldots,x_8,x_1,x_9). The proposed
26 leading monomials exclude all but 16 exponent patterns in the first
seven variables. In each degree (n), each pattern allows at most
(n+1) pairs of remaining exponents.
-/

namespace Paper60.Level63

open MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Leading exponents for the projection on the first and ninth original coordinates. -/
def projectionLeading : Fin 26 → Fin 9 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 4, 0, 0],
  ![1, 0, 0, 0, 0, 0, 2, 0, 0],
  ![0, 1, 0, 0, 0, 0, 2, 0, 0],
  ![0, 0, 1, 0, 0, 0, 2, 0, 0],
  ![0, 0, 0, 0, 1, 0, 2, 0, 0],
  ![2, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 2, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 2, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 1, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 1, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 1, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 1, 1, 0, 0]]

private def seedExponent (a : (Fin 6 → Bool) × Fin 4) (j : Fin 9) : ℕ :=
  if h : j.val < 6 then (a.1 ⟨j.val, h⟩).toNat
  else if j = 6 then a.2.val else 0

private def Seed :=
  {a : (Fin 6 → Bool) × Fin 4 //
    ∀ q : Fin 26, ¬ (∀ j : Fin 9, projectionLeading q j ≤ seedExponent a j)}

private instance : Fintype Seed := Fintype.subtype
  (Finset.univ.filter fun a : (Fin 6 → Bool) × Fin 4 ↦
    ∀ q : Fin 26, ¬ (∀ j : Fin 9, projectionLeading q j ≤ seedExponent a j))
  (by intro a; simp)

private theorem seed_card : Nat.card Seed = 16 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- Every homogeneous piece has dimension at most (16(n+1)) once the
26 specified monomials occur as initial monomials of the homogeneous ideal.
A full Gröbner basis comparison is unnecessary for this estimate. -/
theorem finrank_projection_le {K : Type*} [Field K]
    (m : MonomialOrder (Fin 9)) (I : Ideal (MvPolynomial (Fin 9) K))
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule K (fun _ : Fin 9 ↦ (1 : ℕ))))
    (leading : ∀ q : Fin 26, ∃ p ∈ I, p ≠ 0 ∧
      ∀ j : Fin 9, m.degree p j = projectionLeading q j) (n : ℕ) :
    Module.finrank K ((weightedHomogeneousSubmodule K (fun _ : Fin 9 ↦ (1 : ℕ)) n).map
      (Ideal.Quotient.mkₐ K I).toLinearMap) ≤ 16 * (n + 1) := by
  rw [m.finrank_map_weightedHomogeneousSubmodule hI n]
  let S := ↥(m.standardMonomials I ∩ {c | Finsupp.weight (fun _ : Fin 9 ↦ (1 : ℕ)) c = n})
  change Nat.card S ≤ _
  have avoid (a : S) (q : Fin 26) : ¬ ∀ j : Fin 9, projectionLeading q j ≤ a.val j := by
    obtain ⟨p, hp, hnz, hj⟩ := leading q
    intro h
    apply a.property.1 p hp hnz
    exact fun j ↦ hj j ▸ h j
  have sq : ∀ j : Fin 6, ∃ q : Fin 26,
      ∀ i : Fin 9, projectionLeading q i = if i.val = j.val then 2 else 0 := by
    decide +kernel
  have b6 (a : S) (j : Fin 6) : a.val ⟨j.val, by omega⟩ < 2 := by
    obtain ⟨q, hq⟩ := sq j
    by_contra hb
    apply avoid a q
    intro i
    rw [hq]
    split_ifs with h
    · have he : i = ⟨j.val, by omega⟩ := Fin.ext h
      rw [he]
      omega
    · exact Nat.zero_le _
  have b7 (a : S) : a.val 6 < 4 := by
    by_contra hb
    apply avoid a 0
    intro i
    fin_cases i <;> simp [projectionLeading]; omega
  let seed : S → (Fin 6 → Bool) × Fin 4 :=
    fun a ↦ (fun j ↦ decide (a.val ⟨j.val, by omega⟩ = 1), ⟨a.val 6, b7 a⟩)
  have he (a : S) (j : Fin 9) (hj : j.val < 7) : seedExponent (seed a) j = a.val j := by
    by_cases h : j.val < 6
    · have hh := b6 a (⟨j.val, h⟩ : Fin 6)
      dsimp [seedExponent, seed]
      rw [dite_eq_left h]
      by_cases h1 : a.val j = 1
      · simp [h1]
      · have : a.val j = 0 := by
          change a.val j < 2 at hh
          omega
        simp [this]
    · have hj6 : j = 6 := Fin.ext (by omega)
      subst j
      simp [seedExponent, seed]
  have hz : ∀ (q : Fin 26) (j : Fin 9), 7 ≤ j.val → projectionLeading q j = 0 := by
    decide +kernel
  let pack : S → Seed := fun a ↦ ⟨seed a, fun q h ↦ avoid a q fun j ↦ by
    by_cases hj : j.val < 7
    · simpa only [he a j hj] using h j
    · rw [hz q j (by omega)]
      exact Nat.zero_le _⟩
  have sumEq (a : S) : ∑ j : Fin 9, a.val j = n := by
    have := a.property.2
    simpa [Finsupp.weight_eq_sum] using this
  have freeBound (a : S) : a.val 7 < n + 1 := by
    have h : a.val 7 ≤ ∑ j : Fin 9, a.val j :=
      Finset.single_le_sum (f := fun j ↦ a.val j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    rw [sumEq a] at h
    omega
  let f : S → Seed × Fin (n + 1) := fun a ↦ (pack a, ⟨a.val 7, freeBound a⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have hs : seed a = seed b := congrArg (fun z : Seed × Fin (n+1) ↦ z.1.val) hab
    have h7 : a.val 7 = b.val 7 := congrArg (fun z : Seed × Fin (n+1) ↦ z.2.val) hab
    have first (j : Fin 9) (hj : j ≠ 8) : a.val j = b.val j := by
      by_cases hsmall : j.val < 7
      · exact (he a j hsmall).symm.trans ((congrArg (fun s ↦ seedExponent s j) hs).trans
          (he b j hsmall))
      · have hj8 : j.val ≠ 8 := fun h ↦ hj (Fin.ext h)
        have hje : j = 7 := Fin.ext (by omega)
        simpa [hje] using h7
    have hsum : ∑ j ∈ (Finset.univ : Finset (Fin 9)).erase 8, a.val j =
        ∑ j ∈ (Finset.univ : Finset (Fin 9)).erase 8, b.val j :=
      Finset.sum_congr rfl fun j hj ↦ first j (Finset.mem_erase.mp hj).1
    have ha := Finset.sum_erase_add (Finset.univ : Finset (Fin 9))
      (fun j ↦ a.val j) (Finset.mem_univ (8 : Fin 9))
    have hb := Finset.sum_erase_add (Finset.univ : Finset (Fin 9))
      (fun j ↦ b.val j) (Finset.mem_univ (8 : Fin 9))
    rw [sumEq a] at ha
    rw [sumEq b] at hb
    apply Subtype.ext
    ext j
    by_cases hj : j = 8
    · subst j
      omega
    · exact first j hj
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by rw [Nat.card_prod, seed_card, Nat.card_fin])

end Paper60.Level63
