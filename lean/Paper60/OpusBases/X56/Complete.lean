import Paper60.Row30.Quad
import Paper60.OpusBases.X56.Net

/-! # Completeness of the three quadrics through the canonical model of X₀(56)

The entries 00, 14 and 22 recover the coefficients of a net element. After subtracting it, a
putative relation among the products reduces to a linear combination of the twelve monomials in
`pairs`.
-/

namespace Paper60.OpusBases.X56
open Row30 (quad)
open Matrix
set_option autoImplicit false

variable {L : Type*} [Field L] [Algebra ℂ L]

set_option maxHeartbeats 600000 in
/-- Each linear combination of the three Hessians gives a relation. -/
theorem quad_net (x : Fin 5 → L) (hx : quadrics x) (t : V3) : quad (net t) x = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := hx
  simp [quad, net, H₁, H₂, H₃, Fin.sum_univ_succ]
  simp [Algebra.smul_def, map_ofNat]
  linear_combination algebraMap ℂ L (t 0) * h₁ + algebraMap ℂ L (t 1) * h₂ +
    algebraMap ℂ L (t 2) * h₃

private def coeff (A : M5) (k : Fin 12) : ℂ :=
  let i := (pairs k).1
  let j := (pairs k).2
  if i = j then A i j else A i j + A j i

set_option maxHeartbeats 900000 in
private theorem quad_pairs (A : M5) (hs : Aᵀ = A)
    (h₂ : A 1 4 = 0) (h₃ : A 0 0 = 0) (h₄ : A 2 2 = 0) (x : Fin 5 → L) :
    quad A x = ∑ k, coeff A k • (x (pairs k).1 * x (pairs k).2) := by
  have ht (i j : Fin 5) : A j i = A i j := congrArg (fun M : M5 => M i j) hs
  have h₂' := (ht 1 4).trans h₂
  simp [quad, coeff, pairs, Algebra.smul_def, Fin.sum_univ_succ, h₂, h₃, h₄, h₂']
  ring

private theorem eq_zero_of_coeff (A : M5) (hs : Aᵀ = A)
    (h₂ : A 1 4 = 0) (h₃ : A 0 0 = 0) (h₄ : A 2 2 = 0)
    (hc : ∀ k, coeff A k = 0) : A = 0 := by
  have ht (i j : Fin 5) : A j i = A i j := congrArg (fun M : M5 => M i j) hs
  have hpair (k : Fin 12) : A (pairs k).1 (pairs k).2 = 0 := by
    have h := hc k
    simp only [coeff] at h
    split at h
    · exact h
    · rw [ht (pairs k).1 (pairs k).2, ← two_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have covers : ∀ i j : Fin 5, i ≤ j →
      ((i = 1 ∧ j = 4) ∨ (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2)) ∨ ∃ k, pairs k = (i, j) := by decide
  have hupper (i j : Fin 5) (hij : i ≤ j) : A i j = 0 := by
    rcases covers i j hij with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨k, hk⟩
    · exact h₂
    · exact h₃
    · exact h₄
    · simpa only [hk] using hpair k
  ext i j
  rcases le_total i j with hij | hji
  · exact hupper i j hij
  · exact (ht j i).trans (hupper j i hji)

/-- Read off the coordinates of a member of the net. -/
noncomputable def params (E : M5) : V3 :=
  ![E 0 0, -(E 2 2 + E 1 4) / 2, (E 1 4 - E 2 2) / 2]

theorem params_net (t : V3) : params (net t) = t := by
  funext i
  fin_cases i <;> simp [params, net, H₁, H₂, H₃]
  ring

theorem net_symmetric (t : V3) : (net t)ᵀ = net t := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- With the twelve products in `pairs` independent, every symmetric relation is the unique net
element determined by its entries 00, 14 and 22. -/
theorem quad_complete (x : Fin 5 → L) (hx : quadrics x)
    (hli : LinearIndependent ℂ (fun a : Fin 12 => x (pairs a).1 * x (pairs a).2))
    (E : M5) (hs : Eᵀ = E) (he : quad E x = 0) :
    E = net (params E) := by
  let t : V3 := (params E)
  let A := E - net t
  have hsA : Aᵀ = A := by rw [show A = E - net t from rfl, transpose_sub, hs, net_symmetric]
  have h₂ : A 1 4 = 0 := by simp [A, net, t, params, H₁, H₂, H₃]; ring
  have h₃ : A 0 0 = 0 := by simp [A, net, t, params, H₁, H₂, H₃]
  have h₄ : A 2 2 = 0 := by simp [A, net, t, params, H₁, H₂, H₃]; ring
  have hq : quad A x = 0 := by
    have hsub : quad A x = quad E x - quad (net t) x := by
      simp only [A, quad, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [hsub, he, quad_net x hx, sub_zero]
  rw [quad_pairs A hsA h₂ h₃ h₄ x] at hq
  exact sub_eq_zero.mp (eq_zero_of_coeff A hsA h₂ h₃ h₄
    (Fintype.linearIndependent_iff.mp hli _ hq))

end Paper60.OpusBases.X56
