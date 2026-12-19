import Paper60.OpusBases.T1R5.TensorData
import Paper60.OpusBases.X38.Tensor

/-! # Quadratic and cubic forms through a point of the canonical curve of `X_Δ(26)` (Table 1, row 5)

The forms `quad`, `cub`, the action `act` of a matrix and the substitution lemmas `quad_subst`,
`cub_subst` are the generic ones of `X38/Tensor.lean`.

`quad_complete`, `cubic_complete`: if the nine products of `pairs` and the fifteen products of
`triples` of `r₀, …, r₃` are linearly independent and `Q(r) = C(r) = 0`, then every quadratic form
vanishing at `r` is a multiple of `Q` and every cubic form vanishing at `r` is `ℓ·Q + λ·C`
(`Q = Split.Qf`, `C = Split.Cf` the canonical quadric and cubic of `X_Δ(26)`; the cubic reduction of
`TensorData` is scaled by `cubScale = 5`). -/

namespace Paper60.OpusBases.T1R5

open Split
open Paper60.OpusBases.X38 (quad cub)

section map

variable {B B' : Type*} [CommRing B] [CommRing B']

theorem qrho_map (f : B →+* B') (q : Fin 4 × Fin 4 → B) (a : Fin 9) :
    qrho (fun p ↦ f (q p)) a = f (qrho q a) := by
  fin_cases a <;> simp [qrho, qlam, map_ofNat]

theorem crho_map (f : B →+* B') (q : Fin 4 × Fin 4 × Fin 4 → B) (a : Fin 15) :
    crho (fun p ↦ f (q p)) a = f (crho q a) := by
  fin_cases a <;> simp [crho, cl0, cl1, cl2, cl3, clam, map_ofNat]

end map

section tensor

variable {A : Type*} [CommRing A] [Algebra ℂ A]

variable (r : Fin 4 → A)

/-- A quadratic form vanishing at `r` is a multiple of `Q`. -/
theorem quad_complete
    (hind : LinearIndependent ℂ (fun a : Fin 9 ↦ r (pairs a).1 * r (pairs a).2))
    (hQ : Qf (r 0) (r 1) (r 2) (r 3) = 0) (q : Fin 4 × Fin 4 → ℂ) (h : quad q r = 0) :
    ∃ lam : ℂ, ∀ x : Fin 4 → ℂ, quad q x = lam * Qf (x 0) (x 1) (x 2) (x 3) := by
  have h1 : ∑ p : Fin 4 × Fin 4, algebraMap ℂ A (q p) * (r p.1 * r p.2) = 0 := by
    simpa only [quad, Algebra.smul_def] using h
  rw [quad_decomp (fun p ↦ algebraMap ℂ A (q p)) r, hQ, mul_zero, zero_add] at h1
  have h2 : ∑ a : Fin 9, qrho q a • (r (pairs a).1 * r (pairs a).2) = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Algebra.smul_def, qrho_map]
  have h3 := Fintype.linearIndependent_iff.mp hind (qrho q) h2
  refine ⟨qlam q, fun x ↦ ?_⟩
  have h4 := quad_decomp q x
  simp only [h3, zero_mul, Finset.sum_const_zero, add_zero] at h4
  simpa only [quad, smul_eq_mul] using h4

/-- A cubic form vanishing at `r` is `ℓ·Q + λ·C`. -/
theorem cubic_complete
    (hind : LinearIndependent ℂ
      (fun a : Fin 15 ↦ r (triples a).1 * r (triples a).2.1 * r (triples a).2.2))
    (hQ : Qf (r 0) (r 1) (r 2) (r 3) = 0) (hC : Cf (r 0) (r 1) (r 2) (r 3) = 0)
    (q : Fin 4 × Fin 4 × Fin 4 → ℂ) (h : cub q r = 0) :
    ∃ (l0 l1 l2 l3 lam : ℂ), ∀ x : Fin 4 → ℂ,
      cub q x = (l0 * x 0 + l1 * x 1 + l2 * x 2 + l3 * x 3) * Qf (x 0) (x 1) (x 2) (x 3) +
        lam * Cf (x 0) (x 1) (x 2) (x 3) := by
  have h1 : ∑ p : Fin 4 × Fin 4 × Fin 4, algebraMap ℂ A (q p) * (r p.1 * r p.2.1 * r p.2.2) =
      0 := by
    simpa only [cub, Algebra.smul_def] using h
  have h1' : (cubScale : A) *
      ∑ p : Fin 4 × Fin 4 × Fin 4, algebraMap ℂ A (q p) * (r p.1 * r p.2.1 * r p.2.2) = 0 := by
    rw [h1, mul_zero]
  rw [cub_decomp (fun p ↦ algebraMap ℂ A (q p)) r, hQ, hC, mul_zero, mul_zero, zero_add,
    zero_add] at h1'
  have h2 : ∑ a : Fin 15, crho q a • (r (triples a).1 * r (triples a).2.1 * r (triples a).2.2) =
      0 := by
    rw [← h1']
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Algebra.smul_def, crho_map]
  have h3 := Fintype.linearIndependent_iff.mp hind (crho q) h2
  have hD : (cubScale : ℂ) ≠ 0 := by norm_num [cubScale]
  refine ⟨cl0 q / cubScale, cl1 q / cubScale, cl2 q / cubScale, cl3 q / cubScale,
    clam q / cubScale, fun x ↦ ?_⟩
  have h4 := cub_decomp q x
  simp only [h3, zero_mul, Finset.sum_const_zero, add_zero] at h4
  have hcub : cub q x = ∑ p : Fin 4 × Fin 4 × Fin 4, q p * (x p.1 * x p.2.1 * x p.2.2) := by
    simp only [cub, smul_eq_mul]
  have e : ∑ p : Fin 4 × Fin 4 × Fin 4, q p * (x p.1 * x p.2.1 * x p.2.2) =
      ((cl0 q * x 0 + cl1 q * x 1 + cl2 q * x 2 + cl3 q * x 3) * Qf (x 0) (x 1) (x 2) (x 3) +
        clam q * Cf (x 0) (x 1) (x 2) (x 3)) / cubScale := by
    rw [eq_div_iff hD, mul_comm, h4]
  rw [hcub, e]
  ring

end tensor

end Paper60.OpusBases.T1R5
