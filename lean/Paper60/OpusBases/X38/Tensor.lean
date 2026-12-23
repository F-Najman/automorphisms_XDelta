import Paper60.OpusBases.X38.TensorData

/-! # Quadratic and cubic forms through a point of the canonical curve of `X₀(38)`

Forms are given by coefficient tensors `q : Fin 4 × Fin 4 → ℂ`, `q : Fin 4 × Fin 4 × Fin 4 → ℂ`
and evaluated on vectors of a commutative `ℂ`-algebra (`quad`, `cub`). `quad_subst` and
`cub_subst` are the substitution of a linear change of coordinates.

`quad_complete`, `cubic_complete`: if the nine products of `pairs` and the fifteen products of
`triples` of `r₀, …, r₃` are linearly independent and `Q(r) = C(r) = 0`, then every quadratic form
vanishing at `r` is a multiple of `Q` and every cubic form vanishing at `r` is `ℓ·Q + λ·C`. -/

namespace Paper60.OpusBases.X38

open Split

section map

variable {B B' : Type*} [CommRing B] [CommRing B']

theorem qrho_map (f : B →+* B') (q : Fin 4 × Fin 4 → B) (a : Fin 9) :
    qrho (fun p ↦ f (q p)) a = f (qrho q a) := by
  fin_cases a <;> simp [qrho, qlam]

theorem crho_map (f : B →+* B') (q : Fin 4 × Fin 4 × Fin 4 → B) (a : Fin 15) :
    crho (fun p ↦ f (q p)) a = f (crho q a) := by
  fin_cases a <;> simp [crho, cl0, cl1, cl2, cl3, clam, map_ofNat]

end map

section tensor

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The quadratic form with coefficient tensor `q`. -/
def quad (q : Fin 4 × Fin 4 → ℂ) (x : Fin 4 → A) : A :=
  ∑ p : Fin 4 × Fin 4, q p • (x p.1 * x p.2)

/-- The cubic form with coefficient tensor `q`. -/
def cub (q : Fin 4 × Fin 4 × Fin 4 → ℂ) (x : Fin 4 → A) : A :=
  ∑ p : Fin 4 × Fin 4 × Fin 4, q p • (x p.1 * x p.2.1 * x p.2.2)

/-- A complex matrix acting on a vector. -/
def act (P : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → A) : Fin 4 → A := fun a ↦ ∑ i, P a i • x i

/-- The quadratic form `x ↦ q(Px)`. -/
def subst2 (q : Fin 4 × Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) : Fin 4 × Fin 4 → ℂ :=
  fun m ↦ ∑ p : Fin 4 × Fin 4, q p * (P p.1 m.1 * P p.2 m.2)

/-- The cubic form `x ↦ q(Px)`. -/
def subst3 (q : Fin 4 × Fin 4 × Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) :
    Fin 4 × Fin 4 × Fin 4 → ℂ :=
  fun m ↦ ∑ p : Fin 4 × Fin 4 × Fin 4, q p * (P p.1 m.1 * P p.2.1 m.2.1 * P p.2.2 m.2.2)

theorem quad_subst (q : Fin 4 × Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → A) :
    quad (subst2 q P) x = quad q (act P x) := by
  have key : ∀ a b : Fin 4, act P x a * act P x b =
      ∑ m : Fin 4 × Fin 4, (P a m.1 * P b m.2) • (x m.1 * x m.2) := by
    intro a b
    simp_rw [act, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Algebra.smul_def, map_mul]
    ring
  simp_rw [quad, subst2, key, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem cub_subst (q : Fin 4 × Fin 4 × Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → A) :
    cub (subst3 q P) x = cub q (act P x) := by
  have key : ∀ a b c : Fin 4, act P x a * act P x b * act P x c =
      ∑ m : Fin 4 × Fin 4 × Fin 4,
        (P a m.1 * P b m.2.1 * P c m.2.2) • (x m.1 * x m.2.1 * x m.2.2) := by
    intro a b c
    simp only [act]
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Algebra.smul_def, map_mul]
    ring
  simp_rw [cub, subst3, key, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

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
  rw [cub_decomp (fun p ↦ algebraMap ℂ A (q p)) r, hQ, hC, mul_zero, mul_zero, zero_add,
    zero_add] at h1
  have h2 : ∑ a : Fin 15, crho q a • (r (triples a).1 * r (triples a).2.1 * r (triples a).2.2) =
      0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Algebra.smul_def, crho_map]
  have h3 := Fintype.linearIndependent_iff.mp hind (crho q) h2
  refine ⟨cl0 q, cl1 q, cl2 q, cl3 q, clam q, fun x ↦ ?_⟩
  have h4 := cub_decomp q x
  simp only [h3, zero_mul, Finset.sum_const_zero, add_zero] at h4
  simpa only [cub, smul_eq_mul] using h4

end tensor

end Paper60.OpusBases.X38
