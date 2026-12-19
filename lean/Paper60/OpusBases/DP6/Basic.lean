import Mathlib

/-! # The toric sextic del Pezzo surface: coordinates, binomials, transport

Level-independent algebra for canonical curves of genus seven lying on the smooth toric sextic
del Pezzo surface `S ⊂ ℙ⁶` (X₀(100), and later X₀(80)).

* **Toric coordinates.** `z₀, …, z₆` with weights `wt i = (w1 i, w2 i)`: the centre `(0, 0)` and the
  hexagon vertices `(1,0), (1,1), (0,1), (−1,0), (−1,−1), (0,−1)` (indices `1, …, 6`, in cyclic
  order).
* **Binomials.** The quadratic part of the ideal of `S` is spanned by the nine binomials
  `z_a z_b − z_c z_d` with `wt a + wt b = wt c + wt d` (`binom`, `BZ`): `z₁z₄ = z₂z₅ = z₃z₆ = z₀²`
  (opposite vertices) and `z_{i}z_{i+2} = z₀ z_{i+1}` (vertices at distance two). Quadrics are
  stored as twice their symmetric matrices (`mon a b` is the matrix of `z_a z_b`, so that
  `qf (mon a b) x = 2 x_a x_b`).
* **Transport.** `Pres V A` says that `E ↦ Aᵀ E A` maps the space of quadrics `V` into itself; for an
  invertible `A` and finite-dimensional `V` this is a bijection of `V` (`Pres.inv`), and `A` maps the
  common zeros of `V` into themselves (`Pres.inZ`).
* **Torus restriction.** `Phi E k` is the coefficient of the `k`-th lattice point of twice the
  hexagon in the restriction of `E` to the torus; it vanishes on the binomials (`Phi_QS`).
* **Euler identity.** The diagonal weight matrices `D1, D2` satisfy `Dᵀ B + B D = u • B` on each
  binomial (`BZ_lie1`, `BZ_lie2`), hence `(D x) · (B x) = 0` on the zeros of the binomials.
-/

namespace Paper60.OpusBases.DP6

open Matrix Finset

/-! ### Weights and binomials -/

/-- First coordinate of the weights. -/
def w1 : Fin 7 → ℤ := ![0, 1, 1, 0, -1, -1, 0]

/-- Second coordinate of the weights. -/
def w2 : Fin 7 → ℤ := ![0, 0, 1, 1, 0, -1, -1]

/-- The weight of the coordinate `zᵢ`. -/
def wt (i : Fin 7) : ℤ × ℤ := (w1 i, w2 i)

theorem wt_injective : Function.Injective wt := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [wt, w1, w2]

/-- The weight of the monomial `zᵢ zⱼ`. -/
def wsum (i j : Fin 7) : ℤ × ℤ := (w1 i + w1 j, w2 i + w2 j)

/-- Twice the symmetric matrix of the monomial `z_a z_b`. -/
def mon (a b : Fin 7) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)

/-- The nine binomials `z_a z_b − z_c z_d`, as `((a, b), (c, d))`. -/
def binom : Fin 9 → (Fin 7 × Fin 7) × (Fin 7 × Fin 7) :=
  ![((1, 4), (0, 0)), ((2, 5), (0, 0)), ((3, 6), (0, 0)), ((1, 3), (0, 2)), ((2, 4), (0, 3)),
    ((3, 5), (0, 4)), ((4, 6), (0, 5)), ((1, 5), (0, 6)), ((2, 6), (0, 1))]

/-- Twice the symmetric matrix of the `l`-th binomial. -/
def BZ (l : Fin 9) : Matrix (Fin 7) (Fin 7) ℤ :=
  mon (binom l).1.1 (binom l).1.2 - mon (binom l).2.1 (binom l).2.2

/-- The weight of the `l`-th binomial. -/
def uB (l : Fin 9) : ℤ × ℤ := wsum (binom l).1.1 (binom l).1.2

theorem binom_homogeneous : ∀ l, wsum (binom l).2.1 (binom l).2.2 = uB l := by decide

/-- The binomial matrices over `ℂ`. -/
def B (l : Fin 9) : Matrix (Fin 7) (Fin 7) ℂ := (BZ l).map (Int.cast : ℤ → ℂ)

/-- The quadrics of the surface. -/
def QS : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ) := Submodule.span ℂ (Set.range B)

theorem B_mem_QS (l : Fin 9) : B l ∈ QS := Submodule.subset_span ⟨l, rfl⟩

theorem BZ_symm : ∀ l, (BZ l)ᵀ = BZ l := by decide

theorem B_symm (l : Fin 9) : (B l)ᵀ = B l := by
  rw [B, ← Matrix.transpose_map, BZ_symm]

/-! ### Quadratic forms -/

/-- The value `xᵀ M x` of the quadratic form with matrix `M`. -/
def qf (M : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → ℂ) : ℂ := x ⬝ᵥ (M *ᵥ x)

theorem qf_add (M N : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → ℂ) :
    qf (M + N) x = qf M x + qf N x := by
  simp [qf, add_mulVec, dotProduct_add]

theorem qf_smul (c : ℂ) (M : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → ℂ) :
    qf (c • M) x = c * qf M x := by
  simp [qf, smul_mulVec]

theorem qf_congr (A M : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → ℂ) :
    qf (Aᵀ * M * A) x = qf M (A *ᵥ x) := by
  simp only [qf, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem qf_smul_vec (c : ℂ) (M : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → ℂ) :
    qf M (c • x) = c ^ 2 * qf M x := by
  simp only [qf, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem mulVec_mon (a b : Fin 7) (x : Fin 7 → ℂ) (i : Fin 7) :
    ((mon a b).map (Int.cast : ℤ → ℂ) *ᵥ x) i =
      (if i = a then x b else 0) + (if i = b then x a else 0) := by
  simp only [mulVec, dotProduct, map_apply, mon, of_apply, Int.cast_add, apply_ite (Int.cast : ℤ → ℂ),
    Int.cast_one, Int.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    ite_and]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]

theorem qf_mon (a b : Fin 7) (x : Fin 7 → ℂ) :
    qf ((mon a b).map (Int.cast : ℤ → ℂ)) x = 2 * (x a * x b) := by
  simp only [qf, dotProduct, mulVec_mon, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem B_eq (l : Fin 9) : B l = (mon (binom l).1.1 (binom l).1.2).map (Int.cast : ℤ → ℂ) -
    (mon (binom l).2.1 (binom l).2.2).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [B, BZ]

/-- The value of the `l`-th binomial. -/
theorem qf_B (l : Fin 9) (x : Fin 7 → ℂ) :
    qf (B l) x = 2 * (x (binom l).1.1 * x (binom l).1.2 - x (binom l).2.1 * x (binom l).2.2) := by
  rw [B_eq, sub_eq_add_neg, ← neg_one_smul ℂ, qf_add, qf_smul, qf_mon, qf_mon]
  ring

/-- The nine binomial equations at a common zero of the binomials. -/
theorem binom_eqs {x : Fin 7 → ℂ} (h : ∀ l, qf (B l) x = 0) :
    x 1 * x 4 = x 0 ^ 2 ∧ x 2 * x 5 = x 0 ^ 2 ∧ x 3 * x 6 = x 0 ^ 2 ∧ x 1 * x 3 = x 0 * x 2 ∧
      x 2 * x 4 = x 0 * x 3 ∧ x 3 * x 5 = x 0 * x 4 ∧ x 4 * x 6 = x 0 * x 5 ∧
      x 1 * x 5 = x 0 * x 6 ∧ x 2 * x 6 = x 0 * x 1 := by
  have e (l : Fin 9) := h l
  simp only [qf_B] at e
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8
  simp [binom] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | linear_combination e0 | linear_combination e1 | linear_combination e2
    | linear_combination e3 | linear_combination e4 | linear_combination e5
    | linear_combination e6 | linear_combination e7 | linear_combination e8

/-! ### Transport of a space of quadrics -/

section Pres

variable {n : Type*} [Fintype n]

/-- `A` transports the space of quadrics `V`: `Aᵀ E A ∈ V` for `E ∈ V`. -/
def Pres (V : Submodule ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) : Prop :=
  ∀ E ∈ V, Aᵀ * E * A ∈ V

theorem Pres.mul {V : Submodule ℂ (Matrix n n ℂ)} {A A' : Matrix n n ℂ} (hA : Pres V A)
    (hA' : Pres V A') : Pres V (A * A') := by
  intro E hE
  have := hA' _ (hA E hE)
  simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this

theorem Pres.of_span {S : Set (Matrix n n ℂ)} {A : Matrix n n ℂ} {V : Submodule ℂ (Matrix n n ℂ)}
    (h : ∀ E ∈ S, Aᵀ * E * A ∈ V) : ∀ E ∈ Submodule.span ℂ S, Aᵀ * E * A ∈ V := by
  intro E hE
  induction hE using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact V.add_mem hx hy
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact V.smul_mem c hx

/-- An invertible transport of a finite-dimensional space is onto, so its inverse transports. -/
theorem Pres.inv [DecidableEq n] {V : Submodule ℂ (Matrix n n ℂ)} {A : Matrix n n ℂ} (hA : Pres V A)
    (hdet : A.det ≠ 0) : Pres V A⁻¹ := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hut : IsUnit Aᵀ.det := by rwa [det_transpose]
  let φ : V →ₗ[ℂ] V :=
    { toFun := fun E => ⟨Aᵀ * (E : Matrix n n ℂ) * A, hA E E.2⟩
      map_add' := fun E F => by ext1; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c E => by ext1; simp }
  have hinj : Function.Injective φ := by
    intro E F h
    have h' : Aᵀ * (E : Matrix n n ℂ) * A = Aᵀ * (F : Matrix n n ℂ) * A := congrArg Subtype.val h
    have h2 := congrArg (fun M => (Aᵀ)⁻¹ * M * A⁻¹) h'
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hut, Matrix.one_mul] at h2
    simp only [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one] at h2
    exact Subtype.ext h2
  have hsurj : Function.Surjective φ := LinearMap.injective_iff_surjective.mp hinj
  intro E hE
  obtain ⟨F, hF⟩ := hsurj ⟨E, hE⟩
  have hF' : Aᵀ * (F : Matrix n n ℂ) * A = E := congrArg Subtype.val hF
  have : (A⁻¹)ᵀ * E * A⁻¹ = F := by
    rw [← hF', transpose_nonsing_inv]
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hut, Matrix.one_mul]
    simp only [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [this]
  exact F.2

end Pres

/-- `x` is a common zero of the quadrics in `V`. -/
def InZ (V : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ)) (x : Fin 7 → ℂ) : Prop := ∀ E ∈ V, qf E x = 0

theorem Pres.inZ {V : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ)} {A : Matrix (Fin 7) (Fin 7) ℂ}
    (hA : Pres V A) {x : Fin 7 → ℂ} (hx : InZ V x) : InZ V (A *ᵥ x) := by
  intro E hE
  rw [← qf_congr]
  exact hx _ (hA E hE)

theorem InZ.of_span {S : Set (Matrix (Fin 7) (Fin 7) ℂ)} {x : Fin 7 → ℂ}
    (h : ∀ E ∈ S, qf E x = 0) : InZ (Submodule.span ℂ S) x := by
  intro E hE
  induction hE using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp [qf]
  | add y z _ _ hy hz => rw [qf_add, hy, hz, add_zero]
  | smul c y _ hy => rw [qf_smul, hy, mul_zero]

/-! ### Restriction to the torus -/

/-- The nineteen lattice points of twice the hexagon: the centre, the six vertices, the six edge
midpoints `v_i + v_{i+1}` and the six doubled vertices. -/
def U19 : Fin 19 → ℤ × ℤ :=
  ![(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1),
    (2, 1), (1, 2), (-1, 1), (-2, -1), (-1, -2), (1, -1),
    (2, 0), (2, 2), (0, 2), (-2, 0), (-2, -2), (0, -2)]

/-- The coefficient of `t^(U19 k)` in the restriction of the quadric `E` to the torus
`zᵢ = t^(wt i)` (up to the factor two of `qf`). -/
def PhiR {R : Type*} [AddCommMonoid R] (E : Matrix (Fin 7) (Fin 7) R) (k : Fin 19) : R :=
  ∑ i, ∑ j, if wsum i j = U19 k then E i j else 0

theorem PhiR_BZ : ∀ l k, PhiR (BZ l) k = 0 := by decide

/-- `PhiR · k` as a linear functional on complex matrices. -/
def Phi (k : Fin 19) : Matrix (Fin 7) (Fin 7) ℂ →ₗ[ℂ] ℂ where
  toFun E := PhiR E k
  map_add' E F := by
    simp only [PhiR, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  map_smul' c E := by
    simp only [PhiR, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

theorem Phi_apply (k : Fin 19) (E : Matrix (Fin 7) (Fin 7) ℂ) : Phi k E = PhiR E k := rfl

theorem Phi_map (k : Fin 19) (M : Matrix (Fin 7) (Fin 7) ℤ) :
    Phi k (M.map (Int.cast : ℤ → ℂ)) = ((PhiR M k : ℤ) : ℂ) := by
  simp only [Phi_apply, PhiR, map_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem Phi_B (k : Fin 19) (l : Fin 9) : Phi k (B l) = 0 := by
  rw [B, Phi_map, PhiR_BZ, Int.cast_zero]

/-- `Phi` vanishes on the quadrics of the surface. -/
theorem Phi_QS {E : Matrix (Fin 7) (Fin 7) ℂ} (hE : E ∈ QS) (k : Fin 19) : Phi k E = 0 := by
  have : QS ≤ LinearMap.ker (Phi k) := by
    rw [QS, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Phi_B k l
  exact this hE

/-! ### The torus vector fields -/

/-- The diagonal weight matrices. -/
def D1 : Matrix (Fin 7) (Fin 7) ℂ := diagonal fun i => (w1 i : ℂ)
def D2 : Matrix (Fin 7) (Fin 7) ℂ := diagonal fun i => (w2 i : ℂ)

theorem BZ_lie1 : ∀ l, (diagonal w1)ᵀ * BZ l + BZ l * diagonal w1 = (uB l).1 • BZ l := by
  decide

theorem BZ_lie2 : ∀ l, (diagonal w2)ᵀ * BZ l + BZ l * diagonal w2 = (uB l).2 • BZ l := by
  decide

theorem D1_eq : D1 = (diagonal w1).map (Int.cast : ℤ → ℂ) := by
  rw [D1, diagonal_map (Int.cast_zero)]

theorem D2_eq : D2 = (diagonal w2).map (Int.cast : ℤ → ℂ) := by
  rw [D2, diagonal_map (Int.cast_zero)]

theorem map_lie (D M : Matrix (Fin 7) (Fin 7) ℤ) :
    (Dᵀ * M + M * D).map (Int.cast : ℤ → ℂ) =
      (D.map (Int.cast : ℤ → ℂ))ᵀ * M.map (Int.cast : ℤ → ℂ) +
        M.map (Int.cast : ℤ → ℂ) * D.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.transpose_apply]

theorem B_lie1 (l : Fin 9) : D1ᵀ * B l + B l * D1 = ((uB l).1 : ℂ) • B l := by
  rw [D1_eq, B, ← map_lie, BZ_lie1]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

theorem B_lie2 (l : Fin 9) : D2ᵀ * B l + B l * D2 = ((uB l).2 : ℂ) • B l := by
  rw [D2_eq, B, ← map_lie, BZ_lie2]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

/-- The Lie derivative of the quadratic form of a symmetric matrix. -/
theorem qf_lie (D M : Matrix (Fin 7) (Fin 7) ℂ) (hM : Mᵀ = M) (x : Fin 7 → ℂ) :
    qf (Dᵀ * M + M * D) x = 2 * ((D *ᵥ x) ⬝ᵥ (M *ᵥ x)) := by
  simp only [qf, add_mulVec, dotProduct_add, ← mulVec_mulVec]
  rw [dotProduct_mulVec x Dᵀ, vecMul_transpose, dotProduct_mulVec x M, ← mulVec_transpose, hM,
    dotProduct_comm (M *ᵥ x) (D *ᵥ x)]
  ring

/-- **Euler identity.** At a common zero of the binomials, `(Dₖ x) · (B x) = 0`. -/
theorem euler1 {x : Fin 7 → ℂ} (hx : ∀ l, qf (B l) x = 0) (l : Fin 9) :
    (D1 *ᵥ x) ⬝ᵥ (B l *ᵥ x) = 0 := by
  have h := qf_lie D1 (B l) (B_symm l) x
  rw [B_lie1, qf_smul, hx l, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero

theorem euler2 {x : Fin 7 → ℂ} (hx : ∀ l, qf (B l) x = 0) (l : Fin 9) :
    (D2 *ᵥ x) ⬝ᵥ (B l *ᵥ x) = 0 := by
  have h := qf_lie D2 (B l) (B_symm l) x
  rw [B_lie2, qf_smul, hx l, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero

/-- The weight fields preserve the quadrics of the surface. -/
theorem lie_QS (D : Matrix (Fin 7) (Fin 7) ℂ) (hD : ∀ l, Dᵀ * B l + B l * D ∈ QS)
    {E : Matrix (Fin 7) (Fin 7) ℂ} (hE : E ∈ QS) : Dᵀ * E + E * D ∈ QS := by
  induction hE using Submodule.span_induction with
  | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hD l
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, Matrix.add_mul]
    convert QS.add_mem hx hy using 1
    abel
  | smul c x _ hx =>
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    exact QS.smul_mem c hx

theorem D1_lie_QS {E : Matrix (Fin 7) (Fin 7) ℂ} (hE : E ∈ QS) : D1ᵀ * E + E * D1 ∈ QS :=
  lie_QS D1 (fun l => by rw [B_lie1]; exact QS.smul_mem _ (B_mem_QS l)) hE

theorem D2_lie_QS {E : Matrix (Fin 7) (Fin 7) ℂ} (hE : E ∈ QS) : D2ᵀ * E + E * D2 ∈ QS :=
  lie_QS D2 (fun l => by rw [B_lie2]; exact QS.smul_mem _ (B_mem_QS l)) hE

end Paper60.OpusBases.DP6
