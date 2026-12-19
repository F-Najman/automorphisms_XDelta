import Paper60.OpusBases.DP6.Basic

/-! # Linear equations for the Lie algebra of the toric sextic del Pezzo surface

If `Xᵀ B_l + B_l X` lies in the span of the binomials, its torus restriction vanishes. For the
`k`-th lattice point this is the linear equation `Σ_{a,b} KZ l k a b · X a b = 0` (`lie_eq`), with
integer coefficients `KZ` (`phi_lie`). A sparse integral combination of these equations
(`certOK`, checked by the kernel) gives a multiple of any target linear form (`of_cert`). -/

namespace Paper60.OpusBases.DP6

open Matrix Finset

/-- The coefficient of `X a b` in `Φ_k(Xᵀ B_l + B_l X)`. -/
def KZ (l : Fin 9) (k : Fin 19) (a b : Fin 7) : ℤ :=
  2 * ∑ j, if wsum b j = U19 k then BZ l a j else 0

/-- A sparse certificate: `Σ c · KZ l k = d · T` entrywise, with `d ≠ 0`. -/
def certOK (lam : List ((Fin 9 × Fin 19) × ℤ)) (d : ℤ) (T : Fin 7 → Fin 7 → ℤ) : Bool :=
  d != 0 && (List.finRange 7).all fun a => (List.finRange 7).all fun b =>
    (lam.map fun e => e.2 * KZ e.1.1 e.1.2 a b).sum == d * T a b

/-- The target form `X a b`. -/
def offT (a b : Fin 7) (a' b' : Fin 7) : ℤ := if a' = a ∧ b' = b then 1 else 0

/-- The target form `X i i − X 0 0 − w1 i (X 1 1 − X 0 0) − w2 i (X 3 3 − X 0 0)`. -/
def diagT (i : Fin 7) (a b : Fin 7) : ℤ :=
  if a = b then
    (if a = i then 1 else 0) - (if a = 0 then 1 else 0) -
      w1 i * ((if a = 1 then 1 else 0) - (if a = 0 then 1 else 0)) -
      w2 i * ((if a = 3 then 1 else 0) - (if a = 0 then 1 else 0))
  else 0

/-- The torus restriction of `Xᵀ M + M X` for symmetric `M`. -/
theorem phi_lie (M X : Matrix (Fin 7) (Fin 7) ℂ) (hM : Mᵀ = M) (k : Fin 19) :
    Phi k (Xᵀ * M + M * X) =
      ∑ a, ∑ b, (2 * ∑ j, if wsum b j = U19 k then M a j else 0) * X a b := by
  set I : Fin 7 → Fin 7 → ℂ := fun i j => if wsum i j = U19 k then 1 else 0 with hIdef
  have hite : ∀ i j (v : ℂ), (if wsum i j = U19 k then v else 0) = I i j * v := by
    intro i j v
    simp only [hIdef]
    split_ifs <;> simp
  have hIs : ∀ i j, I j i = I i j := by
    intro i j
    simp only [hIdef]
    rw [show wsum j i = wsum i j by simp [wsum, add_comm]]
  have hMs : ∀ i j, M j i = M i j := by
    intro i j
    have := congrFun (congrFun hM i) j
    simpa [transpose_apply] using this
  have lhs : Phi k (Xᵀ * M + M * X) = (∑ i, ∑ j, ∑ r, I i j * (X r i * M r j)) +
      ∑ i, ∑ j, ∑ r, I i j * (M i r * X r j) := by
    simp only [Phi_apply, PhiR, hite, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have p1 : ∑ i, ∑ j, ∑ r, I i j * (X r i * M r j) = ∑ a, ∑ b, ∑ j, I b j * M a j * X a b := by
    rw [show (∑ i, ∑ j, ∑ r, I i j * (X r i * M r j)) = ∑ i, ∑ r, ∑ j, I i j * (X r i * M r j) from
      Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  have p2 : ∑ i, ∑ j, ∑ r, I i j * (M i r * X r j) = ∑ a, ∑ b, ∑ j, I b j * M a j * X a b := by
    rw [Finset.sum_comm, show (∑ j, ∑ i, ∑ r, I i j * (M i r * X r j)) =
      ∑ j, ∑ r, ∑ i, I i j * (M i r * X r j) from
      Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [hIs, hMs]
    ring
  rw [lhs, p1, p2]
  simp only [hite]
  rw [← two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Lie equations with integer coefficients. -/
theorem lie_eq {X : Matrix (Fin 7) (Fin 7) ℂ} (hX : ∀ l, Xᵀ * B l + B l * X ∈ QS) (l : Fin 9)
    (k : Fin 19) : ∑ a, ∑ b, (KZ l k a b : ℂ) * X a b = 0 := by
  have h := Phi_QS (hX l) k
  rw [phi_lie _ _ (B_symm l)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [KZ, B, map_apply, Int.cast_mul, Int.cast_sum, Int.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- A certified combination of the Lie equations. -/
theorem of_cert {X : Matrix (Fin 7) (Fin 7) ℂ} (hX : ∀ l, Xᵀ * B l + B l * X ∈ QS)
    {lam : List ((Fin 9 × Fin 19) × ℤ)} {d : ℤ} {T : Fin 7 → Fin 7 → ℤ}
    (h : certOK lam d T = true) : ∑ a, ∑ b, (T a b : ℂ) * X a b = 0 := by
  simp only [certOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq] at h
  obtain ⟨hd, hc⟩ := h
  have hsum : ∀ lam : List ((Fin 9 × Fin 19) × ℤ),
      (lam.map fun e => (e.2 : ℂ) * ∑ a, ∑ b, (KZ e.1.1 e.1.2 a b : ℂ) * X a b).sum =
        ∑ a, ∑ b, ((lam.map fun e => e.2 * KZ e.1.1 e.1.2 a b).sum : ℂ) * X a b := by
    intro lam
    induction lam with
    | nil => simp
    | cons e t ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
  have hz : (lam.map fun e => (e.2 : ℂ) * ∑ a, ∑ b, (KZ e.1.1 e.1.2 a b : ℂ) * X a b).sum = 0 := by
    simp [lie_eq hX]
  rw [hsum] at hz
  have hz' : (d : ℂ) * ∑ a, ∑ b, (T a b : ℂ) * X a b = 0 := by
    rw [← hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hc a b]
    push_cast
    ring
  exact (mul_eq_zero.mp hz').resolve_left (by exact_mod_cast hd)

end Paper60.OpusBases.DP6
