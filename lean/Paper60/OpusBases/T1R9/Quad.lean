import Paper60.OpusBases.T1R9.Geo

/-! # Transports of the six quadrics of `X_Δ(31)`

An invertible `A` *transports* the quadrics if `Aᵀ QC_l A = Σₖ T l k • QC_k` for some `T`
(`Transports`). As in `X98.Quad`:

* `quad_complete`: over a field `L ⊇ ℂ`, a symmetric `E` with `quadL E x = 0` is a combination of
  the `QC k` (with coefficients read off at the pivot monomials through `WiZ`) as soon as the six
  quadrics vanish at `x` and the fifteen products `x_a x_b`, `(a, b)` in `pairs`, are independent;
* `transport_of_act`: an automorphism `σ` acting on `x` by `A` up to a factor transports;
* transports form a group (`Transports.inv`, `Transports.mul`), and
  `bilin_transport`: `(A x)ᵀ QC_l (A y) = Σₖ T l k · xᵀ QC_k y`. -/

namespace Paper60.OpusBases.T1R9

open Matrix Finset

theorem W_inv' : ∀ l m : Fin 6, ∑ k, WiZ l k * QZ k (piv m).1 (piv m).2 = if l = m then 1 else 0 := by
  decide +kernel

/-- The quadrics are linearly independent. -/
theorem QC_indep {d : Fin 6 → ℂ} (h : ∑ l, d l • QC l = 0) : d = 0 := by
  have hm (m : Fin 6) : ∑ l, d l * (QZ l (piv m).1 (piv m).2 : ℂ) = 0 := by
    have := congrFun (congrFun h (piv m).1) (piv m).2
    simpa [Matrix.sum_apply, QC_apply] using this
  funext j
  have hW (k : Fin 6) : ∑ m, (QZ k (piv m).1 (piv m).2 : ℂ) * (WiZ m j : ℂ) =
      if k = j then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℂ) (W_inv k j)
    push_cast at this
    rw [this]
  calc d j = ∑ k, d k * (if k = j then 1 else 0) := by simp
    _ = ∑ k, d k * ∑ m, (QZ k (piv m).1 (piv m).2 : ℂ) * (WiZ m j : ℂ) := by simp only [hW]
    _ = ∑ m, (∑ k, d k * (QZ k (piv m).1 (piv m).2 : ℂ)) * (WiZ m j : ℂ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hm]

/-- `A` transports the quadrics. -/
def Transports (A : Matrix (Fin 6) (Fin 6) ℂ) (T : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k

theorem T_det_ne {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.det ≠ 0) {T : Matrix (Fin 6) (Fin 6) ℂ}
    (hT : Transports A T) : T.det ≠ 0 := by
  intro h0
  obtain ⟨d, hd, hdT⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hd
  apply QC_indep
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hT' : ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k := hT
  have key : Aᵀ * (∑ l, d l • QC l) * A = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hT', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have : ∀ k, (∑ l, d l * T l k) = (d ᵥ* T) k := fun k => rfl
    simp only [this, hdT, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  calc ∑ l, d l • QC l = (Aᵀ)⁻¹ * (Aᵀ * (∑ l, d l • QC l) * A) * A⁻¹ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAt, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one]
    _ = 0 := by rw [key, Matrix.mul_zero, Matrix.zero_mul]

/-- **The inverse transports**, with `T⁻¹`. -/
theorem Transports.inv {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 6) (Fin 6) ℂ} (hT : Transports A T) : Transports A⁻¹ T⁻¹ := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr (T_det_ne hA hT)
  have hAt : IsUnit (Aᵀ).det := by rw [det_transpose]; exact hAu
  have hT' : ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k := hT
  have h1 (m : Fin 6) : QC m = ∑ l, T⁻¹ m l • (Aᵀ * QC l * A) := by
    simp only [hT', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have e : ∀ k, ∑ l, T⁻¹ m l * T l k = (T⁻¹ * T) m k := fun k => rfl
    simp only [e, Matrix.nonsing_inv_mul _ hTu]
    rw [Finset.sum_eq_single m (fun b _ hb => by rw [Matrix.one_apply_ne (Ne.symm hb), zero_smul])
      (by simp), Matrix.one_apply_eq, one_smul]
  have h2 (l : Fin 6) : (Aᵀ)⁻¹ * (Aᵀ * QC l * A) * A⁻¹ = QC l := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAt, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one]
  intro m
  rw [transpose_nonsing_inv, h1 m, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, h2 l]

/-- **Products of transports transport.** -/
theorem Transports.mul {A B : Matrix (Fin 6) (Fin 6) ℂ} {T U : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : Transports A T) (hB : Transports B U) : Transports (A * B) (T * U) := by
  have hA' : ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k := hA
  have hB' : ∀ l, Bᵀ * QC l * B = ∑ k, U l k • QC k := hB
  intro l
  rw [transpose_mul, show Bᵀ * Aᵀ * QC l * (A * B) = Bᵀ * (Aᵀ * QC l * A) * B by
    simp only [Matrix.mul_assoc], hA' l, Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hB', Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rfl

/-- The bilinear form of a transport. -/
theorem bilin_transport {A : Matrix (Fin 6) (Fin 6) ℂ} {T : Matrix (Fin 6) (Fin 6) ℂ}
    (hT : Transports A T) (l : Fin 6) (x y : Fin 6 → ℂ) :
    (A *ᵥ x) ⬝ᵥ (QC l *ᵥ (A *ᵥ y)) = ∑ k, T l k * (x ⬝ᵥ (QC k *ᵥ y)) := by
  have h := congrArg (fun M => x ⬝ᵥ (M *ᵥ y)) (hT l)
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul] at h
  rw [← h, ← mulVec_mulVec, ← mulVec_mulVec]
  conv_rhs => rw [dotProduct_mulVec, vecMul_transpose]

/-- The quadrics after a transport. -/
theorem qf_transport {A : Matrix (Fin 6) (Fin 6) ℂ} {T : Matrix (Fin 6) (Fin 6) ℂ}
    (hT : Transports A T) (l : Fin 6) (x : Fin 6 → ℂ) :
    qf l (A *ᵥ x) = ∑ k, T l k * qf k x :=
  bilin_transport hT l x x

/-! ### Over a field `L ⊇ ℂ` -/

section field

variable {L : Type*} [Field L] [Algebra ℂ L]

/-- The quadratic form `Σ Eᵢⱼ xᵢ xⱼ` on `L⁶`. -/
def quadL (E : Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → L) : L := ∑ i, ∑ j, E i j • (x i * x j)

theorem quadL_add (E F : Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → L) :
    quadL (E + F) x = quadL E x + quadL F x := by
  simp [quadL, add_smul, Finset.sum_add_distrib]

theorem quadL_sub (E F : Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → L) :
    quadL (E - F) x = quadL E x - quadL F x := by
  simp [quadL, sub_smul, Finset.sum_sub_distrib]

theorem quadL_smul (c : ℂ) (E : Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → L) :
    quadL (c • E) x = c • quadL E x := by
  simp [quadL, Finset.smul_sum, mul_smul]

theorem quadL_sum {ι : Type*} (s : Finset ι) (E : ι → Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → L) :
    quadL (∑ k ∈ s, E k) x = ∑ k ∈ s, quadL (E k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadL]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quadL_add, ih]

/-- The coefficient of the `a`-th kept monomial in a symmetric form. -/
def coeffA (A : Matrix (Fin 6) (Fin 6) ℂ) (a : Fin 15) : ℂ :=
  if (pairs a).1 = (pairs a).2 then A (pairs a).1 (pairs a).2 else 2 * A (pairs a).1 (pairs a).2

set_option maxHeartbeats 1000000 in
theorem quadL_expand (A : Matrix (Fin 6) (Fin 6) ℂ) (hs : Aᵀ = A)
    (hp : ∀ l, A (piv l).1 (piv l).2 = 0) (x : Fin 6 → L) :
    quadL A x = ∑ a, coeffA A a • (x (pairs a).1 * x (pairs a).2) := by
  have ht (i j : Fin 6) : A j i = A i j := congrFun (congrFun hs i) j
  have p0 : A 0 2 = 0 := hp 0
  have p1 : A 0 3 = 0 := hp 1
  have p2 : A 0 4 = 0 := hp 2
  have p3 : A 0 5 = 0 := hp 3
  have p4 : A 1 3 = 0 := hp 4
  have p5 : A 1 4 = 0 := hp 5
  simp only [quadL, coeffA, pairs, Fin.sum_univ_succ, Fin.sum_univ_zero, Algebra.smul_def]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.reduceSucc, Matrix.cons_val]
  simp only [ht 0 1, ht 0 2, ht 1 2, ht 0 3, ht 1 3, ht 2 3, ht 0 4, ht 1 4, ht 2 4, ht 3 4,
    ht 0 5, ht 1 5, ht 2 5, ht 3 5, ht 4 5, p0, p1, p2, p3, p4, p5]
  simp only [map_zero, map_mul, map_ofNat, zero_mul, add_zero, zero_add, Fin.reduceEq,
    ↓reduceIte]
  ring

theorem coeffA_eq_zero {A : Matrix (Fin 6) (Fin 6) ℂ} (hs : Aᵀ = A)
    (hp : ∀ l, A (piv l).1 (piv l).2 = 0) (hc : ∀ a, coeffA A a = 0) : A = 0 := by
  have ht (i j : Fin 6) : A j i = A i j := congrFun (congrFun hs i) j
  have hupper : ∀ i j : Fin 6, i ≤ j → A i j = 0 := by
    have hprs (a : Fin 15) : A (pairs a).1 (pairs a).2 = 0 := by
      have := hc a
      simp only [coeffA] at this
      split_ifs at this
      · exact this
      · simpa using this
    intro i j hij
    rcases cover i j hij with ⟨l, hl⟩ | ⟨a, ha⟩
    · simpa [hl] using hp l
    · simpa [ha] using hprs a
  ext i j
  rcases le_total i j with h | h
  · exact hupper i j h
  · rw [← ht]; exact hupper j i h

/-- The coefficient of `QC k` in a combination, read off at the pivots. -/
def pc (E : Matrix (Fin 6) (Fin 6) ℂ) (k : Fin 6) : ℂ := ∑ l, E (piv l).1 (piv l).2 * (WiZ l k : ℂ)

/-- **Completeness of the six quadrics.** -/
theorem quad_complete (x : Fin 6 → L) (hQ : ∀ k, quadL (QC k) x = 0)
    (hli : LinearIndependent ℂ (fun a : Fin 15 => x (pairs a).1 * x (pairs a).2))
    (E : Matrix (Fin 6) (Fin 6) ℂ) (hs : Eᵀ = E) (he : quadL E x = 0) :
    E = ∑ k, pc E k • QC k := by
  set A := E - ∑ k, pc E k • QC k
  have hsA : Aᵀ = A := by
    simp only [A, transpose_sub, transpose_sum, transpose_smul, QC_symm, hs]
  have hpA (m : Fin 6) : A (piv m).1 (piv m).2 = 0 := by
    have hW (l : Fin 6) : ∑ k, (WiZ l k : ℂ) * (QZ k (piv m).1 (piv m).2 : ℂ) =
        if l = m then 1 else 0 := by
      have := congrArg (Int.cast : ℤ → ℂ) (W_inv' l m)
      push_cast at this
      rw [this]
    have : (∑ k, pc E k • QC k) (piv m).1 (piv m).2 = E (piv m).1 (piv m).2 := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pc, QC_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, hW, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [A, Matrix.sub_apply, this, sub_self]
  have hq : quadL A x = 0 := by
    have : quadL A x = quadL E x - ∑ k, pc E k • quadL (QC k) x := by
      simp only [A, quadL_sub, quadL_sum, quadL_smul]
    rw [this, he, Finset.sum_eq_zero fun k _ => by rw [hQ k, smul_zero], sub_zero]
  rw [quadL_expand A hsA hpA x] at hq
  have hc := Fintype.linearIndependent_iff.mp hli _ hq
  exact sub_eq_zero.mp (coeffA_eq_zero hsA hpA hc)

theorem quadL_eq_dot (E : Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → L) :
    quadL E x = x ⬝ᵥ ((E.map (algebraMap ℂ L)) *ᵥ x) := by
  simp only [quadL, dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.map_apply, Algebra.smul_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quadL_congr (A E : Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → L) :
    quadL (A.transpose * E * A) x = quadL E (fun i => ∑ j, A i j • x j) := by
  have hvec : (fun i => ∑ j, A i j • x j) = (A.map (algebraMap ℂ L)) *ᵥ x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def]
  rw [hvec, quadL_eq_dot, quadL_eq_dot]
  simp only [Matrix.map_mul, Matrix.transpose_map, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem quadL_action (E : Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → L) (σ : L ≃ₐ[ℂ] L) (k : L) :
    quadL E (fun i => k * σ (x i)) = k ^ 2 * σ (quadL E x) := by
  simp only [quadL, Algebra.smul_def, map_sum, map_mul, AlgEquiv.commutes, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The canonical action transports the quadrics.** -/
theorem transport_of_act {x : Fin 6 → L} (hQ : ∀ k, quadL (QC k) x = 0)
    (hli : LinearIndependent ℂ (fun a : Fin 15 => x (pairs a).1 * x (pairs a).2))
    (σ : L ≃ₐ[ℂ] L) (A : Matrix (Fin 6) (Fin 6) ℂ) (k : L)
    (hact : ∀ i, (∑ j, A i j • x j) = k * σ (x i)) :
    Transports A (fun l m => pc (Aᵀ * QC l * A) m) := by
  intro l
  have hsym : (Aᵀ * QC l * A)ᵀ = Aᵀ * QC l * A := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, QC_symm, Matrix.mul_assoc]
  have hzero : quadL (Aᵀ * QC l * A) x = 0 := by
    rw [quadL_congr]
    simp_rw [hact]
    rw [quadL_action, hQ, map_zero, mul_zero]
  exact quad_complete x hQ hli _ hsym hzero

end field

end Paper60.OpusBases.T1R9
