import Paper60.OpusBases.T1R9.Quad
import Paper60.OpusBases.X98.Lin

/-! # Linear syzygies of the six quadrics of `X_Δ(31)`

A *linear syzygy* is `s = (s₀, …, s₅)`, `sₖ ∈ ℂ⁶`, with `Σₖ (sₖ · x) qf k x = 0` for all `x`
(`IsSyz`). The five rows of `Ω` are syzygies (`T1R9.row_syz`), and they are all of them:
`syz_classify` (an evaluation certificate at 56 integral points) shows that every syzygy has
`s₀ = 0` (the residual quadric `q_C` occurs in none) and is the combination of the rows of `Ω`
with coefficients `gS s` read off at five pivot coordinates.

For a transport `A` (`Transports A T`), the rows of `Ω(A x)` give syzygies (`transported`). So

* `T (l + 1) 0 = 0`: `A` preserves the span of the quadrics of the del Pezzo surface (`T_S0`);
* `2 Ω(A x) T_S = G Ω(x)` for a matrix `G` and the block `T_S` of `T` (`Om_transport`). -/

namespace Paper60.OpusBases.T1R9

open Matrix Finset
open Paper60.OpusBases.X98 (sdot lin_cert')

/-- `s` is a linear syzygy of the six quadrics. -/
def IsSyz (s : Fin 6 → Fin 6 → ℂ) : Prop := ∀ x : Fin 6 → ℂ, ∑ k, (s k ⬝ᵥ x) * qf k x = 0

/-- The `r`-th row of `Ω` as a syzygy: `rowS r 0 i = 0`, `rowS r (k + 1) i = AZ i r k`. -/
def rowS (r : Fin 5) (k i : Fin 6) : ℤ :=
  if h : (k : ℕ) = 0 then 0 else AZ i r ⟨(k : ℕ) - 1, by omega⟩

theorem rowS_zero (r : Fin 5) (i : Fin 6) : rowS r 0 i = 0 := rfl

theorem rowS_succ (r : Fin 5) (k : Fin 5) (i : Fin 6) : rowS r k.succ i = AZ i r k := by
  simp [rowS]

/-! ### The evaluation certificate -/

/-- `xᵀ QZ_k x` at the evaluation points. -/
def qvZ (m : Fin 56) (k : Fin 6) : ℤ := ∑ a, ∑ b, xZ m a * QZ k a b * xZ m b

/-- The evaluation functional at the `m`-th point. -/
def evS (m : Fin 56) (v : Fin 6 × Fin 6) : ℤ := xZ m v.2 * qvZ m v.1

/-- Flattened index. -/
def cidx (c : Fin 6 × Fin 6) : Fin 36 := ⟨6 * c.1 + c.2, by omega⟩

/-- The target functional for the coordinate `c`, scaled by `16`. -/
def tgS (c v : Fin 6 × Fin 6) : ℤ :=
  16 * (if v = c then 1 else 0) -
    8 * ∑ r, ∑ p, (if v = pivS p then gamZ p r else 0) * rowS r c.1 c.2

theorem syz_cert : ∀ c v, sdot (lamS (cidx c)) (fun m => evS m v) = tgS c v := by
  decide +kernel

/-- The coefficients of a syzygy along the rows of `Ω` (times two). -/
def gS (s : Fin 6 → Fin 6 → ℂ) (r : Fin 5) : ℂ := ∑ p, (gamZ p r : ℂ) * s (pivS p).1 (pivS p).2

/-- **Classification of the linear syzygies.** -/
theorem syz_classify (s : Fin 6 → Fin 6 → ℂ) (hs : IsSyz s) (k i : Fin 6) :
    2 * s k i = ∑ r, gS s r * (rowS r k i : ℂ) := by
  have hu : ∀ m, ∑ v : Fin 6 × Fin 6, (evS m v : ℂ) * s v.1 v.2 = 0 := by
    intro m
    have h := hs (fun a => (xZ m a : ℂ))
    have hq (k : Fin 6) : qf k (fun a => (xZ m a : ℂ)) = (qvZ m k : ℂ) := by
      simp only [qf, dotProduct, mulVec, QC_apply, qvZ, Int.cast_sum, Int.cast_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [hq] at h
    rw [Fintype.sum_prod_type, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, evS, Int.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h := lin_cert' evS (lamS (cidx (k, i))) (tgS (k, i)) (syz_cert (k, i))
    (fun v => s v.1 v.2) hu
  simp only [tgS, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_ite,
    Int.cast_one, Int.cast_zero, sub_mul, Finset.sum_sub_distrib] at h
  have e1 : ∑ v : Fin 6 × Fin 6, 16 * (if v = (k, i) then (1 : ℂ) else 0) * s v.1 v.2 =
      16 * s k i := by
    simp [ite_mul, Finset.sum_ite_eq']
  have e2 : ∑ v : Fin 6 × Fin 6, 8 * (∑ r, ∑ p, (if v = pivS p then (gamZ p r : ℂ) else 0) *
      (rowS r k i : ℂ)) * s v.1 v.2 = 8 * ∑ r, gS s r * (rowS r k i : ℂ) := by
    simp only [gS, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  rw [e1, e2] at h
  linear_combination h / 8

/-! ### Rows of `Ω` and transports -/

theorem rowS_isSyz (r : Fin 5) : IsSyz (fun k i => (rowS r k i : ℂ)) := by
  intro x
  rw [Fin.sum_univ_succ]
  have h0 : ((fun i => (rowS r 0 i : ℂ)) ⬝ᵥ x) = 0 := by
    simp only [dotProduct, rowS_zero, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  have hrow (j : Fin 5) : ((fun i => (rowS r j.succ i : ℂ)) ⬝ᵥ x) = Om x r j := by
    rw [Om_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [rowS_succ, mul_comm]
  rw [h0, zero_mul, zero_add]
  simp only [hrow]
  exact row_syz x r

/-- The syzygy obtained by transporting the `r`-th row of `Ω`. -/
def trS (A T : Matrix (Fin 6) (Fin 6) ℂ) (r : Fin 5) (k i : Fin 6) : ℂ :=
  ∑ j : Fin 5, T j.succ k * ∑ a, A a i * (AZ a r j : ℂ)

theorem Om_mulVec_apply (A : Matrix (Fin 6) (Fin 6) ℂ) (x : Fin 6 → ℂ) (r j : Fin 5) :
    Om (A *ᵥ x) r j = ∑ i, x i * ∑ a, A a i * (AZ a r j : ℂ) := by
  rw [Om_apply]
  simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

theorem transported {A T : Matrix (Fin 6) (Fin 6) ℂ} (hT : Transports A T) (r : Fin 5) :
    IsSyz (trS A T r) := by
  intro x
  have h := row_syz (A *ᵥ x) r
  simp only [qf_transport hT, Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [trS, dotProduct, Finset.sum_mul, Om_mulVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### The common kernel of the `AZ i` and injectivity of `Ω` -/

theorem ck_cert : ∀ a b : Fin 5, sdot (lamK a).2 (fun e => AZ e.1 e.2 b) =
    (lamK a).1 * (if b = a then 1 else 0) := by decide +kernel

theorem ck_ne : ∀ a, (lamK a).1 ≠ 0 := by decide +kernel

/-- **No nonzero vector is killed by all the `AZ i`.** -/
theorem common_kernel (t : Fin 5 → ℂ) (h : ∀ i r, ∑ b, (AZ i r b : ℂ) * t b = 0) : t = 0 := by
  funext a
  have hc := lin_cert' (fun e : Fin 6 × Fin 5 => fun b => AZ e.1 e.2 b) (lamK a).2
    (fun b => (lamK a).1 * (if b = a then 1 else 0)) (ck_cert a) t (fun e => h e.1 e.2)
  simp only [Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hc
  exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast ck_ne a)

theorem oi_cert : ∀ (i j : Fin 6), sdot (lamO i).2 (fun e => AZ j e.1 e.2) =
    (lamO i).1 * (if j = i then 1 else 0) := by decide +kernel

theorem oi_ne : ∀ i, (lamO i).1 ≠ 0 := by decide +kernel

/-- **`Ω` is injective.** -/
theorem Om_inj {x : Fin 6 → ℂ} (h : Om x = 0) : x = 0 := by
  funext i
  have hc := lin_cert' (fun e : Fin 5 × Fin 5 => fun j => AZ j e.1 e.2) (lamO i).2
    (fun j => (lamO i).1 * (if j = i then 1 else 0)) (oi_cert i) x (fun e => by
      have := congrFun (congrFun h e.1) e.2
      rw [Om_apply] at this
      simpa [mul_comm] using this)
  simp only [Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hc
  exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast oi_ne i)

/-! ### Consequences for transports -/

/-- **A transport preserves the quadrics of the del Pezzo surface.** -/
theorem T_S0 {A T : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.det ≠ 0) (hT : Transports A T)
    (l : Fin 5) : T l.succ 0 = 0 := by
  -- the `q_C`-components of the transported rows vanish
  have h0 (r : Fin 5) (i : Fin 6) : trS A T r 0 i = 0 := by
    have := syz_classify _ (transported hT r) 0 i
    simp only [rowS_zero, Int.cast_zero, mul_zero, Finset.sum_const_zero] at this
    linear_combination this / 2
  set t : Fin 5 → ℂ := fun j => T j.succ 0 with ht_def
  have hAt : IsUnit (Aᵀ).det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hA
  have hz (r : Fin 5) (a : Fin 6) : ∑ j, (AZ a r j : ℂ) * t j = 0 := by
    set w : Fin 6 → ℂ := fun a => ∑ j, (AZ a r j : ℂ) * t j with hw_def
    have hw : Aᵀ *ᵥ w = 0 := by
      funext i
      have := h0 r i
      simp only [trS] at this
      simp only [Pi.zero_apply]
      rw [← this]
      simp only [w, mulVec, dotProduct, transpose_apply, Finset.mul_sum, t]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
    have := congrArg (fun v => (Aᵀ)⁻¹ *ᵥ v) hw
    simp only [mulVec_mulVec, nonsing_inv_mul _ hAt, one_mulVec, mulVec_zero] at this
    exact congrFun this a
  have ht : t = 0 := common_kernel t fun i r => hz r i
  exact congrFun ht l

/-- The block `T_S` of a transport on the quadrics of the del Pezzo surface. -/
def TS (T : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun j k => T j.succ k.succ

/-- The matrix `G` with `2 Ω(A x) T_S = G Ω(x)`. -/
def GS (A T : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun r r' => gS (trS A T r) r'

/-- **The transported rows of `Ω`.** -/
theorem Om_transport {A T : Matrix (Fin 6) (Fin 6) ℂ} (hT : Transports A T) (x : Fin 6 → ℂ) :
    (2 : ℂ) • (Om (A *ᵥ x) * TS T) = GS A T * Om x := by
  ext r k
  have h (i : Fin 6) := syz_classify _ (transported hT r) k.succ i
  have lhs : ((2 : ℂ) • (Om (A *ᵥ x) * TS T)) r k = ∑ i, x i * (2 * trS A T r k.succ i) := by
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    have e (j : Fin 5) : Om (A *ᵥ x) r j * TS T j k =
        ∑ i, x i * (T j.succ k.succ * ∑ a, A a i * (AZ a r j : ℂ)) := by
      rw [Om_mulVec_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [TS, Matrix.of_apply]
      ring
    simp only [e, trS, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have rhs : (GS A T * Om x) r k = ∑ r', gS (trS A T r) r' * ∑ i, x i * (AZ i r' k : ℂ) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Om_apply]
    simp only [GS, Matrix.of_apply]
  rw [lhs, rhs]
  simp only [h, rowS_succ, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Paper60.OpusBases.T1R9
