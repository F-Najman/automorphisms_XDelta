import Paper60.OpusBases.X98.Quad
import Paper60.OpusBases.X98.SyzData
import Paper60.OpusBases.X98.Lin

/-! # Linear syzygies: the quadrics of the del Pezzo surface are canonical

A *linear syzygy* of the ten quadrics is `s = (s₀, …, s₉)`, `sₖ ∈ ℂ⁷`, with
`Σₖ (sₖ · x) · xᵀ QC_k x = 0` for all `x` (`IsSyz`).

* `syz_zero`: every syzygy has `s₀ = 0`, i.e. the residual quadric `q_C = QC 0` never occurs (an
  evaluation certificate at seventeen integral points, `X98.SyzData`).
* `IsSyz.transport`: a transport `A` maps syzygies to syzygies.
* The nine quadrics `QC 1, …, QC 9` of the del Pezzo surface are contractions of syzygies
  (`σ_contr`). Transporting the contraction shows that `Aᵀ QC_l A` has no `QC 0`-component for
  `l ≠ 0` (`preserves_S`): every transport preserves the span of `QC 1, …, QC 9`. -/

namespace Paper60.OpusBases.X98

open Matrix Finset

/-- `s` is a linear syzygy of the ten quadrics. -/
def IsSyz (s : Fin 10 → Fin 7 → ℂ) : Prop :=
  ∀ x : Fin 7 → ℂ, ∑ k, (s k ⬝ᵥ x) * (x ⬝ᵥ (QC k *ᵥ x)) = 0

/-! ### Integral syzygies from the symmetrized coefficient tensor -/

/-- The coefficient tensor `Σₖ sₖᵢ QZ_k[a, b]`. -/
def tens (s : Fin 10 → Fin 7 → ℤ) (i a b : Fin 7) : ℤ := ∑ k, s k i * QZ k a b

/-- Its symmetrization. -/
def symT (s : Fin 10 → Fin 7 → ℤ) (i a b : Fin 7) : ℤ :=
  tens s i a b + tens s i b a + tens s a i b + tens s a b i + tens s b i a + tens s b a i

/-- The cubic monomial at a triple of indices. -/
def mon (x : Fin 7 → ℂ) (p : Fin 7 × Fin 7 × Fin 7) : ℂ := x p.1 * x p.2.1 * x p.2.2

theorem cubic_expand (s : Fin 10 → Fin 7 → ℤ) (x : Fin 7 → ℂ) :
    ∑ k, ((fun i => (s k i : ℂ)) ⬝ᵥ x) * (x ⬝ᵥ (QC k *ᵥ x)) =
      ∑ p : Fin 7 × Fin 7 × Fin 7, (tens s p.1 p.2.1 p.2.2 : ℂ) * mon x p := by
  have h1 : ∑ k, ((fun i => (s k i : ℂ)) ⬝ᵥ x) * (x ⬝ᵥ (QC k *ᵥ x)) =
      ∑ k, ∑ i, ∑ a, ∑ b, (s k i : ℂ) * (QZ k a b : ℂ) * (x i * x a * x b) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, mulVec, QC_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h2 : ∑ p : Fin 7 × Fin 7 × Fin 7, (tens s p.1 p.2.1 p.2.2 : ℂ) * mon x p =
      ∑ i, ∑ a, ∑ b, ∑ k, (s k i : ℂ) * (QZ k a b : ℂ) * (x i * x a * x b) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [tens, mon, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [h1, h2]
  calc ∑ k, ∑ i, ∑ a, ∑ b, (s k i : ℂ) * (QZ k a b : ℂ) * (x i * x a * x b)
      = ∑ i, ∑ k, ∑ a, ∑ b, (s k i : ℂ) * (QZ k a b : ℂ) * (x i * x a * x b) := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ k, ∑ b, (s k i : ℂ) * (QZ k a b : ℂ) * (x i * x a * x b) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ k, (s k i : ℂ) * (QZ k a b : ℂ) * (x i * x a * x b) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- A coordinate permutation of triples. -/
def perm3 (f : Fin 7 × Fin 7 × Fin 7 → Fin 7 × Fin 7 × Fin 7)
    (g : Fin 7 × Fin 7 × Fin 7 → Fin 7 × Fin 7 × Fin 7) (h1 : ∀ p, g (f p) = p)
    (h2 : ∀ p, f (g p) = p) : (Fin 7 × Fin 7 × Fin 7) ≃ (Fin 7 × Fin 7 × Fin 7) :=
  ⟨f, g, h1, h2⟩

theorem sum_perm (x : Fin 7 → ℂ) (u : Fin 7 × Fin 7 × Fin 7 → ℂ)
    (e : (Fin 7 × Fin 7 × Fin 7) ≃ (Fin 7 × Fin 7 × Fin 7)) (he : ∀ p, mon x (e p) = mon x p) :
    ∑ p, u (e p) * mon x p = ∑ p, u p * mon x p := by
  have : ∑ p, u (e p) * mon x p = ∑ p, u (e p) * mon x (e p) :=
    Finset.sum_congr rfl fun p _ => by rw [he]
  rw [this]
  exact Equiv.sum_comp e (fun p => u p * mon x p)

theorem isSyz_of_sym (s : Fin 10 → Fin 7 → ℤ) (h : ∀ i a b, symT s i a b = 0) :
    IsSyz (fun k i => (s k i : ℂ)) := by
  intro x
  rw [cubic_expand]
  set u : Fin 7 × Fin 7 × Fin 7 → ℂ := fun p => (tens s p.1 p.2.1 p.2.2 : ℂ)
  have e1 := sum_perm x u (perm3 (fun p => (p.1, p.2.2, p.2.1)) (fun p => (p.1, p.2.2, p.2.1))
    (fun _ => rfl) (fun _ => rfl)) (fun p => by simp only [perm3, Equiv.coe_fn_mk, mon]; ring)
  have e2 := sum_perm x u (perm3 (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2))
    (fun _ => rfl) (fun _ => rfl)) (fun p => by simp only [perm3, Equiv.coe_fn_mk, mon]; ring)
  have e3 := sum_perm x u (perm3 (fun p => (p.2.1, p.2.2, p.1)) (fun p => (p.2.2, p.1, p.2.1))
    (fun _ => rfl) (fun _ => rfl)) (fun p => by simp only [perm3, Equiv.coe_fn_mk, mon]; ring)
  have e4 := sum_perm x u (perm3 (fun p => (p.2.2, p.1, p.2.1)) (fun p => (p.2.1, p.2.2, p.1))
    (fun _ => rfl) (fun _ => rfl)) (fun p => by simp only [perm3, Equiv.coe_fn_mk, mon]; ring)
  have e5 := sum_perm x u (perm3 (fun p => (p.2.2, p.2.1, p.1)) (fun p => (p.2.2, p.2.1, p.1))
    (fun _ => rfl) (fun _ => rfl)) (fun p => by simp only [perm3, Equiv.coe_fn_mk, mon]; ring)
  simp only [perm3, Equiv.coe_fn_mk] at e1 e2 e3 e4 e5
  have hz : ∑ p : Fin 7 × Fin 7 × Fin 7, (u p + u (p.1, p.2.2, p.2.1) + u (p.2.1, p.1, p.2.2) +
      u (p.2.1, p.2.2, p.1) + u (p.2.2, p.1, p.2.1) + u (p.2.2, p.2.1, p.1)) * mon x p = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have := congrArg (Int.cast : ℤ → ℂ) (h p.1 p.2.1 p.2.2)
    simp only [symT, Int.cast_add, Int.cast_zero] at this
    simp only [u, this, zero_mul]
  simp only [add_mul, Finset.sum_add_distrib, e1, e2, e3, e4, e5] at hz
  have : (6 : ℂ) * ∑ p, u p * mon x p = 0 := by linear_combination hz
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

theorem σ_sym : ∀ (l : Fin 9) (i a b : Fin 7), symT (σZ l) i a b = 0 := by decide +kernel

theorem σ_isSyz (l : Fin 9) : IsSyz (fun k i => (σZ l k i : ℂ)) :=
  isSyz_of_sym _ (σ_sym l)

/-- The contraction of `σZ l` at `e_(vσ l)`. -/
def contr (l : Fin 9) (a b : Fin 7) : ℤ := ∑ k, σZ l k (vσ l) * QZ k a b

/-- The entries of the quadrics of the del Pezzo surface. -/
def QS9 (l : Fin 9) (a b : Fin 7) : ℤ := QZ l.succ a b

theorem σ_contr : ∀ (l : Fin 9) (a b : Fin 7), contr l a b = QS9 l a b := by
  decide +kernel

/-! ### The `q_C`-component of a syzygy vanishes -/

/-- `xᵀ QZ_k x` at the evaluation points. -/
def qv (m : Fin 17) (k : Fin 10) : ℤ := ∑ a, ∑ b, xZ m a * QZ k a b * xZ m b

/-- The evaluation functional at the `m`-th point. -/
def evM (m : Fin 17) (v : Fin 10 × Fin 7) : ℤ := xZ m v.2 * qv m v.1

/-- The target functional `s ↦ s₀ᵢ`. -/
def evT (i : Fin 7) (v : Fin 10 × Fin 7) : ℤ := if v.1 = 0 ∧ v.2 = i then 1 else 0

theorem ev_cert : ∀ (i : Fin 7) (v : Fin 10 × Fin 7),
    sdot (evLam i) (fun m => evM m v) = evD i * evT i v := by decide +kernel

theorem evD_ne : ∀ i, evD i ≠ 0 := by decide +kernel

/-- **The residual quadric occurs in no syzygy.** -/
theorem syz_zero (s : Fin 10 → Fin 7 → ℂ) (hs : IsSyz s) : s 0 = 0 := by
  funext i
  have hu : ∀ m, ∑ v : Fin 10 × Fin 7, (evM m v : ℂ) * s v.1 v.2 = 0 := by
    intro m
    have h := hs (fun a => (xZ m a : ℂ))
    have hq (k : Fin 10) : (fun a => (xZ m a : ℂ)) ⬝ᵥ (QC k *ᵥ fun a => (xZ m a : ℂ)) =
        (qv m k : ℂ) := by
      simp only [dotProduct, mulVec, QC_apply, qv, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [hq] at h
    rw [Fintype.sum_prod_type]
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, evM, Int.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h := lin_cert evM (evLam i) (evD i) (evT i) (evD_ne i) (ev_cert i)
    (fun v => s v.1 v.2) hu
  rw [Fintype.sum_prod_type] at h
  simp only [evT, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul] at h
  rw [Finset.sum_eq_single (0 : Fin 10) (fun b _ hb => by simp [hb]) (by simp)] at h
  simpa using h

/-! ### Transport of syzygies -/

theorem IsSyz.transport {A : Matrix (Fin 7) (Fin 7) ℂ} {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) {s : Fin 10 → Fin 7 → ℂ} (hs : IsSyz s) :
    IsSyz (fun m => ∑ k, T k m • (Aᵀ *ᵥ s k)) := by
  intro x
  have h := hs (A *ᵥ x)
  have hq (k : Fin 10) : (A *ᵥ x) ⬝ᵥ (QC k *ᵥ (A *ᵥ x)) = ∑ m, T k m * (x ⬝ᵥ (QC m *ᵥ x)) :=
    bilin_transport hT k x x
  have hd (k : Fin 10) : (Aᵀ *ᵥ s k) ⬝ᵥ x = s k ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct_mulVec, mulVec_transpose]
  simp only [hq, Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  rw [← h]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, hd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### Transports preserve the quadrics of the del Pezzo surface -/

/-- **`T l 0 = 0` for `l ≠ 0`**: `Aᵀ QC_l A` has no `q_C`-component. -/
theorem preserves_S {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0)
    {T : Matrix (Fin 10) (Fin 10) ℂ} (hT : Transports A T) (l : Fin 9) : T l.succ 0 = 0 := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  set σ : Fin 10 → Fin 7 → ℂ := fun k i => (σZ l k i : ℂ)
  set e : Fin 7 → ℂ := Pi.single (vσ l) 1
  set u : Fin 7 → ℂ := A⁻¹ *ᵥ e
  have hAu' : A *ᵥ u = e := by rw [mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec]
  set s' : Fin 10 → Fin 7 → ℂ := fun m => ∑ k, T k m • (Aᵀ *ᵥ σ k)
  have hs' : IsSyz s' := (σ_isSyz l).transport hT
  have h0 : s' 0 = 0 := syz_zero s' hs'
  -- the contraction
  have he (k : Fin 10) : σ k ⬝ᵥ e = (σZ l k (vσ l) : ℂ) := by
    simp [σ, e, dotProduct_single]
  have hcon : QC l.succ = ∑ k, (σ k ⬝ᵥ e) • QC k := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, he, smul_eq_mul, QC_apply]
    have h := congrArg (Int.cast : ℤ → ℂ) (σ_contr l a b)
    simp only [contr, QS9, Int.cast_sum, Int.cast_mul] at h
    rw [← h]
  have hk (k : Fin 10) : (Aᵀ *ᵥ σ k) ⬝ᵥ u = σ k ⬝ᵥ e := by
    rw [mulVec_transpose, ← dotProduct_mulVec, hAu']
  have hT' : ∀ l, Aᵀ * QC l * A = ∑ k, T l k • QC k := hT
  have key : Aᵀ * QC l.succ * A = ∑ m, (s' m ⬝ᵥ u) • QC m := by
    rw [hcon, Finset.mul_sum, Finset.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hT', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_smul]
    refine congrArg (fun c => c • QC m) ?_
    simp only [s', sum_dotProduct, smul_dotProduct, smul_eq_mul, hk]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hdiff : ∑ m, (T l.succ m - s' m ⬝ᵥ u) • QC m = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hT' l.succ, ← key, sub_self]
  have := congrFun (QC_indep hdiff) 0
  simp only [Pi.zero_apply, h0, zero_dotProduct, sub_zero] at this
  exact this

end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.syz_zero
#print axioms Paper60.OpusBases.X98.preserves_S
