import Paper60.OpusBases.DP6.Monomial
import Paper60.OpusBases.DP6.Torus
import Paper60.OpusBases.T1R12.TorusData

/-! # The canonical model of `X_Δ(36)` on the toric sextic del Pezzo surface

In the toric coordinates `z₀, …, z₆` of `T1R12.Forms` the ten quadrics through the canonical curve
are the nine binomials of `DP6` and the curve quadric

`C = z₁z₂ + ω z₂z₃ + ω z₃z₄ + z₄z₅ + ω² z₅z₆ + ω² z₆z₁`  (`ω² = −1 − ω`),

stored as `C = CA + ω CB` with `CA, CB` twice the symmetric matrices of `z₁z₂ + z₄z₅ − z₅z₆ − z₆z₁`
and `z₂z₃ + z₃z₄ − z₅z₆ − z₆z₁`. On the torus, `C` is supported on the six edge midpoints of twice the
hexagon; on the boundary it meets each line of the hexagon only at the vertices.

* **Step 1** (`step1`): a quadric of `Q` singular at a nonzero common zero `x` of `Q` lies in `QS`.
  Write it `Σ cₗ Bₗ + γ C`. On the torus (`x₀ ≠ 0`) pairing with the weight fields gives
  `γ · (Dₖ x)·(C x) = 0`, and `C = (D₁x)·(Cx) = (D₂x)·(Cx) = 0` has no solution there
  (`TorusData.torus_cert`, `72 t` in the ideal), so `γ = 0`. On the boundary (`x₀ = 0`), all
  products `xᵢxⱼ` vanish (`boundary_products`: the binomials kill the non-adjacent pairs, and
  `x_a x_b · C` the edges), so `x` is a multiple of a vertex `e_w`, and the entry of the quadric at
  the edge monomial `z_w z_{w+1}` is `γ` times a nonzero coefficient of `C`.
* **Vertices** (`hvert`): each binomial is singular at a vertex `e_v`, a common zero of `Q`.
* Hence (`DP6.classify`) every invertible transport of `Q` is monomial with one of the twelve
  admissible permutations (`classify12`).
* **Torus kernel** (`tc`): an invertible diagonal transport `diag(ν)` of `Q` is
  `ν₀ · (1, a, a², a, a², a, a²)` with `a³ = 1`: the six edge coefficients of `C` give
  `ν₁ν₂ = ν₂ν₃ = ⋯ = ν₆ν₁`, and two binomials give `ν₁² = ν₀ν₂`, `ν₂² = ν₀ν₁`. So two transports
  with the same permutation differ by such a factor (`kernel12`).
-/

namespace Paper60.OpusBases.T1R12

open Matrix Finset Paper60.OpusBases.DP6
open Paper60.L21 (ω ω_sq)

/-! ### `ω` -/

theorem ω_im : ω.im = Real.sqrt 3 / 2 := by
  simp [ω]

theorem ω_ne_zero : ω ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [ω_im, Complex.zero_im] at this
  have : Real.sqrt 3 = 0 := by linarith
  rw [Real.sqrt_eq_zero (by norm_num)] at this
  norm_num at this

theorem ω2_ne_zero : (-1 - ω : ℂ) ≠ 0 := by
  rw [show (-1 - ω : ℂ) = ω ^ 2 by rw [ω_sq]; ring]
  exact pow_ne_zero 2 ω_ne_zero

/-! ### The curve quadric -/

/-- Twice the symmetric matrix of `z₁z₂ + z₄z₅ − z₅z₆ − z₆z₁`. -/
def CAZ : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, -1; 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 1, 0, -1; 0, -1, 0, 0, 0, -1, 0]

/-- Twice the symmetric matrix of `z₂z₃ + z₃z₄ − z₅z₆ − z₆z₁`. -/
def CBZ : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 1, 0, 0, 0; 0, 0, 1, 0, 1, 0, 0;
    0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1; 0, -1, 0, 0, 0, -1, 0]

/-- The curve quadric over `ℂ`. -/
noncomputable def C : Matrix (Fin 7) (Fin 7) ℂ :=
  CAZ.map (Int.cast : ℤ → ℂ) + ω • CBZ.map (Int.cast : ℤ → ℂ)

/-- The ten quadrics: the nine binomials, then `C`. -/
noncomputable def QC (k : Fin 10) : Matrix (Fin 7) (Fin 7) ℂ :=
  if h : (k : ℕ) < 9 then B ⟨k, h⟩ else C

/-- The quadrics through the canonical model. -/
noncomputable def Q : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ) := Submodule.span ℂ (Set.range QC)

theorem CAZ_symm : CAZᵀ = CAZ := by decide
theorem CBZ_symm : CBZᵀ = CBZ := by decide

theorem C_symm : Cᵀ = C := by
  rw [C, transpose_add, transpose_smul, ← transpose_map, ← transpose_map, CAZ_symm, CBZ_symm]

theorem QC_symm (k : Fin 10) : (QC k)ᵀ = QC k := by
  rw [QC]
  split_ifs
  · exact B_symm _
  · exact C_symm

theorem QC_lt (k : Fin 10) (h : (k : ℕ) < 9) : QC k = B ⟨k, h⟩ := by
  simp [QC, h]

theorem QC_castSucc (l : Fin 9) : QC l.castSucc = B l := QC_lt _ l.isLt

theorem QC_last : QC (Fin.last 9) = C := by
  simp [QC]

theorem QC_mem_Q (k : Fin 10) : QC k ∈ Q := Submodule.subset_span ⟨k, rfl⟩

theorem B_mem_Q (l : Fin 9) : B l ∈ Q := QC_castSucc l ▸ QC_mem_Q _

theorem C_mem_Q : C ∈ Q := QC_last ▸ QC_mem_Q _

theorem mem_Q {E : Matrix (Fin 7) (Fin 7) ℂ} (hE : E ∈ Q) :
    ∃ c : Fin 9 → ℂ, ∃ γ : ℂ, E = ∑ l, c l • B l + γ • C := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hE
  refine ⟨fun l => c l.castSucc, c (Fin.last 9), ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [QC_castSucc, QC_last]

theorem sum_mem_QS (c : Fin 9 → ℂ) : ∑ l, c l • B l ∈ QS :=
  Submodule.sum_mem _ fun l _ => QS.smul_mem _ (B_mem_QS l)

/-- The value of `C`. -/
theorem qf_C (x : Fin 7 → ℂ) :
    qf C x = 2 * (x 1 * x 2 + ω * (x 2 * x 3) + ω * (x 3 * x 4) + x 4 * x 5 +
      (-1 - ω) * (x 5 * x 6) + (-1 - ω) * (x 6 * x 1)) := by
  simp [qf, C, CAZ, CBZ, dotProduct, mulVec, Fin.sum_univ_seven]
  ring

/-! ### Step 1 on the torus -/

theorem H0_eq {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) : H0 s t = s ^ 2 * t ^ 2 * qf C (tv s t) := by
  rw [qf_C]
  simp only [H0, tv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem H1_eq {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    H1 s t = s ^ 2 * t ^ 2 * ((D1 *ᵥ tv s t) ⬝ᵥ (C *ᵥ tv s t)) := by
  simp [H1, D1, tv, C, CAZ, CBZ, dotProduct, mulVec, Fin.sum_univ_seven, w1]
  field_simp
  ring

theorem H2_eq {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    H2 s t = s ^ 2 * t ^ 2 * ((D2 *ᵥ tv s t) ⬝ᵥ (C *ᵥ tv s t)) := by
  simp [H2, D2, tv, C, CAZ, CBZ, dotProduct, mulVec, Fin.sum_univ_seven, w2]
  field_simp
  ring

/-- **The curve is smooth on the torus**: no torus point of the surface lies on `C` with both
weight derivatives vanishing. -/
theorem torus_free {x : Fin 7 → ℂ} (hB : ∀ l, qf (B l) x = 0) (h0 : x 0 ≠ 0)
    (hC : qf C x = 0) (g1 : (D1 *ᵥ x) ⬝ᵥ (C *ᵥ x) = 0) (g2 : (D2 *ᵥ x) ⬝ᵥ (C *ᵥ x) = 0) :
    False := by
  obtain ⟨hs, ht, hx⟩ := torus_param hB h0
  obtain ⟨s, hsd⟩ : ∃ s, s = x 1 / x 0 := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t, t = x 3 / x 0 := ⟨_, rfl⟩
  rw [← hsd, ← htd] at hx
  rw [← hsd] at hs
  rw [← htd] at ht
  have hsq : x 0 ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have c0 : qf C (tv s t) = 0 := by
    have := hC
    rw [hx, qf_smul_vec] at this
    exact (mul_eq_zero.mp this).resolve_left hsq
  have c1 : (D1 *ᵥ tv s t) ⬝ᵥ (C *ᵥ tv s t) = 0 := by
    have := g1
    rw [hx, pair_smul] at this
    exact (mul_eq_zero.mp this).resolve_left hsq
  have c2 : (D2 *ᵥ tv s t) ⬝ᵥ (C *ᵥ tv s t) = 0 := by
    have := g2
    rw [hx, pair_smul] at this
    exact (mul_eq_zero.mp this).resolve_left hsq
  have key := torus_cert s t
  rw [H0_eq hs ht, H1_eq hs ht, H2_eq hs ht, c0, c1, c2] at key
  simp only [mul_zero, add_zero] at key
  exact ht (by linear_combination key / 72)

/-! ### Step 1 on the boundary -/

/-- On the boundary `x₀ = 0`, all products of two distinct coordinates of a common zero of `Q`
vanish. -/
theorem boundary_products {x : Fin 7 → ℂ} (hB : ∀ l, qf (B l) x = 0) (h0 : x 0 = 0)
    (hC : qf C x = 0) : ∀ i j : Fin 7, i ≠ j → x i * x j = 0 := by
  obtain ⟨p14, p25, p36, p13, p24, p35, p46, p15, p26⟩ := boundary_eqs hB h0
  have hc : x 1 * x 2 + ω * (x 2 * x 3) + ω * (x 3 * x 4) + x 4 * x 5 + (-1 - ω) * (x 5 * x 6) +
      (-1 - ω) * (x 6 * x 1) = 0 := by
    rw [qf_C] at hC
    linear_combination hC / 2
  have sq0 : ∀ {c y : ℂ}, c ≠ 0 → c * y ^ 2 = 0 → y = 0 := fun hc h ↦
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_left hc)
  have e12 : x 1 * x 2 = 0 := sq0 one_ne_zero (by
    linear_combination (x 1 * x 2) * hc - ω * (x 2 * x 2) * p13 - ω * (x 2 * x 4) * p13 -
      (x 2 * x 5) * p14 - (-1 - ω) * (x 2 * x 6) * p15 - (-1 - ω) * (x 1 * x 1) * p26)
  have e23 : x 2 * x 3 = 0 := sq0 ω_ne_zero (by
    linear_combination (x 2 * x 3) * hc - (x 2 * x 2) * p13 - ω * (x 3 * x 3) * p24 -
      (x 3 * x 5) * p24 - (-1 - ω) * (x 3 * x 6) * p25 - (-1 - ω) * (x 2 * x 6) * p13)
  have e34 : x 3 * x 4 = 0 := sq0 ω_ne_zero (by
    linear_combination (x 3 * x 4) * hc - (x 2 * x 4) * p13 - ω * (x 3 * x 3) * p24 -
      (x 4 * x 4) * p35 - (-1 - ω) * (x 4 * x 6) * p35 - (-1 - ω) * (x 4 * x 6) * p13)
  have e45 : x 4 * x 5 = 0 := sq0 one_ne_zero (by
    linear_combination (x 4 * x 5) * hc - (x 2 * x 5) * p14 - ω * (x 3 * x 5) * p24 -
      ω * (x 4 * x 4) * p35 - (-1 - ω) * (x 5 * x 5) * p46 - (-1 - ω) * (x 5 * x 6) * p14)
  have e56 : x 5 * x 6 = 0 := sq0 ω2_ne_zero (by
    linear_combination (x 5 * x 6) * hc - (x 2 * x 6) * p15 - ω * (x 3 * x 6) * p25 -
      ω * (x 4 * x 6) * p35 - (x 5 * x 5) * p46 - (-1 - ω) * (x 6 * x 6) * p15)
  have e61 : x 6 * x 1 = 0 := sq0 ω2_ne_zero (by
    linear_combination (x 6 * x 1) * hc - (x 1 * x 1) * p26 - ω * (x 2 * x 6) * p13 -
      ω * (x 4 * x 6) * p13 - (x 5 * x 6) * p14 - (-1 - ω) * (x 6 * x 6) * p15)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | assumption
    | rwa [mul_comm]
    | simp [h0]

/-- On the boundary, a nonzero common zero of `Q` is a multiple of a vertex. -/
theorem boundary_vertex {x : Fin 7 → ℂ} (hB : ∀ l, qf (B l) x = 0) (h0 : x 0 = 0)
    (hC : qf C x = 0) (hx : x ≠ 0) : ∃ w : Fin 7, w ≠ 0 ∧ x w ≠ 0 ∧ x = x w • Pi.single w 1 := by
  have hp := boundary_products hB h0 hC
  obtain ⟨w, hw⟩ : ∃ w, x w ≠ 0 := by
    by_contra h
    exact hx (funext fun i ↦ not_not.mp fun hi ↦ h ⟨i, hi⟩)
  refine ⟨w, fun h ↦ hw (h ▸ h0), hw, ?_⟩
  funext i
  by_cases hi : i = w
  · subst hi
    simp
  · have hxi : x i = 0 := (mul_eq_zero.mp (hp w i (Ne.symm hi))).resolve_left hw
    simp [hxi, hi]

/-- The next vertex on the hexagon. -/
def nxt : Fin 7 → Fin 7 := ![0, 2, 3, 4, 5, 6, 1]

theorem BZ_edge : ∀ (l : Fin 9) (w : Fin 7), w ≠ 0 → BZ l (nxt w) w = 0 := by decide

theorem C_edge : ∀ w : Fin 7, w ≠ 0 → C (nxt w) w ≠ 0 := by
  intro w hw
  fin_cases w
  · exact absurd rfl hw
  all_goals simp [C, CAZ, CBZ, nxt, ω_ne_zero]
  all_goals exact ω2_ne_zero

theorem boundary_gamma {w : Fin 7} (hw : w ≠ 0) {a : ℂ} (ha : a ≠ 0) (c : Fin 9 → ℂ) (γ : ℂ)
    (hE : (∑ l, c l • B l + γ • C) *ᵥ (a • Pi.single w 1) = 0) : γ = 0 := by
  have h := congrFun hE (nxt w)
  rw [mulVec_smul, mulVec_single_one] at h
  simp only [Pi.smul_apply, Matrix.col_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  have hb : ∀ l, B l (nxt w) w = 0 := fun l => by simp [B, BZ_edge l w hw]
  simp only [hb, mul_zero, Finset.sum_const_zero, zero_add] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ha
  · exact (mul_eq_zero.mp h).resolve_right (C_edge w hw)

/-- **Step 1.** -/
theorem step1 (x : Fin 7 → ℂ) (hx : x ≠ 0) (hZ : InZ Q x) (E : Matrix (Fin 7) (Fin 7) ℂ)
    (hE : E ∈ Q) (hEx : E *ᵥ x = 0) : E ∈ QS := by
  obtain ⟨c, γ, rfl⟩ := mem_Q hE
  suffices hγ : γ = 0 by
    rw [hγ, zero_smul, add_zero]
    exact sum_mem_QS c
  have hB : ∀ l, qf (B l) x = 0 := fun l => hZ _ (B_mem_Q l)
  have hC : qf C x = 0 := hZ _ C_mem_Q
  by_cases h0 : x 0 = 0
  · obtain ⟨w, hw, hxw, hxe⟩ := boundary_vertex hB h0 hC hx
    rw [hxe] at hEx
    exact boundary_gamma hw hxw c γ hEx
  · obtain ⟨g1, g2⟩ := gamma_euler hB c γ C hEx
    by_contra hγ
    exact torus_free hB h0 hC ((mul_eq_zero.mp g1).resolve_left hγ)
      ((mul_eq_zero.mp g2).resolve_left hγ)

/-! ### The vertices -/

/-- A vertex at which the `l`-th binomial is singular. -/
def vert : Fin 9 → Fin 7 := ![2, 1, 1, 4, 1, 1, 1, 2, 3]

theorem BZ_vert : ∀ (l : Fin 9) (i : Fin 7), BZ l i (vert l) = 0 := by decide

theorem BZ_diag_vert : ∀ (k l : Fin 9), BZ k (vert l) (vert l) = 0 := by decide

theorem C_diag (v : Fin 7) : C v v = 0 := by
  fin_cases v <;> simp [C, CAZ, CBZ]

theorem QC_vert (k : Fin 10) (v : Fin 7) (hv : ∃ l, vert l = v) : QC k v v = 0 := by
  obtain ⟨l, rfl⟩ := hv
  rw [QC]
  split_ifs with h
  · simp [B, BZ_diag_vert]
  · exact C_diag _

theorem qf_single (M : Matrix (Fin 7) (Fin 7) ℂ) (v : Fin 7) : qf M (Pi.single v 1) = M v v := by
  simp [qf, Matrix.col_apply]

theorem hvert : ∀ l, ∃ p : Fin 7 → ℂ, p ≠ 0 ∧ InZ Q p ∧ B l *ᵥ p = 0 := by
  intro l
  refine ⟨Pi.single (vert l) 1, fun h => by simpa using congrFun h (vert l), ?_, ?_⟩
  · apply InZ.of_span
    rintro _ ⟨k, rfl⟩
    rw [qf_single]
    exact QC_vert k _ ⟨l, rfl⟩
  · funext i
    rw [mulVec_single_one]
    simp [B, BZ_vert l i]

/-! ### Classification -/

/-- **Every invertible transport of `Q` is monomial with an admissible permutation.** -/
theorem classify12 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : Pres Q A) (hdet : A.det ≠ 0) :
    ∃ π : Fin 7 → Fin 7, (∀ i j, A i j ≠ 0 ↔ i = π j) ∧ (π 0, π 1, π 3) ∈ goodSet ∧
      ∀ j, wt (π j) = aff (π 0) (π 1) (π 3) j :=
  classify step1 (span_of_vert B_mem_Q hvert) hA hdet

/-! ### The torus kernel -/

/-- The value of `Phi` on a quadric of `Q` is proportional to its value on `C`. -/
theorem phi_of_mem {E : Matrix (Fin 7) (Fin 7) ℂ} (hE : E ∈ Q) :
    ∃ γ : ℂ, ∀ k, Phi k E = γ * Phi k C := by
  obtain ⟨c, γ, rfl⟩ := mem_Q hE
  refine ⟨γ, fun k => ?_⟩
  rw [map_add, map_sum, map_smul]
  simp [Phi_B]

/-- The six edge coefficients of `C` after a diagonal change of coordinates. -/
theorem phi_diag_C (ν : Fin 7 → ℂ) :
    Phi 7 ((diagonal ν)ᵀ * C * diagonal ν) = 2 * (ν 1 * ν 2) ∧
      Phi 8 ((diagonal ν)ᵀ * C * diagonal ν) = 2 * ω * (ν 2 * ν 3) ∧
      Phi 9 ((diagonal ν)ᵀ * C * diagonal ν) = 2 * ω * (ν 3 * ν 4) ∧
      Phi 10 ((diagonal ν)ᵀ * C * diagonal ν) = 2 * (ν 4 * ν 5) ∧
      Phi 11 ((diagonal ν)ᵀ * C * diagonal ν) = 2 * (-1 - ω) * (ν 5 * ν 6) ∧
      Phi 12 ((diagonal ν)ᵀ * C * diagonal ν) = 2 * (-1 - ω) * (ν 6 * ν 1) := by
  simp only [Phi_apply, PhiR, diagonal_transpose, diagonal_mul, mul_diagonal]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_seven, wsum, U19, w1, w2, C, CAZ, CBZ] <;> ring

theorem phi_C : Phi 7 C = 2 ∧ Phi 8 C = 2 * ω ∧ Phi 9 C = 2 * ω ∧ Phi 10 C = 2 ∧
    Phi 11 C = 2 * (-1 - ω) ∧ Phi 12 C = 2 * (-1 - ω) := by
  have h := phi_diag_C (fun _ => 1)
  simp only [diagonal_one, transpose_one, Matrix.one_mul, mul_one] at h
  exact h

/-- `C` has no vertex monomials. -/
theorem phi_C_vert : Phi 2 C = 0 ∧ Phi 3 C = 0 := by
  simp only [Phi_apply, PhiR]
  refine ⟨?_, ?_⟩ <;> simp [Fin.sum_univ_seven, wsum, U19, w1, w2, C, CAZ, CBZ]

/-- The vertex coefficients of the binomials `z₁z₃ − z₀z₂`, `z₂z₄ − z₀z₃` after a diagonal
change of coordinates. -/
theorem phi_diag_B (ν : Fin 7 → ℂ) :
    Phi 2 ((diagonal ν)ᵀ * B 3 * diagonal ν) = 2 * (ν 1 * ν 3) - 2 * (ν 0 * ν 2) ∧
      Phi 3 ((diagonal ν)ᵀ * B 4 * diagonal ν) = 2 * (ν 2 * ν 4) - 2 * (ν 0 * ν 3) := by
  simp only [Phi_apply, PhiR, diagonal_transpose, diagonal_mul, mul_diagonal]
  refine ⟨?_, ?_⟩ <;>
    simp [Fin.sum_univ_seven, wsum, U19, w1, w2, B, BZ, binom, mon] <;> ring

/-- The torus elements fixing the curve: `χ(a)ᵢ = a^{f(wt i)}`, `f(m₁, m₂) = m₁ + m₂ mod 3`. -/
def chi (a : ℂ) : Fin 7 → ℂ := ![1, a, a ^ 2, a, a ^ 2, a, a ^ 2]

/-- **The torus kernel**: an invertible diagonal transport of `Q` is `ν₀ · χ(a)` with `a³ = 1`. -/
theorem tc {ν : Fin 7 → ℂ} (hν : ∀ i, ν i ≠ 0) (hP : Pres Q (diagonal ν)) :
    (ν 1 / ν 0) ^ 3 = 1 ∧ ν = ν 0 • chi (ν 1 / ν 0) := by
  obtain ⟨γ, hγ⟩ := phi_of_mem (hP C C_mem_Q)
  obtain ⟨d7, d8, d9, d10, d11, d12⟩ := phi_diag_C ν
  obtain ⟨c7, c8, c9, c10, c11, c12⟩ := phi_C
  have hω := ω_ne_zero
  have hω2 := ω2_ne_zero
  have s12 : ν 1 * ν 2 = γ := by
    have e := hγ 7; rw [d7, c7] at e; linear_combination e / 2
  have s23 : ν 2 * ν 3 = γ := by
    have e := hγ 8; rw [d8, c8] at e
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hω) (by linear_combination e)
  have s34 : ν 3 * ν 4 = γ := by
    have e := hγ 9; rw [d9, c9] at e
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hω) (by linear_combination e)
  have s45 : ν 4 * ν 5 = γ := by
    have e := hγ 10; rw [d10, c10] at e; linear_combination e / 2
  have s56 : ν 5 * ν 6 = γ := by
    have e := hγ 11; rw [d11, c11] at e
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hω2) (by linear_combination e)
  obtain ⟨v2, v3⟩ := phi_C_vert
  obtain ⟨b3, b4⟩ := phi_diag_B ν
  have h3 : ν 1 * ν 3 = ν 0 * ν 2 := by
    obtain ⟨δ, hδ⟩ := phi_of_mem (hP _ (B_mem_Q 3))
    have e := hδ 2; rw [b3, v2, mul_zero] at e; linear_combination e / 2
  have h4 : ν 2 * ν 4 = ν 0 * ν 3 := by
    obtain ⟨δ, hδ⟩ := phi_of_mem (hP _ (B_mem_Q 4))
    have e := hδ 3; rw [b4, v3, mul_zero] at e; linear_combination e / 2
  have n0 := hν 0
  have n1 := hν 1
  have n2 := hν 2
  have n3 := hν 3
  have n4 := hν 4
  have n5 := hν 5
  -- `ν₃ = ν₁`, `ν₄ = ν₂`, `ν₅ = ν₃`, `ν₆ = ν₄`
  have k3 : ν 3 = ν 1 := mul_left_cancel₀ n2 (by linear_combination s23 - s12)
  have k4 : ν 4 = ν 2 := mul_left_cancel₀ n3 (by linear_combination s34 - s23)
  have k5 : ν 5 = ν 3 := mul_left_cancel₀ n4 (by linear_combination s45 - s34)
  have k6 : ν 6 = ν 4 := mul_left_cancel₀ n5 (by linear_combination s56 - s45)
  obtain ⟨a, ha_def⟩ : ∃ a, a = ν 1 / ν 0 := ⟨_, rfl⟩
  rw [← ha_def]
  have ha : ν 1 = ν 0 * a := by rw [ha_def, mul_div_cancel₀ _ n0]
  -- `ν₁² = ν₀ν₂` and `ν₂² = ν₀ν₁`
  have q1 : ν 2 = ν 0 * a ^ 2 := mul_left_cancel₀ n0 (by
    linear_combination -h3 + ν 1 * k3 + (ν 1 + ν 0 * a) * ha)
  have q2 : ν 2 * ν 2 = ν 0 * ν 1 := by linear_combination h4 - ν 2 * k4 + ν 0 * k3
  have hn3 : ν 0 ^ 3 * a ≠ 0 := mul_ne_zero (pow_ne_zero 3 n0) (by
    intro h; apply n1; rw [ha, h, mul_zero])
  refine ⟨?_, ?_⟩
  · exact mul_left_cancel₀ hn3 (by
      linear_combination ν 0 * q2 - (ν 2 + ν 0 * a ^ 2) * ν 0 * q1 + ν 0 ^ 2 * ha)
  · funext i
    fin_cases i
    · change ν 0 = ν 0 * 1
      rw [mul_one]
    · exact ha
    · exact q1
    · change ν 3 = ν 0 * a
      rw [k3, ha]
    · change ν 4 = ν 0 * a ^ 2
      rw [k4, q1]
    · change ν 5 = ν 0 * a
      rw [k5, k3, ha]
    · change ν 6 = ν 0 * a ^ 2
      rw [k6, k4, q1]

/-- **Two transports with the same permutation differ by a torus element of the curve.** -/
theorem kernel12 {A A' : Matrix (Fin 7) (Fin 7) ℂ} (hA : Pres Q A) (hA' : Pres Q A')
    (hdet' : A'.det ≠ 0) {π : Fin 7 → Fin 7} (h : ∀ i j, A i j ≠ 0 ↔ i = π j)
    (h' : ∀ i j, A' i j ≠ 0 ↔ i = π j) :
    ∃ ν : Fin 7 → ℂ, (∀ j, ν j ≠ 0) ∧ A = A' * diagonal ν ∧ (ν 1 / ν 0) ^ 3 = 1 ∧
      ν = ν 0 • chi (ν 1 / ν 0) := by
  obtain ⟨ν, hν, hAν⟩ := eq_mul_diagonal h h'
  have hu : IsUnit A'.det := isUnit_iff_ne_zero.mpr hdet'
  have hG : diagonal ν = A'⁻¹ * A := by
    rw [hAν, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  have hPG : Pres Q (diagonal ν) := hG ▸ (hA'.inv hdet').mul hA
  obtain ⟨t3, tχ⟩ := tc hν hPG
  exact ⟨ν, hν, hAν, t3, tχ⟩

end Paper60.OpusBases.T1R12

#print axioms Paper60.OpusBases.T1R12.step1
#print axioms Paper60.OpusBases.T1R12.classify12
#print axioms Paper60.OpusBases.T1R12.kernel12
