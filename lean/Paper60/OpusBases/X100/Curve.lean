import Paper60.OpusBases.DP6.Monomial
import Paper60.OpusBases.DP6.Torus
import Paper60.OpusBases.X100.TorusData

/-! # The canonical model of X₀(100) on the toric sextic del Pezzo surface

In the toric coordinates `z₀, …, z₆` of `X100.Forms` the ten quadrics through the canonical curve are
the nine binomials of `DP6` and the curve quadric `C` (`CZ`, twice its symmetric matrix):

`C = 2z₀² − 2z₀z₁ − 2z₀z₂ + 2z₀z₃ − 2z₀z₄ − 2z₀z₅ + 2z₀z₆ + z₁z₂ − z₂z₃ − z₃z₄ + z₄z₅ − z₅z₆ − z₁z₆`.

`Q` is their span. On the torus, `C` is the Laurent polynomial with the thirteen lattice points of
twice the hexagon other than the doubled vertices; on the boundary it meets each line of the hexagon
only at the vertices.

* **Step 1** (`step1`): a quadric of `Q` singular at a nonzero common zero `x` of `Q` lies in `QS`.
  Write it `Σ cₗ Bₗ + γ C`. On the torus (`x₀ ≠ 0`) pairing with the weight fields gives
  `γ · (Dₖ x)·(C x) = 0`, and `C = (D₁x)·(Cx) = (D₂x)·(Cx) = 0` has no solution there
  (`TorusData.torus_cert`), so `γ = 0`. On the boundary (`x₀ = 0`), `x` is a multiple of a vertex
  `e_w` (`boundary_vertex`), and the entry of the quadric at the edge monomial `z_w z_{w+1}` is `γ`
  times a nonzero coefficient of `C`.
* **Vertices** (`hvert`): each binomial is singular at a vertex `e_v`, a common zero of `Q`.
* Hence (`DP6.classify`) every invertible transport of `Q` is monomial with one of the twelve
  admissible permutations (`classify100`).
* **Torus kernel** (`tc`): a diagonal matrix transporting `C` into `Q` is scalar, because the
  coefficients of `C` at the centre and at the six vertices are nonzero. So two transports with the
  same permutation are proportional (`kernel100`).
-/

namespace Paper60.OpusBases.X100

open Matrix Finset Paper60.OpusBases.DP6

/-- Twice the symmetric matrix of the curve quadric `C`. -/
def CZ : Matrix (Fin 7) (Fin 7) ℤ :=
  !![4, -2, -2, 2, -2, -2, 2; -2, 0, 1, 0, 0, 0, -1; -2, 1, 0, -1, 0, 0, 0; 2, 0, -1, 0, -1, 0, 0;
    -2, 0, 0, -1, 0, 1, 0; -2, 0, 0, 0, 1, 0, -1; 2, -1, 0, 0, 0, -1, 0]

/-- The curve quadric over `ℂ`. -/
def C : Matrix (Fin 7) (Fin 7) ℂ := CZ.map (Int.cast : ℤ → ℂ)

/-- The ten quadrics: the nine binomials, then `C`. -/
def QZ (k : Fin 10) : Matrix (Fin 7) (Fin 7) ℤ := if h : (k : ℕ) < 9 then BZ ⟨k, h⟩ else CZ

/-- The ten quadrics over `ℂ`. -/
def QC (k : Fin 10) : Matrix (Fin 7) (Fin 7) ℂ := (QZ k).map (Int.cast : ℤ → ℂ)

/-- The quadrics through the canonical model. -/
def Q : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ) := Submodule.span ℂ (Set.range QC)

theorem QZ_symm : ∀ k, (QZ k)ᵀ = QZ k := by decide

theorem QC_symm (k : Fin 10) : (QC k)ᵀ = QC k := by
  rw [QC, ← Matrix.transpose_map, QZ_symm]

theorem QC_lt (k : Fin 10) (h : (k : ℕ) < 9) : QC k = B ⟨k, h⟩ := by
  simp [QC, QZ, h, B]

theorem QC_castSucc (l : Fin 9) : QC l.castSucc = B l := QC_lt _ l.isLt

theorem QC_last : QC (Fin.last 9) = C := by
  simp [QC, QZ, C]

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
    qf C x = 2 * (2 * x 0 ^ 2 - 2 * (x 0 * x 1) - 2 * (x 0 * x 2) + 2 * (x 0 * x 3) -
      2 * (x 0 * x 4) - 2 * (x 0 * x 5) + 2 * (x 0 * x 6) + x 1 * x 2 - x 2 * x 3 - x 3 * x 4 +
      x 4 * x 5 - x 5 * x 6 - x 1 * x 6) := by
  simp [qf, C, CZ, dotProduct, mulVec, Fin.sum_univ_seven]
  ring

/-! ### Step 1 on the torus -/

theorem H0_eq {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) : H0 s t = s ^ 2 * t ^ 2 * qf C (tv s t) := by
  simp [H0, qf, tv, C, CZ, dotProduct, mulVec, Fin.sum_univ_seven]
  field_simp
  ring

theorem H1_eq {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    H1 s t = s ^ 2 * t ^ 2 * ((D1 *ᵥ tv s t) ⬝ᵥ (C *ᵥ tv s t)) := by
  simp [H1, D1, tv, C, CZ, dotProduct, mulVec, Fin.sum_univ_seven, w1]
  field_simp
  ring

theorem H2_eq {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    H2 s t = s ^ 2 * t ^ 2 * ((D2 *ᵥ tv s t) ⬝ᵥ (C *ᵥ tv s t)) := by
  simp [H2, D2, tv, C, CZ, dotProduct, mulVec, Fin.sum_univ_seven, w2]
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
  exact mul_ne_zero (mul_ne_zero (by norm_num : (400 : ℂ) ≠ 0) hs) ht
    (by rw [← mul_assoc] at key; exact key)

/-! ### Step 1 on the boundary -/

/-- On the boundary, a nonzero common zero of `Q` is a multiple of a vertex. -/
theorem boundary_vertex {x : Fin 7 → ℂ} (hB : ∀ l, qf (B l) x = 0) (h0 : x 0 = 0)
    (hC : qf C x = 0) (hx : x ≠ 0) : ∃ w : Fin 7, w ≠ 0 ∧ x w ≠ 0 ∧ x = x w • Pi.single w 1 := by
  obtain ⟨p14, p25, p36, p13, p24, p35, p46, p15, p26⟩ := boundary_eqs hB h0
  have hc : x 1 * x 2 - x 2 * x 3 - x 3 * x 4 + x 4 * x 5 - x 5 * x 6 - x 1 * x 6 = 0 := by
    rw [qf_C, h0] at hC
    linear_combination hC / 2
  have single_eq : ∀ w : Fin 7, (∀ i, i ≠ w → x i = 0) → x = x w • Pi.single w 1 := by
    intro w hw
    funext i
    by_cases hi : i = w
    · subst hi
      simp
    · simp [hw i hi, hi]
  by_cases h1 : x 1 = 0
  · by_cases h2 : x 2 = 0
    · by_cases h3 : x 3 = 0
      · by_cases h4 : x 4 = 0
        · by_cases h5 : x 5 = 0
          · by_cases h6 : x 6 = 0
            · refine absurd (funext fun i => ?_) hx
              fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6]
            · refine ⟨6, by decide, h6, single_eq 6 fun i hi => ?_⟩
              fin_cases i <;> simp [h0, h1, h2, h3, h4, h5] at hi ⊢
          · have h6 : x 6 = 0 := by
              have : x 5 * x 6 = 0 := by rw [h1, h3, h4] at hc; linear_combination -hc
              exact (mul_eq_zero.mp this).resolve_left h5
            refine ⟨5, by decide, h5, single_eq 5 fun i hi => ?_⟩
            fin_cases i <;> simp [h0, h1, h2, h3, h4, h6] at hi ⊢
        · have h6 : x 6 = 0 := (mul_eq_zero.mp p46).resolve_left h4
          have h5 : x 5 = 0 := by
            have : x 4 * x 5 = 0 := by rw [h1, h3, h6] at hc; linear_combination hc
            exact (mul_eq_zero.mp this).resolve_left h4
          refine ⟨4, by decide, h4, single_eq 4 fun i hi => ?_⟩
          fin_cases i <;> simp [h0, h1, h2, h3, h5, h6] at hi ⊢
      · have h5 : x 5 = 0 := (mul_eq_zero.mp p35).resolve_left h3
        have h6 : x 6 = 0 := (mul_eq_zero.mp p36).resolve_left h3
        have h4 : x 4 = 0 := by
          have : x 3 * x 4 = 0 := by rw [h1, h2, h5] at hc; linear_combination -hc
          exact (mul_eq_zero.mp this).resolve_left h3
        refine ⟨3, by decide, h3, single_eq 3 fun i hi => ?_⟩
        fin_cases i <;> simp [h0, h1, h2, h4, h5, h6] at hi ⊢
    · have h4 : x 4 = 0 := (mul_eq_zero.mp p24).resolve_left h2
      have h5 : x 5 = 0 := (mul_eq_zero.mp p25).resolve_left h2
      have h6 : x 6 = 0 := (mul_eq_zero.mp p26).resolve_left h2
      have h3 : x 3 = 0 := by
        have : x 2 * x 3 = 0 := by rw [h1, h4, h5] at hc; linear_combination -hc
        exact (mul_eq_zero.mp this).resolve_left h2
      refine ⟨2, by decide, h2, single_eq 2 fun i hi => ?_⟩
      fin_cases i <;> simp [h0, h1, h3, h4, h5, h6] at hi ⊢
  · have h3 : x 3 = 0 := (mul_eq_zero.mp p13).resolve_left h1
    have h4 : x 4 = 0 := (mul_eq_zero.mp p14).resolve_left h1
    have h5 : x 5 = 0 := (mul_eq_zero.mp p15).resolve_left h1
    have h26 : x 2 = x 6 := by
      have : x 1 * (x 2 - x 6) = 0 := by rw [h3, h4, h5] at hc; linear_combination hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1)
    have h2 : x 2 = 0 := by
      have : x 2 * x 2 = 0 := by rw [← h26] at p26; exact p26
      exact mul_self_eq_zero.mp this
    have h6 : x 6 = 0 := h26 ▸ h2
    refine ⟨1, by decide, h1, single_eq 1 fun i hi => ?_⟩
    fin_cases i <;> simp [h0, h2, h3, h4, h5, h6] at hi ⊢

/-- The next vertex on the hexagon. -/
def nxt : Fin 7 → Fin 7 := ![0, 2, 3, 4, 5, 6, 1]

theorem BZ_edge : ∀ (l : Fin 9) (w : Fin 7), w ≠ 0 → BZ l (nxt w) w = 0 := by decide

theorem CZ_edge : ∀ w : Fin 7, w ≠ 0 → CZ (nxt w) w ≠ 0 := by decide

theorem boundary_gamma {w : Fin 7} (hw : w ≠ 0) {a : ℂ} (ha : a ≠ 0) (c : Fin 9 → ℂ) (γ : ℂ)
    (hE : (∑ l, c l • B l + γ • C) *ᵥ (a • Pi.single w 1) = 0) : γ = 0 := by
  have h := congrFun hE (nxt w)
  rw [mulVec_smul, mulVec_single_one] at h
  simp only [Pi.smul_apply, Matrix.col_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  have hb : ∀ l, B l (nxt w) w = 0 := fun l => by simp [B, BZ_edge l w hw]
  simp only [hb, mul_zero, Finset.sum_const_zero, zero_add] at h
  have hc : C (nxt w) w ≠ 0 := by simpa [C] using CZ_edge w hw
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ha
  · exact (mul_eq_zero.mp h).resolve_right hc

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

theorem QZ_vert : ∀ (k : Fin 10) (l : Fin 9), QZ k (vert l) (vert l) = 0 := by decide

theorem qf_single (M : Matrix (Fin 7) (Fin 7) ℂ) (v : Fin 7) : qf M (Pi.single v 1) = M v v := by
  simp [qf, Matrix.col_apply]

theorem hvert : ∀ l, ∃ p : Fin 7 → ℂ, p ≠ 0 ∧ InZ Q p ∧ B l *ᵥ p = 0 := by
  intro l
  refine ⟨Pi.single (vert l) 1, fun h => by simpa using congrFun h (vert l), ?_, ?_⟩
  · apply InZ.of_span
    rintro _ ⟨k, rfl⟩
    rw [qf_single]
    simp [QC, QZ_vert k l]
  · funext i
    rw [mulVec_single_one]
    simp [B, BZ_vert l i]

/-! ### Classification -/

/-- **Every invertible transport of `Q` is monomial with an admissible permutation.** -/
theorem classify100 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : Pres Q A) (hdet : A.det ≠ 0) :
    ∃ π : Fin 7 → Fin 7, (∀ i j, A i j ≠ 0 ↔ i = π j) ∧ (π 0, π 1, π 3) ∈ goodSet ∧
      ∀ j, wt (π j) = aff (π 0) (π 1) (π 3) j :=
  classify step1 (span_of_vert B_mem_Q hvert) hA hdet

theorem phi_diag_C (ν : Fin 7 → ℂ) :
    Phi 0 ((diagonal ν)ᵀ * C * diagonal ν) = 4 * ν 0 ^ 2 ∧
      Phi 1 ((diagonal ν)ᵀ * C * diagonal ν) = -4 * (ν 0 * ν 1) ∧
      Phi 2 ((diagonal ν)ᵀ * C * diagonal ν) = -4 * (ν 0 * ν 2) ∧
      Phi 3 ((diagonal ν)ᵀ * C * diagonal ν) = 4 * (ν 0 * ν 3) ∧
      Phi 4 ((diagonal ν)ᵀ * C * diagonal ν) = -4 * (ν 0 * ν 4) ∧
      Phi 5 ((diagonal ν)ᵀ * C * diagonal ν) = -4 * (ν 0 * ν 5) ∧
      Phi 6 ((diagonal ν)ᵀ * C * diagonal ν) = 4 * (ν 0 * ν 6) := by
  simp only [Phi_apply, PhiR, diagonal_transpose, diagonal_mul, mul_diagonal]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_seven, wsum, U19, w1, w2, C, CZ] <;> ring

theorem phi_C : Phi 0 C = 4 ∧ Phi 1 C = -4 ∧ Phi 2 C = -4 ∧ Phi 3 C = 4 ∧ Phi 4 C = -4 ∧
    Phi 5 C = -4 ∧ Phi 6 C = 4 := by
  have h := phi_diag_C (fun _ => 1)
  simp only [diagonal_one, transpose_one, Matrix.one_mul, one_pow, mul_one] at h
  exact h

/-- **The torus kernel is trivial**: a diagonal transport of `C` into `Q` is scalar. -/
theorem tc {ν : Fin 7 → ℂ} (hν0 : ν 0 ≠ 0) (h : (diagonal ν)ᵀ * C * diagonal ν ∈ Q) :
    ∀ i, ν i = ν 0 := by
  obtain ⟨c, γ, hE⟩ := mem_Q h
  have hphi : ∀ k, Phi k ((diagonal ν)ᵀ * C * diagonal ν) = γ * Phi k C := by
    intro k
    rw [hE, map_add, map_sum, map_smul]
    simp [Phi_B]
  obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := phi_diag_C ν
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := phi_C
  have e0 := hphi 0
  rw [d0, c0] at e0
  have hγ : γ = ν 0 ^ 2 := by linear_combination -e0 / 4
  have key : ∀ i, ν 0 * ν i = ν 0 * ν 0 → ν i = ν 0 := fun i h' => mul_left_cancel₀ hν0 h'
  intro i
  fin_cases i
  · rfl
  · have e := hphi 1; rw [d1, c1] at e; exact key 1 (by linear_combination -e / 4 + hγ)
  · have e := hphi 2; rw [d2, c2] at e; exact key 2 (by linear_combination -e / 4 + hγ)
  · have e := hphi 3; rw [d3, c3] at e; exact key 3 (by linear_combination e / 4 + hγ)
  · have e := hphi 4; rw [d4, c4] at e; exact key 4 (by linear_combination -e / 4 + hγ)
  · have e := hphi 5; rw [d5, c5] at e; exact key 5 (by linear_combination -e / 4 + hγ)
  · have e := hphi 6; rw [d6, c6] at e; exact key 6 (by linear_combination e / 4 + hγ)

/-- **Two transports with the same permutation are proportional.** -/
theorem kernel100 {A A' : Matrix (Fin 7) (Fin 7) ℂ} (hA : Pres Q A) (hA' : Pres Q A')
    (hdet' : A'.det ≠ 0) {π : Fin 7 → Fin 7} (h : ∀ i j, A i j ≠ 0 ↔ i = π j)
    (h' : ∀ i j, A' i j ≠ 0 ↔ i = π j) : ∃ u : ℂ, u ≠ 0 ∧ A = u • A' := by
  obtain ⟨ν, hν, hAν⟩ := eq_mul_diagonal h h'
  have hu : IsUnit A'.det := isUnit_iff_ne_zero.mpr hdet'
  have hG : diagonal ν = A'⁻¹ * A := by
    rw [hAν, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  have hPG : Pres Q (diagonal ν) := hG ▸ (hA'.inv hdet').mul hA
  have hc := tc (hν 0) (hPG C C_mem_Q)
  refine ⟨ν 0, hν 0, ?_⟩
  rw [hAν, show diagonal ν = ν 0 • (1 : Matrix (Fin 7) (Fin 7) ℂ) from ?_, Matrix.mul_smul,
    Matrix.mul_one]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hc i]
  · simp [hij]

end Paper60.OpusBases.X100
