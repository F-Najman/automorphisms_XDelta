import Paper60.OpusBases.DP6.Monomial
import Paper60.OpusBases.DP6.Torus
import Paper60.OpusBases.X80.TorusData

/-! # The canonical model of X₀(80) on the toric sextic del Pezzo surface

In the toric coordinates `z₀, …, z₆` of `X80.Forms` the ten quadrics through the canonical curve are
the nine binomials of `DP6` and the diagonal curve quadric `C` (`CZ`, twice its symmetric matrix):

`C = 2z₀² − z₁² + z₂² + z₃² − z₄² + z₅² + z₆²`.

`Q` is their span. On the torus, `C` is the Laurent polynomial supported on the centre and the six
doubled vertices of the hexagon; on the boundary line `z_w z_{w+1}` of the hexagon it is
`c_w z_w² + c_{w+1} z_{w+1}²`.

* **Step 1** (`step1`): a quadric of `Q` singular at a nonzero common zero `x` of `Q` lies in `QS`.
  Write it `Σ cₗ Bₗ + γ C`. Pairing with the weight fields gives `γ · gₖ(x) = 0`,
  `gₖ(x) = (Dₖ x)·(C x)`, and `C = g₁ = g₂ = 0` has no nonzero solution on the surface: on the torus
  (`x₀ ≠ 0`) by `TorusData.torus_cert`, on the boundary (`x₀ = 0`) because the three linear forms
  `C, g₁, g₂` in the `cᵥ xᵥ²` separate each vertex from its two neighbours (`boundary_free`).
* **Spanning** (`hspan`): the quadrics of `Q` singular at the three rational boundary points
  `e₁ + e₂`, `e₁ − e₂`, `e₄ + e₅` of the curve span `QS`. (By the orders of the eta quotients at
  the cusps, these are images of the cusps `1/1`, `1/2` and `1/5` or `1/10`; this is not used.)
* Hence (`DP6.classify`) every invertible transport of `Q` is monomial with one of the twelve
  admissible permutations (`classify80`).
* **Torus kernel** (`tc`): an invertible diagonal transport `diag(ν)` of `Q` is
  `ν₀ · (1, ε₁, ε₁ε₃, ε₃, ε₁, ε₁ε₃, ε₃)` with `ε₁² = ε₃² = 1` (the four torus elements `(±1, ±1)`):
  the doubled vertices of `C` give `νᵥ² = ν₀²`, and four binomials give `ν` from `ν₀, ν₁, ν₃`.
  So two transports with the same permutation differ by such a factor (`kernel80`).
-/

namespace Paper60.OpusBases.X80

open Matrix Finset Paper60.OpusBases.DP6

/-- Twice the symmetric matrix of the curve quadric `C`. -/
def CZ : Matrix (Fin 7) (Fin 7) ℤ :=
  !![4, 0, 0, 0, 0, 0, 0; 0, -2, 0, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0, 0; 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, -2, 0, 0; 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 2]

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
    qf C x = 4 * x 0 ^ 2 - 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 - 2 * x 4 ^ 2 + 2 * x 5 ^ 2 +
      2 * x 6 ^ 2 := by
  simp [qf, C, CZ, dotProduct, mulVec, Fin.sum_univ_seven]
  ring

/-- The first weight derivative of `C`. -/
theorem g1_C (x : Fin 7 → ℂ) :
    (D1 *ᵥ x) ⬝ᵥ (C *ᵥ x) = -2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 4 ^ 2 - 2 * x 5 ^ 2 := by
  simp [D1, C, CZ, dotProduct, mulVec, Fin.sum_univ_seven, w1, diagonal]
  ring

/-- The second weight derivative of `C`. -/
theorem g2_C (x : Fin 7 → ℂ) :
    (D2 *ᵥ x) ⬝ᵥ (C *ᵥ x) = 2 * x 2 ^ 2 + 2 * x 3 ^ 2 - 2 * x 5 ^ 2 - 2 * x 6 ^ 2 := by
  simp [D2, C, CZ, dotProduct, mulVec, Fin.sum_univ_seven, w2, diagonal]
  ring

/-! ### Step 1 on the torus -/

theorem H0_eq {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) : H0 s t = s ^ 2 * t ^ 2 * qf C (tv s t) := by
  rw [qf_C]
  simp [H0, tv]
  field_simp
  ring

theorem H1_eq {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    H1 s t = s ^ 2 * t ^ 2 * ((D1 *ᵥ tv s t) ⬝ᵥ (C *ᵥ tv s t)) := by
  rw [g1_C]
  simp [H1, tv]
  field_simp
  ring

theorem H2_eq {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    H2 s t = s ^ 2 * t ^ 2 * ((D2 *ᵥ tv s t) ⬝ᵥ (C *ᵥ tv s t)) := by
  rw [g2_C]
  simp [H2, tv]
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
  norm_num at key

/-! ### Step 1 on the boundary -/

/-- **No point of the curve on the boundary has vanishing weight derivatives.** With
`aᵥ = cᵥ xᵥ²`, the forms `C, g₁, g₂` are the affine functions of the weights evaluated against `a`;
the affine function that is `1` at `v` and `0` at its two neighbours, paired with `a` and multiplied
by `aᵥ`, leaves `aᵥ²` plus products of non-adjacent vertices, which vanish on the boundary. -/
theorem boundary_free {x : Fin 7 → ℂ} (hB : ∀ l, qf (B l) x = 0) (h0 : x 0 = 0)
    (hC0 : qf C x = 0) (g1 : (D1 *ᵥ x) ⬝ᵥ (C *ᵥ x) = 0) (g2 : (D2 *ᵥ x) ⬝ᵥ (C *ᵥ x) = 0) :
    x = 0 := by
  obtain ⟨p14, p25, p36, p13, p24, p35, p46, p15, p26⟩ := boundary_eqs hB h0
  have hC : -2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 - 2 * x 4 ^ 2 + 2 * x 5 ^ 2 +
      2 * x 6 ^ 2 = 0 := by
    rw [qf_C, h0] at hC0
    linear_combination hC0
  have hg1 : -2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 4 ^ 2 - 2 * x 5 ^ 2 = 0 := by
    rw [g1_C] at g1
    exact g1
  have hg2 : 2 * x 2 ^ 2 + 2 * x 3 ^ 2 - 2 * x 5 ^ 2 - 2 * x 6 ^ 2 = 0 := by
    rw [g2_C] at g2
    exact g2
  have e1 : x 1 ^ 4 = 0 := by
    linear_combination (-1 / 2 * x 1 ^ 2) * (-1 * hC + 2 * hg1 + -1 * hg2) +
      (-2) * x 1 * x 3 * p13 + 3 * x 1 * x 4 * p14 + (-2) * x 1 * x 5 * p15
  have e2 : x 2 ^ 4 = 0 := by
    linear_combination (1 / 2 * x 2 ^ 2) * (-1 * hC + 1 * hg1 + 1 * hg2) +
      (-2) * x 2 * x 4 * p24 + 3 * x 2 * x 5 * p25 + 2 * x 2 * x 6 * p26
  have e3 : x 3 ^ 4 = 0 := by
    linear_combination (1 / 2 * x 3 ^ 2) * (-1 * hC + -1 * hg1 + 2 * hg2) +
      (-2) * x 3 * x 1 * p13 + 2 * x 3 * x 5 * p35 + 3 * x 3 * x 6 * p36
  have e4 : x 4 ^ 4 = 0 := by
    linear_combination (-1 / 2 * x 4 ^ 2) * (-1 * hC + -2 * hg1 + 1 * hg2) +
      3 * x 4 * x 1 * p14 + (-2) * x 4 * x 2 * p24 + (-2) * x 4 * x 6 * p46
  have e5 : x 5 ^ 4 = 0 := by
    linear_combination (1 / 2 * x 5 ^ 2) * (-1 * hC + -1 * hg1 + -1 * hg2) +
      (-2) * x 5 * x 1 * p15 + 3 * x 5 * x 2 * p25 + 2 * x 5 * x 3 * p35
  have e6 : x 6 ^ 4 = 0 := by
    linear_combination (1 / 2 * x 6 ^ 2) * (-1 * hC + 1 * hg1 + -2 * hg2) +
      2 * x 6 * x 2 * p26 + 3 * x 6 * x 3 * p36 + (-2) * x 6 * x 4 * p46
  funext i
  fin_cases i
  · exact h0
  · exact pow_eq_zero_iff (by norm_num) |>.mp e1
  · exact pow_eq_zero_iff (by norm_num) |>.mp e2
  · exact pow_eq_zero_iff (by norm_num) |>.mp e3
  · exact pow_eq_zero_iff (by norm_num) |>.mp e4
  · exact pow_eq_zero_iff (by norm_num) |>.mp e5
  · exact pow_eq_zero_iff (by norm_num) |>.mp e6

/-- **Step 1.** -/
theorem step1 (x : Fin 7 → ℂ) (hx : x ≠ 0) (hZ : InZ Q x) (E : Matrix (Fin 7) (Fin 7) ℂ)
    (hE : E ∈ Q) (hEx : E *ᵥ x = 0) : E ∈ QS := by
  obtain ⟨c, γ, rfl⟩ := mem_Q hE
  suffices hγ : γ = 0 by
    rw [hγ, zero_smul, add_zero]
    exact sum_mem_QS c
  have hB : ∀ l, qf (B l) x = 0 := fun l => hZ _ (B_mem_Q l)
  have hC : qf C x = 0 := hZ _ C_mem_Q
  obtain ⟨g1, g2⟩ := gamma_euler hB c γ C hEx
  by_contra hγ
  have g1' := (mul_eq_zero.mp g1).resolve_left hγ
  have g2' := (mul_eq_zero.mp g2).resolve_left hγ
  by_cases h0 : x 0 = 0
  · exact hx (boundary_free hB h0 hC g1' g2')
  · exact torus_free hB h0 hC g1' g2'

/-! ### Three rational points of the curve on the boundary

The binomials `B₂, B₅, B₆` and the combinations `B₀ − B₄`, `B₁ − B₇` are singular at `e₁ + e₂`;
`B₀ + B₄`, `B₁ + B₇` at `e₁ − e₂`; `B₃, B₈` at `e₄ + e₅`. Together they span `QS`. -/

theorem qf_cast (M : Matrix (Fin 7) (Fin 7) ℤ) (p : Fin 7 → ℤ) :
    qf (M.map (Int.cast : ℤ → ℂ)) (fun i => (p i : ℂ)) = ((p ⬝ᵥ (M *ᵥ p) : ℤ) : ℂ) := by
  simp [qf, dotProduct, mulVec, Int.cast_sum, Int.cast_mul]

theorem mulVec_cast (M : Matrix (Fin 7) (Fin 7) ℤ) (p : Fin 7 → ℤ) :
    M.map (Int.cast : ℤ → ℂ) *ᵥ (fun i => (p i : ℂ)) = fun i => (((M *ᵥ p) i : ℤ) : ℂ) := by
  funext i
  simp [dotProduct, mulVec, Int.cast_sum, Int.cast_mul]

/-- An integral point on which the ten integral quadrics vanish is a common zero of `Q`. -/
theorem inZ_of_int (p : Fin 7 → ℤ) (hp : ∀ k, p ⬝ᵥ (QZ k *ᵥ p) = 0) :
    InZ Q (fun i => (p i : ℂ)) := by
  apply InZ.of_span
  rintro _ ⟨k, rfl⟩
  rw [QC, qf_cast, hp k, Int.cast_zero]

/-- An integral quadric of `Q` singular at an integral common zero of `Q`. -/
theorem sing_mem {EZ : Matrix (Fin 7) (Fin 7) ℤ} (hE : EZ.map (Int.cast : ℤ → ℂ) ∈ Q)
    (p : Fin 7 → ℤ) (hp0 : p ≠ 0) (hp : ∀ k, p ⬝ᵥ (QZ k *ᵥ p) = 0) (hEp : EZ *ᵥ p = 0) :
    EZ.map (Int.cast : ℤ → ℂ) ∈ Submodule.span ℂ (singQ Q) := by
  refine Submodule.subset_span ⟨hE, fun i => (p i : ℂ), ?_, inZ_of_int p hp, ?_⟩
  · intro h
    apply hp0
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply] at this
    exact_mod_cast this
  · rw [mulVec_cast, hEp]
    funext i
    simp

/-- `e₁ + e₂`, on the edge `z₁z₂` of the boundary. -/
def pA : Fin 7 → ℤ := ![0, 1, 1, 0, 0, 0, 0]
/-- `e₁ − e₂`. -/
def pB : Fin 7 → ℤ := ![0, 1, -1, 0, 0, 0, 0]
/-- `e₄ + e₅`, on the edge `z₄z₅`. -/
def pC : Fin 7 → ℤ := ![0, 0, 0, 0, 1, 1, 0]

theorem pA_ne : pA ≠ 0 := fun h => by simpa [pA] using congrFun h 1
theorem pB_ne : pB ≠ 0 := fun h => by simpa [pB] using congrFun h 1
theorem pC_ne : pC ≠ 0 := fun h => by simpa [pC] using congrFun h 4

theorem pA_Z : ∀ k, pA ⬝ᵥ (QZ k *ᵥ pA) = 0 := by decide
theorem pB_Z : ∀ k, pB ⬝ᵥ (QZ k *ᵥ pB) = 0 := by decide
theorem pC_Z : ∀ k, pC ⬝ᵥ (QZ k *ᵥ pC) = 0 := by decide

theorem singA : ∀ l : Fin 9, l = 2 ∨ l = 5 ∨ l = 6 → BZ l *ᵥ pA = 0 := by decide
theorem singC : ∀ l : Fin 9, l = 3 ∨ l = 8 → BZ l *ᵥ pC = 0 := by decide
theorem singA04 : (BZ 0 - BZ 4) *ᵥ pA = 0 := by decide
theorem singA17 : (BZ 1 - BZ 7) *ᵥ pA = 0 := by decide
theorem singB04 : (BZ 0 + BZ 4) *ᵥ pB = 0 := by decide
theorem singB17 : (BZ 1 + BZ 7) *ᵥ pB = 0 := by decide

theorem map_sub_mem (a b : Fin 9) : (BZ a - BZ b).map (Int.cast : ℤ → ℂ) ∈ Q := by
  have : (BZ a - BZ b).map (Int.cast : ℤ → ℂ) = B a - B b := by
    ext i j
    simp [B]
  rw [this]
  exact Q.sub_mem (B_mem_Q a) (B_mem_Q b)

theorem map_add_mem (a b : Fin 9) : (BZ a + BZ b).map (Int.cast : ℤ → ℂ) ∈ Q := by
  have : (BZ a + BZ b).map (Int.cast : ℤ → ℂ) = B a + B b := by
    ext i j
    simp [B]
  rw [this]
  exact Q.add_mem (B_mem_Q a) (B_mem_Q b)

theorem half_sum (a b : Fin 9) :
    B a = (1 / 2 : ℂ) • (BZ a - BZ b).map (Int.cast : ℤ → ℂ) +
      (1 / 2 : ℂ) • (BZ a + BZ b).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [B]
  ring

theorem half_diff (a b : Fin 9) :
    B b = (1 / 2 : ℂ) • (BZ a + BZ b).map (Int.cast : ℤ → ℂ) -
      (1 / 2 : ℂ) • (BZ a - BZ b).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [B]
  ring

/-- **The surface quadrics are spanned by quadrics singular at points of the curve.** -/
theorem hspan : QS ≤ Submodule.span ℂ (singQ Q) := by
  rw [QS, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  have dA : ∀ l : Fin 9, l = 2 ∨ l = 5 ∨ l = 6 → B l ∈ Submodule.span ℂ (singQ Q) :=
    fun l hl => sing_mem (B_mem_Q l) pA pA_ne pA_Z (singA l hl)
  have dC : ∀ l : Fin 9, l = 3 ∨ l = 8 → B l ∈ Submodule.span ℂ (singQ Q) :=
    fun l hl => sing_mem (B_mem_Q l) pC pC_ne pC_Z (singC l hl)
  have s04 := sing_mem (map_sub_mem 0 4) pA pA_ne pA_Z singA04
  have s17 := sing_mem (map_sub_mem 1 7) pA pA_ne pA_Z singA17
  have a04 := sing_mem (map_add_mem 0 4) pB pB_ne pB_Z singB04
  have a17 := sing_mem (map_add_mem 1 7) pB pB_ne pB_Z singB17
  have m0 : B 0 ∈ Submodule.span ℂ (singQ Q) := by
    rw [half_sum 0 4]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ s04) (Submodule.smul_mem _ _ a04)
  have m1 : B 1 ∈ Submodule.span ℂ (singQ Q) := by
    rw [half_sum 1 7]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ s17) (Submodule.smul_mem _ _ a17)
  have m4 : B 4 ∈ Submodule.span ℂ (singQ Q) := by
    rw [half_diff 0 4]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ a04) (Submodule.smul_mem _ _ s04)
  have m7 : B 7 ∈ Submodule.span ℂ (singQ Q) := by
    rw [half_diff 1 7]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ a17) (Submodule.smul_mem _ _ s17)
  fin_cases l
  exacts [m0, m1, dA 2 (by decide), dC 3 (by decide), m4, dA 5 (by decide), dA 6 (by decide), m7,
    dC 8 (by decide)]

/-! ### Classification -/

/-- **Every invertible transport of `Q` is monomial with an admissible permutation.** -/
theorem classify80 {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : Pres Q A) (hdet : A.det ≠ 0) :
    ∃ π : Fin 7 → Fin 7, (∀ i j, A i j ≠ 0 ↔ i = π j) ∧ (π 0, π 1, π 3) ∈ goodSet ∧
      ∀ j, wt (π j) = aff (π 0) (π 1) (π 3) j :=
  classify step1 hspan hA hdet

/-! ### The torus kernel -/

/-- The value of `Phi` on a quadric of `Q` is proportional to its value on `C`. -/
theorem phi_of_mem {E : Matrix (Fin 7) (Fin 7) ℂ} (hE : E ∈ Q) :
    ∃ γ : ℂ, ∀ k, Phi k E = γ * Phi k C := by
  obtain ⟨c, γ, rfl⟩ := mem_Q hE
  refine ⟨γ, fun k => ?_⟩
  rw [map_add, map_sum, map_smul]
  simp [Phi_B]

theorem phi_diag_C (ν : Fin 7 → ℂ) :
    Phi 0 ((diagonal ν)ᵀ * C * diagonal ν) = 4 * ν 0 ^ 2 ∧
      Phi 13 ((diagonal ν)ᵀ * C * diagonal ν) = -2 * ν 1 ^ 2 ∧
      Phi 14 ((diagonal ν)ᵀ * C * diagonal ν) = 2 * ν 2 ^ 2 ∧
      Phi 15 ((diagonal ν)ᵀ * C * diagonal ν) = 2 * ν 3 ^ 2 ∧
      Phi 16 ((diagonal ν)ᵀ * C * diagonal ν) = -2 * ν 4 ^ 2 ∧
      Phi 17 ((diagonal ν)ᵀ * C * diagonal ν) = 2 * ν 5 ^ 2 ∧
      Phi 18 ((diagonal ν)ᵀ * C * diagonal ν) = 2 * ν 6 ^ 2 := by
  simp only [Phi_apply, PhiR, diagonal_transpose, diagonal_mul, mul_diagonal]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_seven, wsum, U19, w1, w2, C, CZ] <;> ring

theorem phi_C : Phi 0 C = 4 ∧ Phi 13 C = -2 ∧ Phi 14 C = 2 ∧ Phi 15 C = 2 ∧ Phi 16 C = -2 ∧
    Phi 17 C = 2 ∧ Phi 18 C = 2 := by
  have h := phi_diag_C (fun _ => 1)
  simp only [diagonal_one, transpose_one, Matrix.one_mul, one_pow, mul_one] at h
  exact h

/-- `C` has no vertex monomials. -/
theorem phi_C_vert : Phi 2 C = 0 ∧ Phi 3 C = 0 ∧ Phi 4 C = 0 ∧ Phi 5 C = 0 := by
  simp only [Phi_apply, PhiR]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_seven, wsum, U19, w1, w2, C, CZ]

/-- The vertex coefficients of the four binomials `z₁z₃ − z₀z₂`, …, `z₄z₆ − z₀z₅` after a diagonal
change of coordinates. -/
theorem phi_diag_B (ν : Fin 7 → ℂ) :
    Phi 2 ((diagonal ν)ᵀ * B 3 * diagonal ν) = 2 * (ν 1 * ν 3) - 2 * (ν 0 * ν 2) ∧
      Phi 3 ((diagonal ν)ᵀ * B 4 * diagonal ν) = 2 * (ν 2 * ν 4) - 2 * (ν 0 * ν 3) ∧
      Phi 4 ((diagonal ν)ᵀ * B 5 * diagonal ν) = 2 * (ν 3 * ν 5) - 2 * (ν 0 * ν 4) ∧
      Phi 5 ((diagonal ν)ᵀ * B 6 * diagonal ν) = 2 * (ν 4 * ν 6) - 2 * (ν 0 * ν 5) := by
  simp only [Phi_apply, PhiR, diagonal_transpose, diagonal_mul, mul_diagonal]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_seven, wsum, U19, w1, w2, B, BZ, binom, mon] <;> ring

/-- The torus elements fixing the curve: `χ(ε₁, ε₃)ᵢ = ε^(wt i)` for `ε₁, ε₃ = ±1`. -/
def chi (e f : ℂ) : Fin 7 → ℂ := ![1, e, e * f, f, e, e * f, f]

/-- **The torus kernel**: an invertible diagonal transport of `Q` is `ν₀ · χ(ε₁, ε₃)` with
`ε₁² = ε₃² = 1`. -/
theorem tc {ν : Fin 7 → ℂ} (hν : ∀ i, ν i ≠ 0) (hP : Pres Q (diagonal ν)) :
    (ν 1 / ν 0) ^ 2 = 1 ∧ (ν 3 / ν 0) ^ 2 = 1 ∧ ν = ν 0 • chi (ν 1 / ν 0) (ν 3 / ν 0) := by
  obtain ⟨γ, hγ⟩ := phi_of_mem (hP C C_mem_Q)
  obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := phi_diag_C ν
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := phi_C
  have e0 := hγ 0
  rw [d0, c0] at e0
  have s1 : ν 1 ^ 2 = ν 0 ^ 2 := by
    have e := hγ 13; rw [d1, c1] at e; linear_combination -e / 2 - e0 / 4
  have s3 : ν 3 ^ 2 = ν 0 ^ 2 := by
    have e := hγ 15; rw [d3, c3] at e; linear_combination e / 2 - e0 / 4
  obtain ⟨v2, v3, v4, v5⟩ := phi_C_vert
  obtain ⟨b3, b4, b5, b6⟩ := phi_diag_B ν
  have h3 : ν 1 * ν 3 = ν 0 * ν 2 := by
    obtain ⟨δ, hδ⟩ := phi_of_mem (hP _ (B_mem_Q 3))
    have e := hδ 2; rw [b3, v2, mul_zero] at e; linear_combination e / 2
  have h4 : ν 2 * ν 4 = ν 0 * ν 3 := by
    obtain ⟨δ, hδ⟩ := phi_of_mem (hP _ (B_mem_Q 4))
    have e := hδ 3; rw [b4, v3, mul_zero] at e; linear_combination e / 2
  have h5 : ν 3 * ν 5 = ν 0 * ν 4 := by
    obtain ⟨δ, hδ⟩ := phi_of_mem (hP _ (B_mem_Q 5))
    have e := hδ 4; rw [b5, v4, mul_zero] at e; linear_combination e / 2
  have h6 : ν 4 * ν 6 = ν 0 * ν 5 := by
    obtain ⟨δ, hδ⟩ := phi_of_mem (hP _ (B_mem_Q 6))
    have e := hδ 5; rw [b6, v5, mul_zero] at e; linear_combination e / 2
  have n0 := hν 0
  have n1 := hν 1
  have n3 := hν 3
  have n4 := hν 4
  -- `ν₄ = ν₁`
  have k4 : ν 4 = ν 1 := by
    have : ν 3 * (ν 1 * ν 4) = ν 3 * (ν 1 * ν 1) := by
      linear_combination ν 4 * h3 + ν 0 * h4 - ν 3 * s1
    exact mul_left_cancel₀ n1 (mul_left_cancel₀ n3 this)
  -- `ν₀ ν₅ = ν₁ ν₃`
  have k5 : ν 0 * ν 5 = ν 1 * ν 3 := by
    have : ν 3 * (ν 0 * ν 5) = ν 3 * (ν 1 * ν 3) := by
      linear_combination ν 0 * h5 + ν 0 * ν 0 * k4 - ν 1 * s3
    exact mul_left_cancel₀ n3 this
  -- `ν₆ = ν₃`
  have k6 : ν 6 = ν 3 := by
    have : ν 1 * ν 6 = ν 1 * ν 3 := by
      linear_combination h6 + k5 - ν 6 * k4
    exact mul_left_cancel₀ n1 this
  obtain ⟨e, he_def⟩ : ∃ e, e = ν 1 / ν 0 := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ f, f = ν 3 / ν 0 := ⟨_, rfl⟩
  rw [← he_def, ← hf_def]
  have he : ν 1 = ν 0 * e := by rw [he_def, mul_div_cancel₀ _ n0]
  have hf : ν 3 = ν 0 * f := by rw [hf_def, mul_div_cancel₀ _ n0]
  have hn2 : ν 0 ^ 2 ≠ 0 := pow_ne_zero 2 n0
  refine ⟨?_, ?_, ?_⟩
  · exact mul_left_cancel₀ hn2 (by linear_combination s1 - (ν 1 + ν 0 * e) * he)
  · exact mul_left_cancel₀ hn2 (by linear_combination s3 - (ν 3 + ν 0 * f) * hf)
  · funext i
    fin_cases i
    · change ν 0 = ν 0 * 1
      rw [mul_one]
    · exact he
    · change ν 2 = ν 0 * (e * f)
      exact mul_left_cancel₀ n0 (by linear_combination -h3 + ν 3 * he + ν 0 * e * hf)
    · exact hf
    · change ν 4 = ν 0 * e
      rw [k4, he]
    · change ν 5 = ν 0 * (e * f)
      exact mul_left_cancel₀ n0 (by linear_combination k5 + ν 3 * he + ν 0 * e * hf)
    · change ν 6 = ν 0 * f
      rw [k6, hf]

/-- **Two transports with the same permutation differ by a torus element of the curve.** -/
theorem kernel80 {A A' : Matrix (Fin 7) (Fin 7) ℂ} (hA : Pres Q A) (hA' : Pres Q A')
    (hdet' : A'.det ≠ 0) {π : Fin 7 → Fin 7} (h : ∀ i j, A i j ≠ 0 ↔ i = π j)
    (h' : ∀ i j, A' i j ≠ 0 ↔ i = π j) :
    ∃ ν : Fin 7 → ℂ, (∀ j, ν j ≠ 0) ∧ A = A' * diagonal ν ∧ (ν 1 / ν 0) ^ 2 = 1 ∧
      (ν 3 / ν 0) ^ 2 = 1 ∧ ν = ν 0 • chi (ν 1 / ν 0) (ν 3 / ν 0) := by
  obtain ⟨ν, hν, hAν⟩ := eq_mul_diagonal h h'
  have hu : IsUnit A'.det := isUnit_iff_ne_zero.mpr hdet'
  have hG : diagonal ν = A'⁻¹ * A := by
    rw [hAν, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  have hPG : Pres Q (diagonal ν) := hG ▸ (hA'.inv hdet').mul hA
  obtain ⟨t1, t3, tχ⟩ := tc hν hPG
  exact ⟨ν, hν, hAν, t1, t3, tχ⟩

end Paper60.OpusBases.X80

#print axioms Paper60.OpusBases.X80.step1
#print axioms Paper60.OpusBases.X80.hspan
#print axioms Paper60.OpusBases.X80.classify80
#print axioms Paper60.OpusBases.X80.kernel80
