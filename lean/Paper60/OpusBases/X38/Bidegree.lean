import Paper60.OpusBases.Genus4.Classify
import Paper60.OpusBases.Genus4.Segre
import Paper60.OpusBases.Genus4.Disc

/-! # Automorphisms of a genus-four curve of bidegree `(3, 3)` on a smooth quadric

Let `L` be a function field of genus four over `ℂ` with a basis `Y₀, …, Y₃` of a canonical system
on the quadric `Y₀Y₃ = Y₁Y₂`, and put `u = Y₁/Y₀`, `w = Y₂/Y₀`. Suppose that

* `Indep22 u w`: the nine monomials `uⁱwʲ`, `i, j ≤ 2`, are linearly independent;
* `Complete33 φ u w`: every relation `Σ ψᵢⱼ uⁱwʲ = 0`, `i, j ≤ 3`, is a multiple of the equation
  `F(u, w) = Σ φᵢⱼ uⁱwʲ = 0` of the curve;
* the discriminant `D(T)` of `F(T, ·)` has degree twelve (`hlead`) and its complex roots are the
  list `R`;
* the matrix `φ` is invertible (`hker`).

Then every automorphism either exchanges the two rulings (`Exch`) or acts on `u` and on `w` by
Möbius maps (`Pres`), by `segre22`, a variant of `Genus4.segre` that uses `Indep22` instead of the
independence of `1, t, t²` over `ℂ(w)`. In the second case the Möbius map on `u` permutes `R`
(`mobAct_of_pres`, from `Genus4.root_of_transform`). An automorphism fixing `u` is the identity
(`eq_one_of_fix`), so the automorphisms preserving the rulings embed into the Möbius permutations
of `R` (`card_mobAct_le`), and the exchanging ones form at most one coset:
`#Aut ≤ 2 · #(images R)` (`card_le`). -/

namespace Paper60.OpusBases.X38.Bidegree

open TauCeti Polynomial Paper60.OpusBases.X54 Paper60.OpusBases.Genus4 Paper60.OpusFour.Mobius
open X13ModelWork.SexticExtension (ratFuncEmb ratFuncEmb_algebraMap)
open scoped IntermediateField

noncomputable section

section forms

variable {B B' : Type*} [CommRing B] [CommRing B']

/-- `Σ ψᵢⱼ Tⁱ Wʲ`, in the shape of `Genus4.evalF`. -/
def ev33 (ψ : Fin 4 → Fin 4 → B) (T W : B) : B :=
  (ψ 0 3 + ψ 1 3 * T + ψ 2 3 * T ^ 2 + ψ 3 3 * T ^ 3) * W ^ 3 +
    (ψ 0 2 + ψ 1 2 * T + ψ 2 2 * T ^ 2 + ψ 3 2 * T ^ 3) * W ^ 2 +
    (ψ 0 1 + ψ 1 1 * T + ψ 2 1 * T ^ 2 + ψ 3 1 * T ^ 3) * W +
    (ψ 0 0 + ψ 1 0 * T + ψ 2 0 * T ^ 2 + ψ 3 0 * T ^ 3)

theorem ev33_eq_evalF (ψ : Fin 4 → Fin 4 → ℂ) (T W : ℂ) : ev33 ψ T W = evalF ψ T W := rfl

/-- `sym3 a b c d k i` is the coefficient of `Tⁱ` in `(aT + b)ᵏ (cT + d)³⁻ᵏ`. -/
def sym3 (a b c d : B) : Fin 4 → Fin 4 → B :=
  ![![d ^ 3, 3 * c * d ^ 2, 3 * c ^ 2 * d, c ^ 3],
    ![b * d ^ 2, a * d ^ 2 + 2 * b * c * d, 2 * a * c * d + b * c ^ 2, a * c ^ 2],
    ![b ^ 2 * d, 2 * a * b * d + b ^ 2 * c, a ^ 2 * d + 2 * a * b * c, a ^ 2 * c],
    ![b ^ 3, 3 * a * b ^ 2, 3 * a ^ 2 * b, a ^ 3]]

/-- The coefficient matrix of `Σ φₖₗ s'ₖ(T) sₗ(W)`, where `s'ₖ(T) = Σᵢ s'ₖᵢ Tⁱ`. -/
def trans (φ s' s : Fin 4 → Fin 4 → B) : Fin 4 → Fin 4 → B :=
  fun i j ↦ ∑ k, ∑ l, φ k l * s' k i * s l j

/-- `Σ φₖₗ (a'T + b')ᵏ (c'T + d')³⁻ᵏ (aW + b)ˡ (cW + d)³⁻ˡ`, in the shape of `Genus4.transF`. -/
def tr33 (φ : Fin 4 → Fin 4 → B) (a' b' c' d' a b c d T W : B) : B :=
  (φ 0 3 * (c' * T + d') ^ 3 + φ 1 3 * (a' * T + b') * (c' * T + d') ^ 2 +
      φ 2 3 * (a' * T + b') ^ 2 * (c' * T + d') + φ 3 3 * (a' * T + b') ^ 3) * (a * W + b) ^ 3 +
    (φ 0 2 * (c' * T + d') ^ 3 + φ 1 2 * (a' * T + b') * (c' * T + d') ^ 2 +
      φ 2 2 * (a' * T + b') ^ 2 * (c' * T + d') + φ 3 2 * (a' * T + b') ^ 3) * (a * W + b) ^ 2 *
        (c * W + d) +
    (φ 0 1 * (c' * T + d') ^ 3 + φ 1 1 * (a' * T + b') * (c' * T + d') ^ 2 +
      φ 2 1 * (a' * T + b') ^ 2 * (c' * T + d') + φ 3 1 * (a' * T + b') ^ 3) * (a * W + b) *
        (c * W + d) ^ 2 +
    (φ 0 0 * (c' * T + d') ^ 3 + φ 1 0 * (a' * T + b') * (c' * T + d') ^ 2 +
      φ 2 0 * (a' * T + b') ^ 2 * (c' * T + d') + φ 3 0 * (a' * T + b') ^ 3) * (c * W + d) ^ 3

theorem tr33_eq_transF (φ : Fin 4 → Fin 4 → ℂ) (a' b' c' d' a b c d T W : ℂ) :
    tr33 φ a' b' c' d' a b c d T W = transF φ a' b' c' d' a b c d T W := rfl

theorem sym3_eval (a b c d T : B) :
    (∑ i, sym3 a b c d 0 i * T ^ (i : ℕ) = (c * T + d) ^ 3) ∧
    (∑ i, sym3 a b c d 1 i * T ^ (i : ℕ) = (a * T + b) * (c * T + d) ^ 2) ∧
    (∑ i, sym3 a b c d 2 i * T ^ (i : ℕ) = (a * T + b) ^ 2 * (c * T + d)) ∧
    (∑ i, sym3 a b c d 3 i * T ^ (i : ℕ) = (a * T + b) ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [sym3, Fin.sum_univ_four]
    ring

theorem ev33_trans' (φ s' s : Fin 4 → Fin 4 → B) (T W : B) :
    ev33 (trans φ s' s) T W =
      ∑ k, ∑ l, φ k l * (∑ i, s' k i * T ^ (i : ℕ)) * (∑ j, s l j * W ^ (j : ℕ)) := by
  simp only [ev33, trans, Fin.sum_univ_four]
  simp only [Fin.coe_ofNat_eq_mod]
  ring

theorem sum33 (φ : Fin 4 → Fin 4 → B) (P Q : Fin 4 → B) :
    ∑ k, ∑ l, φ k l * P k * Q l =
      (φ 0 3 * P 0 + φ 1 3 * P 1 + φ 2 3 * P 2 + φ 3 3 * P 3) * Q 3 +
      (φ 0 2 * P 0 + φ 1 2 * P 1 + φ 2 2 * P 2 + φ 3 2 * P 3) * Q 2 +
      (φ 0 1 * P 0 + φ 1 1 * P 1 + φ 2 1 * P 2 + φ 3 1 * P 3) * Q 1 +
      (φ 0 0 * P 0 + φ 1 0 * P 1 + φ 2 0 * P 2 + φ 3 0 * P 3) * Q 0 := by
  simp only [Fin.sum_univ_four]
  ring

/-- The coefficients of the transformed form. -/
theorem ev33_trans (φ : Fin 4 → Fin 4 → B) (a' b' c' d' a b c d T W : B) :
    ev33 (trans φ (sym3 a' b' c' d') (sym3 a b c d)) T W = tr33 φ a' b' c' d' a b c d T W := by
  obtain ⟨p0, p1, p2, p3⟩ := sym3_eval a' b' c' d' T
  obtain ⟨q0, q1, q2, q3⟩ := sym3_eval a b c d W
  rw [ev33_trans']
  refine (sum33 φ (fun k ↦ ∑ i, sym3 a' b' c' d' k i * T ^ (i : ℕ))
    (fun l ↦ ∑ j, sym3 a b c d l j * W ^ (j : ℕ))).trans ?_
  simp only [p0, p1, p2, p3, q0, q1, q2, q3, tr33]
  ring

theorem map_sym3 (f : B →+* B') (a b c d : B) (k i : Fin 4) :
    f (sym3 a b c d k i) = sym3 (f a) (f b) (f c) (f d) k i := by
  fin_cases k <;> fin_cases i <;> simp [sym3, map_ofNat]

theorem map_trans (f : B →+* B') (φ s' s : Fin 4 → Fin 4 → B) (i j : Fin 4) :
    f (trans φ s' s i j) =
      trans (fun i j ↦ f (φ i j)) (fun i j ↦ f (s' i j)) (fun i j ↦ f (s i j)) i j := by
  simp only [trans, map_sum, map_mul]

end forms

variable {F : Type*} [Field F] [Algebra ℂ F]

local notation "ι" => algebraMap ℂ F

/-- The nine monomials `uⁱwʲ`, `i, j ≤ 2`, are linearly independent. -/
def Indep22 (u w : F) : Prop :=
  ∀ c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℂ,
    ι c00 + ι c01 * w + ι c02 * w ^ 2 + (ι c10 + ι c11 * w + ι c12 * w ^ 2) * u +
      (ι c20 + ι c21 * w + ι c22 * w ^ 2) * u ^ 2 = 0 →
    c00 = 0 ∧ c01 = 0 ∧ c02 = 0 ∧ c10 = 0 ∧ c11 = 0 ∧ c12 = 0 ∧ c20 = 0 ∧ c21 = 0 ∧ c22 = 0

/-- Every relation of bidegree `(3, 3)` between `u` and `w` is a multiple of `φ`. -/
def Complete33 (φ : Fin 4 → Fin 4 → ℂ) (u w : F) : Prop :=
  ∀ ψ : Fin 4 → Fin 4 → ℂ, ev33 (fun i j ↦ ι (ψ i j)) u w = 0 →
    ∃ lam : ℂ, ∀ T W : ℂ, evalF ψ T W = lam * evalF φ T W

/-- `σ` exchanges the rulings: `σ(u)` is a Möbius function of `w`. -/
def Exch (u w : F) (σ : F ≃ₐ[ℂ] F) : Prop :=
  ∃ a b c d : ℂ, ι c * w + ι d ≠ 0 ∧ σ u * (ι c * w + ι d) = ι a * w + ι b

/-- `σ` preserves the rulings: Möbius maps on `w` and on `u`. -/
def Pres (u w : F) (σ : F ≃ₐ[ℂ] F) : Prop :=
  ∃ a b c d a' b' c' d' : ℂ, ι c * w + ι d ≠ 0 ∧ σ w * (ι c * w + ι d) = ι a * w + ι b ∧
    ι c' * u + ι d' ≠ 0 ∧ σ u * (ι c' * u + ι d') = ι a' * u + ι b'

/-- A non-constant Möbius function has nonzero determinant. -/
theorem det_ne_of_not_const {x w : F} (hx : ∀ e : ℂ, x ≠ ι e) (a b c d : ℂ)
    (hP : ι c * w + ι d ≠ 0) (hm : x * (ι c * w + ι d) = ι a * w + ι b) : a * d - b * c ≠ 0 := by
  intro hD
  have e1 : ι d * (ι a * w + ι b) - ι b * (ι c * w + ι d) = 0 := by
    have : ι d * ι a - ι b * ι c = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]; simp [mul_comm d a, hD]
    linear_combination w * this
  have e2 : ι c * (ι a * w + ι b) - ι a * (ι c * w + ι d) = 0 := by
    have : ι c * ι b - ι a * ι d = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]
      simp [show c * b - a * d = -(a * d - b * c) by ring, hD]
    linear_combination this
  rw [← hm] at e1 e2
  have f1 : (ι d * x - ι b) * (ι c * w + ι d) = 0 := by linear_combination e1
  have f2 : (ι c * x - ι a) * (ι c * w + ι d) = 0 := by linear_combination e2
  have g1 := (mul_eq_zero.mp f1).resolve_right hP
  have g2 := (mul_eq_zero.mp f2).resolve_right hP
  by_cases hd : d = 0
  · have hc : c ≠ 0 := by rintro rfl; apply hP; simp [hd]
    apply hx (a / c)
    rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).mpr hc)]
    linear_combination g2
  · apply hx (b / d)
    rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).mpr hd)]
    linear_combination g1

variable {u w : F}

set_option maxHeartbeats 1000000 in
/-- **Automorphisms preserve or exchange the rulings**; `Genus4.segre` with `Indep22`. -/
theorem segre22 (hw : Transcendental ℂ w) (h22 : Indep22 u w) (σ : F ≃ₐ[ℂ] F)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (h0 : ell (A 0) u w ≠ 0)
    (hσt : σ u * ell (A 0) u w = ell (A 1) u w) (hσw : σ w * ell (A 0) u w = ell (A 2) u w)
    (hq : ell (A 0) u w * ell (A 3) u w = ell (A 1) u w * ell (A 2) u w) :
    Exch u w σ ∨ Pres u w σ := by
  -- the nine coefficients of the quadric relation
  obtain ⟨z00, z01, z02, z10, z11, z12, z20, z21, z22⟩ := h22
    (A 0 0 * A 3 0 - A 1 0 * A 2 0)
    (A 0 0 * A 3 2 + A 0 2 * A 3 0 - A 1 0 * A 2 2 - A 1 2 * A 2 0)
    (A 0 2 * A 3 2 - A 1 2 * A 2 2)
    (A 0 0 * A 3 1 + A 0 1 * A 3 0 - A 1 0 * A 2 1 - A 1 1 * A 2 0)
    (A 0 0 * A 3 3 + A 0 2 * A 3 1 + A 0 1 * A 3 2 + A 0 3 * A 3 0 - A 1 0 * A 2 3 -
      A 1 2 * A 2 1 - A 1 1 * A 2 2 - A 1 3 * A 2 0)
    (A 0 2 * A 3 3 + A 0 3 * A 3 2 - A 1 2 * A 2 3 - A 1 3 * A 2 2)
    (A 0 1 * A 3 1 - A 1 1 * A 2 1)
    (A 0 1 * A 3 3 + A 0 3 * A 3 1 - A 1 1 * A 2 3 - A 1 3 * A 2 1)
    (A 0 3 * A 3 3 - A 1 3 * A 2 3)
    (by
      have hq' := hq
      simp only [ell] at hq'
      simp only [map_sub, map_add, map_mul]
      linear_combination hq')
  replace z00 := congrArg ι z00
  replace z01 := congrArg ι z01
  replace z02 := congrArg ι z02
  replace z10 := congrArg ι z10
  replace z11 := congrArg ι z11
  replace z12 := congrArg ι z12
  replace z20 := congrArg ι z20
  replace z21 := congrArg ι z21
  replace z22 := congrArg ι z22
  simp only [map_sub, map_add, map_mul, map_zero] at z00 z01 z02 z10 z11 z12 z20 z21 z22
  set g : Fin 4 → F := fun i ↦ ι (A i 0) + ι (A i 2) * w with hg
  set e : Fin 4 → F := fun i ↦ ι (A i 1) + ι (A i 3) * w with he
  have hl : ∀ i, ell (A i) u w = g i + e i * u := fun i ↦ by simp only [ell, hg, he]; ring
  simp only [hl] at h0 hσt hσw hq
  have Q0 : g 0 * g 3 - g 1 * g 2 = 0 := by
    simp only [hg]
    linear_combination z00 + w * z01 + w ^ 2 * z02
  have Q1 : g 0 * e 3 + e 0 * g 3 - g 1 * e 2 - e 1 * g 2 = 0 := by
    simp only [hg, he]
    linear_combination z10 + w * z11 + w ^ 2 * z12
  have Q2 : e 0 * e 3 - e 1 * e 2 = 0 := by
    simp only [he]
    linear_combination z20 + w * z21 + w ^ 2 * z22
  have hD : (g 2 * e 0 - g 0 * e 2) * (g 1 * e 0 - g 0 * e 1) = 0 := by
    linear_combination (-(e 0) ^ 2) * Q0 + (g 0 * e 0) * Q1 + (-(g 0) ^ 2) * Q2
  rcases mul_eq_zero.mp hD with hP | hS
  swap
  · -- exchanged: `σ u ∈ ℂ(w)`
    left
    have hsg : (σ u * g 0 - g 1) * (g 0 + e 0 * u) = 0 := by
      linear_combination g 0 * hσt - u * hS
    have hse : (σ u * e 0 - e 1) * (g 0 + e 0 * u) = 0 := by
      linear_combination e 0 * hσt + hS
    have hsg' := sub_eq_zero.mp ((mul_eq_zero.mp hsg).resolve_right h0)
    have hse' := sub_eq_zero.mp ((mul_eq_zero.mp hse).resolve_right h0)
    have ee0 : ι (A 0 3) * w + ι (A 0 1) = e 0 := by simp only [he]; ring
    have ee1 : ι (A 1 3) * w + ι (A 1 1) = e 1 := by simp only [he]; ring
    have eg0 : ι (A 0 2) * w + ι (A 0 0) = g 0 := by simp only [hg]; ring
    have eg1 : ι (A 1 2) * w + ι (A 1 0) = g 1 := by simp only [hg]; ring
    by_cases hg0 : g 0 = 0
    · have he0 : e 0 ≠ 0 := fun h ↦ h0 (by rw [hg0, h]; ring)
      exact ⟨A 1 3, A 1 1, A 0 3, A 0 1, by rw [ee0]; exact he0, by rw [ee0, ee1]; exact hse'⟩
    · exact ⟨A 1 2, A 1 0, A 0 2, A 0 0, by rw [eg0]; exact hg0, by rw [eg0, eg1]; exact hsg'⟩
  -- preserved: Möbius on both rulings
  right
  set m := σ w with hmdef
  have hmg : m * g 0 = g 2 := by
    have : (m * g 0 - g 2) * (g 0 + e 0 * u) = 0 := by linear_combination g 0 * hσw - u * hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  have hme : m * e 0 = e 2 := by
    have : (m * e 0 - e 2) * (g 0 + e 0 * u) = 0 := by linear_combination e 0 * hσw + hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  have hm3 : m * g 1 = g 3 ∧ m * e 1 = e 3 := by
    by_cases hg0 : g 0 = 0
    · have he0 : e 0 ≠ 0 := fun h ↦ h0 (by rw [hg0, h]; ring)
      have a1 : m * e 1 = e 3 := by
        apply mul_left_cancel₀ he0
        linear_combination -Q2 + e 1 * hme
      refine ⟨mul_left_cancel₀ he0 ?_, a1⟩
      linear_combination -Q1 + g 1 * hme + e 3 * hg0 + e 1 * hmg - e 1 * m * hg0
    · have a0 : m * g 1 = g 3 := by
        apply mul_left_cancel₀ hg0
        linear_combination -Q0 + g 1 * hmg
      refine ⟨a0, ?_⟩
      by_cases he0 : e 0 = 0
      · apply mul_left_cancel₀ hg0
        linear_combination -Q1 + g 3 * he0 + g 1 * hme - g 1 * m * he0 + e 1 * hmg
      · apply mul_left_cancel₀ he0
        linear_combination -Q2 + e 1 * hme
  -- the Möbius map on `w`
  obtain ⟨a, b, c, d, hP0, hm⟩ :
      ∃ a b c d : ℂ, ι c * w + ι d ≠ 0 ∧ m * (ι c * w + ι d) = ι a * w + ι b := by
    have ee0 : ι (A 0 3) * w + ι (A 0 1) = e 0 := by simp only [he]; ring
    have ee2 : ι (A 2 3) * w + ι (A 2 1) = e 2 := by simp only [he]; ring
    have eg0 : ι (A 0 2) * w + ι (A 0 0) = g 0 := by simp only [hg]; ring
    have eg2 : ι (A 2 2) * w + ι (A 2 0) = g 2 := by simp only [hg]; ring
    by_cases hg0 : g 0 = 0
    · have he0 : e 0 ≠ 0 := fun h ↦ h0 (by rw [hg0, h]; ring)
      exact ⟨A 2 3, A 2 1, A 0 3, A 0 1, by rw [ee0]; exact he0, by rw [ee0, ee2]; exact hme⟩
    · exact ⟨A 2 2, A 2 0, A 0 2, A 0 0, by rw [eg0]; exact hg0, by rw [eg0, eg2]; exact hmg⟩
  have hdet := det_ne hw σ a b c d hP0 hm
  have hDq : d * a - c * b ≠ 0 := fun h ↦ hdet (by linear_combination h)
  -- each pair `(x, m x)` is proportional to `(p, q)` with `p = cw + d`, `q = aw + b`
  have prop (x0 x1 y0 y1 : ℂ) (hxy : m * (ι x0 + ι x1 * w) = ι y0 + ι y1 * w) :
      ∃ κ : ℂ, ι x0 + ι x1 * w = ι κ * (ι d + ι c * w) := by
    have h' : (ι d + ι c * w) * (ι y0 + ι y1 * w) = (ι x0 + ι x1 * w) * (ι b + ι a * w) := by
      rw [← hxy]
      linear_combination (ι x0 + ι x1 * w) * hm
    obtain ⟨κ, hκ, -⟩ := lin_proportional hw hDq h'
    exact ⟨κ, hκ⟩
  obtain ⟨k0, hk0⟩ := prop _ _ _ _ hmg
  obtain ⟨l0, hl0⟩ := prop _ _ _ _ hme
  obtain ⟨k1, hk1⟩ := prop _ _ _ _ hm3.1
  obtain ⟨l1, hl1⟩ := prop _ _ _ _ hm3.2
  have hp : ι d + ι c * w ≠ 0 := by
    rw [show ι d + ι c * w = ι c * w + ι d by ring]; exact hP0
  -- `λ₀ = p (k₀ + l₀ u)`, `λ₁ = p (k₁ + l₁ u)`
  have hla0 : g 0 + e 0 * u = (ι d + ι c * w) * (ι k0 + ι l0 * u) := by
    rw [show g 0 = ι (A 0 0) + ι (A 0 2) * w from rfl, show e 0 = ι (A 0 1) + ι (A 0 3) * w from rfl,
      hk0, hl0]; ring
  have hla1 : g 1 + e 1 * u = (ι d + ι c * w) * (ι k1 + ι l1 * u) := by
    rw [show g 1 = ι (A 1 0) + ι (A 1 2) * w from rfl, show e 1 = ι (A 1 1) + ι (A 1 3) * w from rfl,
      hk1, hl1]; ring
  refine ⟨a, b, c, d, l1, k1, l0, k0, hP0, hm, ?_, ?_⟩
  · intro h
    apply h0
    rw [hla0, show ι k0 + ι l0 * u = ι l0 * u + ι k0 by ring, h, mul_zero]
  · apply mul_left_cancel₀ hp
    have := hσt
    rw [hla0, hla1] at this
    linear_combination this

/-- The composite of two exchanging automorphisms acts on `u` by a Möbius map. -/
theorem exch_mul (g h : F ≃ₐ[ℂ] F) {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (hg : g u * (ι c₁ * w + ι d₁) = ι a₁ * w + ι b₁)
    (hh : h u * (ι c₂ * w + ι d₂) = ι a₂ * w + ι b₂) :
    (h⁻¹ * g) u * (ι (d₁ * c₂ - c₁ * d₂) * u + ι (c₁ * b₂ - d₁ * a₂)) =
      ι (b₁ * c₂ - a₁ * d₂) * u + ι (a₁ * b₂ - b₁ * a₂) := by
  have hh' := congrArg h.symm hh
  have hg' := congrArg h.symm hg
  simp only [map_mul, map_add, AlgEquiv.commutes, AlgEquiv.symm_apply_apply] at hh' hg'
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  simp only [map_sub, map_mul]
  linear_combination (ι c₂ * u - ι a₂) * hg' - (h.symm (g u) * ι c₁ - ι a₁) * hh'

/-- Two exchanging automorphisms differ by a non-exchanging one. -/
theorem not_exch_of_exch (hu : Transcendental ℂ u) (h22 : Indep22 u w) (g h : F ≃ₐ[ℂ] F)
    (hg : Exch u w g) (hh : Exch u w h) : ¬ Exch u w (h⁻¹ * g) := by
  obtain ⟨a₁, b₁, c₁, d₁, hP₁, hg⟩ := hg
  obtain ⟨a₂, b₂, c₂, d₂, hP₂, hh⟩ := hh
  rintro ⟨a, b, c, d, hP, hρ⟩
  have hdet₁ := det_ne_of_not_const (fun e ↦ not_const hu g e) a₁ b₁ c₁ d₁ hP₁ hg
  have hdet₂ := det_ne_of_not_const (fun e ↦ not_const hu h e) a₂ b₂ c₂ d₂ hP₂ hh
  have hN := exch_mul g h hg hh
  obtain ⟨z00, z01, -, z10, z11, -⟩ := h22
    ((a₁ * b₂ - b₁ * a₂) * d - (c₁ * b₂ - d₁ * a₂) * b)
    ((a₁ * b₂ - b₁ * a₂) * c - (c₁ * b₂ - d₁ * a₂) * a) 0
    ((b₁ * c₂ - a₁ * d₂) * d - (d₁ * c₂ - c₁ * d₂) * b)
    ((b₁ * c₂ - a₁ * d₂) * c - (d₁ * c₂ - c₁ * d₂) * a) 0 0 0 0 (by
      simp only [map_sub, map_mul, map_zero] at hN ⊢
      linear_combination (-(ι c * w + ι d)) * hN +
        ((ι d₁ * ι c₂ - ι c₁ * ι d₂) * u + (ι c₁ * ι b₂ - ι d₁ * ι a₂)) * hρ)
  have hdetN : (b₁ * c₂ - a₁ * d₂) * (c₁ * b₂ - d₁ * a₂) -
      (a₁ * b₂ - b₁ * a₂) * (d₁ * c₂ - c₁ * d₂) ≠ 0 := by
    rw [show (b₁ * c₂ - a₁ * d₂) * (c₁ * b₂ - d₁ * a₂) -
      (a₁ * b₂ - b₁ * a₂) * (d₁ * c₂ - c₁ * d₂) = (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) by
      ring]
    exact mul_ne_zero hdet₁ hdet₂
  have hc : c = 0 := by
    apply (mul_eq_zero.mp (?_ : ((b₁ * c₂ - a₁ * d₂) * (c₁ * b₂ - d₁ * a₂) -
      (a₁ * b₂ - b₁ * a₂) * (d₁ * c₂ - c₁ * d₂)) * c = 0)).resolve_left hdetN
    linear_combination (c₁ * b₂ - d₁ * a₂) * z11 - (d₁ * c₂ - c₁ * d₂) * z01
  have hd : d = 0 := by
    apply (mul_eq_zero.mp (?_ : ((b₁ * c₂ - a₁ * d₂) * (c₁ * b₂ - d₁ * a₂) -
      (a₁ * b₂ - b₁ * a₂) * (d₁ * c₂ - c₁ * d₂)) * d = 0)).resolve_left hdetN
    linear_combination (c₁ * b₂ - d₁ * a₂) * z10 - (d₁ * c₂ - c₁ * d₂) * z00
  apply hP
  rw [hc, hd]
  simp

/-- A ruling-preserving automorphism transforms `F` into a multiple of itself. -/
theorem transform (φ : Fin 4 → Fin 4 → ℂ) (hcurve : ev33 (fun i j ↦ ι (φ i j)) u w = 0)
    (h33 : Complete33 φ u w) (σ : F ≃ₐ[ℂ] F) {a b c d a' b' c' d' : ℂ}
    (hm : σ w * (ι c * w + ι d) = ι a * w + ι b)
    (hm' : σ u * (ι c' * u + ι d') = ι a' * u + ι b') :
    ∃ lam : ℂ, ∀ T W : ℂ, transF φ a' b' c' d' a b c d T W = lam * evalF φ T W := by
  have hσ := congrArg σ hcurve
  simp only [ev33, map_add, map_mul, map_pow, AlgEquiv.commutes, map_zero] at hσ
  have key : tr33 (fun i j ↦ ι (φ i j)) (ι a') (ι b') (ι c') (ι d') (ι a) (ι b) (ι c) (ι d) u w =
      0 := by
    simp only [tr33]
    rw [← hm, ← hm']
    linear_combination ((ι c' * u + ι d') ^ 3 * (ι c * w + ι d) ^ 3) * hσ
  obtain ⟨lam, hlam⟩ := h33 (trans φ (sym3 a' b' c' d') (sym3 a b c d)) (by
    have e : (fun i j ↦ ι (trans φ (sym3 a' b' c' d') (sym3 a b c d) i j)) =
        trans (fun i j ↦ ι (φ i j)) (sym3 (ι a') (ι b') (ι c') (ι d'))
          (sym3 (ι a) (ι b) (ι c) (ι d)) := by
      funext i j
      rw [map_trans]
      simp only [map_sym3]
    rw [e, ev33_trans]
    exact key)
  refine ⟨lam, fun T W ↦ ?_⟩
  rw [← tr33_eq_transF, ← ev33_trans, ev33_eq_evalF]
  exact hlam T W

/-- **Ruling-preserving automorphisms permute the branch points.** -/
theorem mobAct_of_pres (hu : Transcendental ℂ u) (hw : Transcendental ℂ w)
    (φ : Fin 4 → Fin 4 → ℂ) (hcurve : ev33 (fun i j ↦ ι (φ i j)) u w = 0)
    (h33 : Complete33 φ u w) (hlead : disc3 (φ 3 3) (φ 3 2) (φ 3 1) (φ 3 0) ≠ 0) (R : List ℂ)
    (hR : ∀ z, discT φ z = 0 ↔ z ∈ R) (σ : F ≃ₐ[ℂ] F) (h : Pres u w σ) : MobAct u hu R σ := by
  obtain ⟨a, b, c, d, a', b', c', d', hP, hm, hP', hm'⟩ := h
  have hdet := det_ne hw σ a b c d hP hm
  have hdet' := det_ne hu σ a' b' c' d' hP' hm'
  obtain ⟨lam, htr⟩ := transform φ hcurve h33 σ hm hm'
  have key := root_of_transform φ a' b' c' d' a b c d lam hdet' hdet hlead htr
  refine ⟨a', b', c', d', hdet', ?_, fun z hz ↦ (key z ((hR z).mpr hz)).1,
    fun z hz ↦ (hR _).mp (key z ((hR z).mpr hz)).2⟩
  rw [Branch.mobiusOf_eq_div, map_div₀, ratFuncEmb_algebraMap, ratFuncEmb_algebraMap,
    eq_div_iff (by simpa only [map_add, map_mul, aeval_C, aeval_X] using hP')]
  simp only [map_add, map_mul, aeval_C, aeval_X]
  linear_combination hm'

/-- **An automorphism fixing `u` is the identity.** -/
theorem eq_one_of_fix (hw : Transcendental ℂ w) (h22 : Indep22 u w) (φ : Fin 4 → Fin 4 → ℂ)
    (hcurve : ev33 (fun i j ↦ ι (φ i j)) u w = 0) (h33 : Complete33 φ u w)
    (hker : ∀ v0 v1 v2 v3 : ℂ, φ 0 0 * v0 + φ 0 1 * v1 + φ 0 2 * v2 + φ 0 3 * v3 = 0 →
      φ 1 0 * v0 + φ 1 1 * v1 + φ 1 2 * v2 + φ 1 3 * v3 = 0 →
      φ 2 0 * v0 + φ 2 1 * v1 + φ 2 2 * v2 + φ 2 3 * v3 = 0 →
      φ 3 0 * v0 + φ 3 1 * v1 + φ 3 2 * v2 + φ 3 3 * v3 = 0 →
      v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0)
    (htop : ℂ⟮u, w⟯ = ⊤) (ρ : F ≃ₐ[ℂ] F) (hd : Exch u w ρ ∨ Pres u w ρ) (h : ρ u = u) :
    ρ = 1 := by
  rcases hd with ⟨a, b, c, d, hP, hm⟩ | ⟨a, b, c, d, -, -, -, -, hP, hm, -, -⟩
  · exfalso
    rw [h] at hm
    obtain ⟨-, -, -, z10, z11, -⟩ := h22 (-b) (-a) 0 d c 0 0 0 0 (by
      simp only [map_neg, map_zero]
      linear_combination hm)
    apply hP
    rw [z10, z11]
    simp
  have hdet := det_ne hw ρ a b c d hP hm
  obtain ⟨lam, htr⟩ := transform φ hcurve h33 ρ (a' := 1) (b' := 0) (c' := 0) (d' := 1) hm
    (by simp [h])
  have hv : ∀ W : ℂ, (c * W + d) ^ 3 - lam = 0 ∧ (a * W + b) * (c * W + d) ^ 2 - lam * W = 0 ∧
      (a * W + b) ^ 2 * (c * W + d) - lam * W ^ 2 = 0 ∧ (a * W + b) ^ 3 - lam * W ^ 3 = 0 := by
    intro W
    have hT : ∀ T : ℂ,
        (φ 3 0 * ((c * W + d) ^ 3 - lam) + φ 3 1 * ((a * W + b) * (c * W + d) ^ 2 - lam * W) +
          φ 3 2 * ((a * W + b) ^ 2 * (c * W + d) - lam * W ^ 2) +
          φ 3 3 * ((a * W + b) ^ 3 - lam * W ^ 3)) * T ^ 3 +
        (φ 2 0 * ((c * W + d) ^ 3 - lam) + φ 2 1 * ((a * W + b) * (c * W + d) ^ 2 - lam * W) +
          φ 2 2 * ((a * W + b) ^ 2 * (c * W + d) - lam * W ^ 2) +
          φ 2 3 * ((a * W + b) ^ 3 - lam * W ^ 3)) * T ^ 2 +
        (φ 1 0 * ((c * W + d) ^ 3 - lam) + φ 1 1 * ((a * W + b) * (c * W + d) ^ 2 - lam * W) +
          φ 1 2 * ((a * W + b) ^ 2 * (c * W + d) - lam * W ^ 2) +
          φ 1 3 * ((a * W + b) ^ 3 - lam * W ^ 3)) * T +
        (φ 0 0 * ((c * W + d) ^ 3 - lam) + φ 0 1 * ((a * W + b) * (c * W + d) ^ 2 - lam * W) +
          φ 0 2 * ((a * W + b) ^ 2 * (c * W + d) - lam * W ^ 2) +
          φ 0 3 * ((a * W + b) ^ 3 - lam * W ^ 3)) =
        0 * T ^ 3 + 0 * T ^ 2 + 0 * T + 0 := by
      intro T
      have := htr T W
      simp only [transF, coeffWh, evalF, coeffW] at this
      linear_combination this
    obtain ⟨k3, k2, k1, k0⟩ := cubic_coeffs_eq hT
    exact hker _ _ _ _ k0 k1 k2 k3
  have hb : b = 0 := by
    have : b ^ 3 = 0 := by linear_combination (hv 0).2.2.2
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hdet (by rw [hb]; ring)
  have hc : c = 0 := by
    have h6 : 6 * d * c ^ 2 = 0 := by
      linear_combination (hv 1).1 + (hv (-1)).1 - 2 * (hv 0).1
    have := (mul_eq_zero.mp h6).resolve_left (mul_ne_zero (by norm_num) hd0)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have ha : a = d := by
    have h2 : (a - d) * d ^ 2 = 0 := by
      have h1 := (hv 1).2.1
      have h0 := (hv 0).1
      rw [hb, hc] at h1
      rw [hc] at h0
      linear_combination h1 - h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 hd0))
  have hρw : ρ w = w := by
    have hd' : ι d ≠ 0 := (_root_.map_ne_zero _).mpr hd0
    apply mul_right_cancel₀ hd'
    rw [hb, hc, ha] at hm
    simp only [map_zero, zero_mul, zero_add, add_zero] at hm
    linear_combination hm
  have hext : (ρ : F →ₐ[ℂ] F).comp ℂ⟮u, w⟯.val = ℂ⟮u, w⟯.val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin (hS := rfl)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · simpa using h
    · simpa using hρw
  ext x
  have hx : x ∈ ℂ⟮u, w⟯ := htop ▸ IntermediateField.mem_top
  exact congrArg (fun ψ : ℂ⟮u, w⟯ →ₐ[ℂ] F ↦ ψ ⟨x, hx⟩) hext

/-- Automorphisms determined by their value at `u` and acting on `u` by Möbius maps permuting
`R` embed into the Möbius permutations of `R`. -/
theorem card_mobAct_le (hu : Transcendental ℂ u) (R : List ℂ) (hR : R.Nodup)
    (h3 : 3 ≤ R.length) (hinj : ∀ σ τ : F ≃ₐ[ℂ] F, σ u = τ u → σ = τ) :
    Nat.card {σ : F ≃ₐ[ℂ] F // MobAct u hu R σ} ≤ (images R).ncard := by
  classical
  let G := {σ : F ≃ₐ[ℂ] F // MobAct u hu R σ}
  have hmob : ∀ σ : G, ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      σ.1 u = ratFuncEmb u hu (RatFunc.mobiusOf a b c d) ∧
      (∀ z ∈ R, c * z + d ≠ 0) ∧ (∀ z ∈ R, mob a b c d z ∈ R) := fun σ ↦ σ.2
  choose a b c d hdet hσ hfin hmaps using hmob
  let mo : G → MobOn R := fun σ ↦ ⟨a σ, b σ, c σ, d σ, hdet σ, hfin σ, hmaps σ⟩
  let Φ : G → images R := fun σ ↦ ⟨R.map (mob (a σ) (b σ) (c σ) (d σ)), mo σ, rfl⟩
  obtain ⟨z₁, z₂, z₃, rest, rfl⟩ : ∃ z₁ z₂ z₃ rest, R = z₁ :: z₂ :: z₃ :: rest := by
    rcases R with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, rest⟩⟩⟩ <;> simp at h3 ⊢
  have hzR : ∀ i : Fin 3, ![z₁, z₂, z₃] i ∈ z₁ :: z₂ :: z₃ :: rest := by
    intro i; fin_cases i <;> simp
  have hzi : Function.Injective ![z₁, z₂, z₃] := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hR
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hfib : ∀ σ τ, Φ σ = Φ τ → σ.1 u = τ.1 u := by
    intro σ τ h
    have hl := congrArg Subtype.val h
    simp only [Φ, List.map_inj_left] at hl
    rw [hσ σ, hσ τ, Branch.mobiusOf_eq_of_three (hdet σ) (hdet τ) _ hzi
      (fun i ↦ (mo σ).fin _ (hzR i)) (fun i ↦ (mo τ).fin _ (hzR i)) (fun i ↦ hl _ (hzR i))]
  have hΦ : Function.Injective Φ := fun σ τ h ↦ Subtype.ext (hinj _ _ (hfib σ τ h))
  have : Finite (images (z₁ :: z₂ :: z₃ :: rest)) := (Branch.images_finite _ hR).to_subtype
  exact Nat.card_le_card_of_injective Φ hΦ

end

noncomputable section

variable {L : Type*} [Field L] [Algebra ℂ L]

/-- **At most `2 · #(Möbius permutations of the branch points)` automorphisms.** -/
theorem card_le [Finite (L ≃ₐ[ℂ] L)] (hL : IsFunctionField ℂ L)
    (hex : IsIntegrallyClosedIn ℂ L) (hg : genus ℂ L = 4) {D : Divisor ℂ L}
    (hD : Divisor.degree D = 6) (Y : Fin 4 → L) (hY : ∀ i, Y i ∈ riemannRochSpace D)
    (hli : LinearIndependent ℂ Y) (hquad : Y 0 * Y 3 = Y 1 * Y 2) (u w : L)
    (e1 : Y 1 = u * Y 0) (e2 : Y 2 = w * Y 0) (htop : ℂ⟮u, w⟯ = ⊤) (h22 : Indep22 u w)
    (φ : Fin 4 → Fin 4 → ℂ) (hcurve : ev33 (fun i j ↦ algebraMap ℂ L (φ i j)) u w = 0)
    (h33 : Complete33 φ u w) (hlead : disc3 (φ 3 3) (φ 3 2) (φ 3 1) (φ 3 0) ≠ 0)
    (hker : ∀ v0 v1 v2 v3 : ℂ, φ 0 0 * v0 + φ 0 1 * v1 + φ 0 2 * v2 + φ 0 3 * v3 = 0 →
      φ 1 0 * v0 + φ 1 1 * v1 + φ 1 2 * v2 + φ 1 3 * v3 = 0 →
      φ 2 0 * v0 + φ 2 1 * v1 + φ 2 2 * v2 + φ 2 3 * v3 = 0 →
      φ 3 0 * v0 + φ 3 1 * v1 + φ 3 2 * v2 + φ 3 3 * v3 = 0 →
      v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0)
    (R : List ℂ) (hRnd : R.Nodup) (h3 : 3 ≤ R.length) (hR : ∀ z, discT φ z = 0 ↔ z ∈ R) :
    Nat.card (L ≃ₐ[ℂ] L) ≤ 2 * (images R).ncard := by
  have h0 : Y 0 ≠ 0 := hli.ne_zero 0
  have e3 : Y 3 = u * w * Y 0 := by
    apply mul_left_cancel₀ h0
    rw [hquad, e1, e2]; ring
  have hu : Transcendental ℂ u := not_alg_of_indep hli (by decide) u e1
  have hw : Transcendental ℂ w := not_alg_of_indep hli (by decide) w e2
  -- every automorphism exchanges or preserves the rulings
  have dich (σ : L ≃ₐ[ℂ] L) : Exch u w σ ∨ Pres u w σ := by
    obtain ⟨A, k, -, hk, hact⟩ := Row30.canonical_action_of_card_eq_genus hL hex
      (by simp [hg]) D (by rw [hD, hg]; norm_num) Y hY hli σ
    have hl (i : Fin 4) : k * σ (Y i) = ell (A i) u w * Y 0 := by
      rw [← hact i, Fin.sum_univ_four, e1, e2, e3, ell]
      simp only [Algebra.smul_def]
      ring
    have hσ0 : σ (Y 0) ≠ 0 := (map_ne_zero σ).mpr h0
    have hl0 : ell (A 0) u w ≠ 0 := by
      intro e
      have := hl 0
      rw [e, zero_mul] at this
      exact mul_ne_zero hk hσ0 this
    have hσt : σ u * ell (A 0) u w = ell (A 1) u w := by
      apply mul_right_cancel₀ h0
      rw [mul_assoc, ← hl 0, ← hl 1, e1, map_mul]
      ring
    have hσw : σ w * ell (A 0) u w = ell (A 2) u w := by
      apply mul_right_cancel₀ h0
      rw [mul_assoc, ← hl 0, ← hl 2, e2, map_mul]
      ring
    have hq : ell (A 0) u w * ell (A 3) u w = ell (A 1) u w * ell (A 2) u w := by
      apply mul_right_cancel₀ (pow_ne_zero 2 h0)
      have e := congrArg σ hquad
      rw [map_mul, map_mul] at e
      linear_combination (k ^ 2) * e - (Y 0 * ell (A 3) u w) * hl 0 - (k * σ (Y 0)) * hl 3 +
        (Y 0 * ell (A 2) u w) * hl 1 + (k * σ (Y 1)) * hl 2
    exact segre22 hw h22 σ A hl0 hσt hσw hq
  have hpres (σ : L ≃ₐ[ℂ] L) (h : Pres u w σ) : MobAct u hu R σ :=
    mobAct_of_pres hu hw φ hcurve h33 hlead R hR σ h
  have hinj : ∀ σ τ : L ≃ₐ[ℂ] L, σ u = τ u → σ = τ := by
    intro σ τ h
    have h1 : τ⁻¹ * σ = 1 := eq_one_of_fix hw h22 φ hcurve h33 hker htop _ (dich _) (by
      rw [AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
    exact (inv_mul_eq_one.mp h1).symm
  have hcount := card_mobAct_le hu R hRnd h3 hinj
  have htwo := card_le_two_mul (G := L ≃ₐ[ℂ] L) (MobAct u hu R) (Exch u w)
    (fun σ ↦ (dich σ).symm.imp_left (hpres σ)) (by
      intro g h hg hh
      rcases dich (h⁻¹ * g) with hE | hP
      · exact absurd hE (not_exch_of_exch hu h22 g h hg hh)
      · exact hpres _ hP)
  exact htwo.trans (Nat.mul_le_mul_left 2 hcount)

end

end Paper60.OpusBases.X38.Bidegree

#print axioms Paper60.OpusBases.X38.Bidegree.segre22
#print axioms Paper60.OpusBases.X38.Bidegree.card_le
