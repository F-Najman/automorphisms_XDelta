import Paper60.OpusBases.X60.Stab
import Paper60.OpusBases.X60.QuadC
import Paper60.Row30.Canonical
import Paper60.Level63CanonicalFieldGeneration

/-! # The automorphism group of a curve with the canonical model of X₀(60)

Let `L` be a function field of genus seven with canonical coordinates `r₀, …, r₆` satisfying the ten
quadrics, the eighteen products `prs` independent and `r₁ − r₃ − r₅ = 1`. Every automorphism acts on
the coordinates by an invertible `A` (`Row30.canonical_action_of_card_eq_genus`) that transports the
quadrics (`transport_of_act`, using `quad_complete`), fixes the vertex and the hyperplane (`QuadC`) and
permutes the twelve branch points by an element of `R` (`realize_of`). Two automorphisms inducing the
same permutation differ by the reflection in the hyperplane or not at all (`dichotomy`, `faithful`), so
`#Aut ≤ 2 · #R ≤ 24` (`card_le`).
-/

namespace Paper60.OpusBases.X60

open Matrix Finset TauCeti

section field

variable {L : Type*} [Field L] [Algebra ℂ L]

/-- The quadratic form `Σ Eᵢⱼ xᵢ xⱼ` on `L⁷`. -/
def quadL (E : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → L) : L := ∑ i, ∑ j, E i j • (x i * x j)

theorem quadL_add (E F : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → L) :
    quadL (E + F) x = quadL E x + quadL F x := by
  simp [quadL, add_smul, Finset.sum_add_distrib]

theorem quadL_sub (E F : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → L) :
    quadL (E - F) x = quadL E x - quadL F x := by
  simp [quadL, sub_smul, Finset.sum_sub_distrib]

theorem quadL_smul (c : ℂ) (E : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → L) :
    quadL (c • E) x = c • quadL E x := by
  simp [quadL, Finset.smul_sum, mul_smul]

theorem quadL_sum {ι : Type*} (s : Finset ι) (E : ι → Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → L) :
    quadL (∑ k ∈ s, E k) x = ∑ k ∈ s, quadL (E k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadL]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quadL_add, ih]

/-- The eighteen independent products. -/
def prs : Fin 18 → Fin 7 × Fin 7 :=
  ![(0, 0), (0, 1), (1, 1), (1, 2), (1, 6), (2, 2), (2, 3), (2, 6), (3, 3), (3, 4), (3, 5), (3, 6), (4, 4), (4, 5), (4, 6), (5, 5), (5, 6), (6, 6)]

/-- The coefficient of the `a`-th product in a symmetric form. -/
def coeffA (A : Matrix (Fin 7) (Fin 7) ℂ) (a : Fin 18) : ℂ :=
  if (prs a).1 = (prs a).2 then A (prs a).1 (prs a).2 else 2 * A (prs a).1 (prs a).2

set_option maxHeartbeats 1000000 in
theorem quadL_expand (A : Matrix (Fin 7) (Fin 7) ℂ) (hs : Aᵀ = A)
    (hp : ∀ l, A (piv l).1 (piv l).2 = 0) (x : Fin 7 → L) :
    quadL A x = ∑ a, coeffA A a • (x (prs a).1 * x (prs a).2) := by
  have ht (i j : Fin 7) : A j i = A i j := congrFun (congrFun hs i) j
  have p0 : A 0 2 = 0 := hp 0
  have p1 : A 0 3 = 0 := hp 1
  have p2 : A 0 4 = 0 := hp 2
  have p3 : A 0 5 = 0 := hp 3
  have p4 : A 0 6 = 0 := hp 4
  have p5 : A 1 3 = 0 := hp 5
  have p6 : A 1 4 = 0 := hp 6
  have p7 : A 1 5 = 0 := hp 7
  have p8 : A 2 4 = 0 := hp 8
  have p9 : A 2 5 = 0 := hp 9
  simp only [quadL, coeffA, prs, Fin.sum_univ_succ, Fin.sum_univ_zero, Algebra.smul_def]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.reduceSucc, Matrix.cons_val]
  simp only [ht 0 1, ht 0 2, ht 1 2, ht 0 3, ht 1 3, ht 2 3, ht 0 4, ht 1 4, ht 2 4, ht 3 4, ht 0 5, ht 1 5, ht 2 5, ht 3 5, ht 4 5, ht 0 6, ht 1 6, ht 2 6, ht 3 6, ht 4 6, ht 5 6, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9]
  simp only [map_zero, map_mul, map_ofNat, zero_mul, add_zero, zero_add, Fin.reduceEq,
    ↓reduceIte]
  ring

theorem coeffA_eq_zero {A : Matrix (Fin 7) (Fin 7) ℂ} (hs : Aᵀ = A)
    (hp : ∀ l, A (piv l).1 (piv l).2 = 0) (hc : ∀ a, coeffA A a = 0) : A = 0 := by
  have ht (i j : Fin 7) : A j i = A i j := congrFun (congrFun hs i) j
  have hupper : ∀ i j : Fin 7, i ≤ j → A i j = 0 := by
    have hprs (a : Fin 18) : A (prs a).1 (prs a).2 = 0 := by
      have := hc a
      simp only [coeffA] at this
      split_ifs at this
      · exact this
      · simpa using this
    have cov : ∀ i j : Fin 7, i ≤ j → (∃ l, piv l = (i, j)) ∨ ∃ a, prs a = (i, j) := by decide
    intro i j hij
    rcases cov i j hij with ⟨l, hl⟩ | ⟨a, ha⟩
    · simpa [hl] using hp l
    · simpa [ha] using hprs a
  ext i j
  rcases le_total i j with h | h
  · exact hupper i j h
  · rw [← ht]; exact hupper j i h

/-- **Completeness of the ten quadrics.** -/
theorem quad_complete (x : Fin 7 → L) (hQ : ∀ k, quadL (QC k) x = 0)
    (hli : LinearIndependent ℂ (fun a : Fin 18 => x (prs a).1 * x (prs a).2))
    (E : Matrix (Fin 7) (Fin 7) ℂ) (hs : Eᵀ = E) (he : quadL E x = 0) :
    E = ∑ k, E (piv k).1 (piv k).2 • QC k := by
  set A := E - ∑ k, E (piv k).1 (piv k).2 • QC k
  have hsA : Aᵀ = A := by
    simp only [A, transpose_sub, transpose_sum, transpose_smul, QC_symm, hs]
  have hpA (l : Fin 10) : A (piv l).1 (piv l).2 = 0 := by
    have e (c : Fin 10) : E (piv c).1 (piv c).2 * ((QZ c (piv l).1 (piv l).2 : ℤ) : ℂ) =
        if c = l then E (piv l).1 (piv l).2 else 0 := by
      rw [QZ_piv c l]
      split_ifs with h
      · subst h; simp
      · simp
    simp only [A, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, QC,
      Matrix.map_apply, e, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have hq : quadL A x = 0 := by
    have : quadL A x = quadL E x - ∑ k, E (piv k).1 (piv k).2 • quadL (QC k) x := by
      simp only [A, quadL_sub, quadL_sum, quadL_smul]
    rw [this, he, Finset.sum_eq_zero fun k _ => by rw [hQ k, smul_zero], sub_zero]
  rw [quadL_expand A hsA hpA x] at hq
  have hc := Fintype.linearIndependent_iff.mp hli _ hq
  exact sub_eq_zero.mp (coeffA_eq_zero hsA hpA hc)

theorem quadL_eq_dot (E : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → L) :
    quadL E x = x ⬝ᵥ ((E.map (algebraMap ℂ L)) *ᵥ x) := by
  simp only [quadL, dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.map_apply, Algebra.smul_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quadL_congr (A E : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → L) :
    quadL (A.transpose * E * A) x = quadL E (fun i => ∑ j, A i j • x j) := by
  have hvec : (fun i => ∑ j, A i j • x j) = (A.map (algebraMap ℂ L)) *ᵥ x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def]
  rw [hvec, quadL_eq_dot, quadL_eq_dot]
  simp only [Matrix.map_mul, Matrix.transpose_map, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem quadL_action (E : Matrix (Fin 7) (Fin 7) ℂ) (x : Fin 7 → L) (σ : L ≃ₐ[ℂ] L) (k : L) :
    quadL E (fun i => k * σ (x i)) = k ^ 2 * σ (quadL E x) := by
  simp only [quadL, Algebra.smul_def, map_sum, map_mul, AlgEquiv.commutes, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The canonical action transports the quadrics.** -/
theorem transport_of_act {x : Fin 7 → L} (hQ : ∀ k, quadL (QC k) x = 0)
    (hli : LinearIndependent ℂ (fun a : Fin 18 => x (prs a).1 * x (prs a).2))
    (σ : L ≃ₐ[ℂ] L) (A : Matrix (Fin 7) (Fin 7) ℂ) (k : L)
    (hact : ∀ i, (∑ j, A i j • x j) = k * σ (x i)) :
    Transports A (fun l m => (Aᵀ * QC l * A) (piv m).1 (piv m).2) := by
  intro l
  have hsym : (Aᵀ * QC l * A)ᵀ = Aᵀ * QC l * A := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, QC_symm, Matrix.mul_assoc]
  have hzero : quadL (Aᵀ * QC l * A) x = 0 := by
    rw [quadL_congr]
    simp_rw [hact]
    rw [quadL_action, hQ, map_zero, mul_zero]
  exact quad_complete x hQ hli _ hsym hzero

/-- **Faithfulness.** Two automorphisms with proportional matrices agree. -/
theorem faithful (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 12) (x : Fin 7 → L) (hm : ∀ i, x i ∈ riemannRochSpace D)
    (hnorm : x 1 - x 3 - x 5 = 1)
    (hli : LinearIndependent ℂ (fun a : Fin 18 => x (prs a).1 * x (prs a).2))
    {σ τ : L ≃ₐ[ℂ] L} {A B : Matrix (Fin 7) (Fin 7) ℂ} {kσ kτ : L} (hkτ : kτ ≠ 0)
    (hσ : ∀ i, (∑ j, A i j • x j) = kσ * σ (x i)) (hτ : ∀ i, (∑ j, B i j • x j) = kτ * τ (x i))
    {u : ℂ} (hu : u ≠ 0) (hAB : ∀ v, A *ᵥ v = u • (B *ᵥ v)) : σ = τ := by
  have hAB' : A = u • B := by
    ext i j
    have := congrFun (hAB (Pi.single j 1)) i
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  set c := algebraMap ℂ L u * kτ
  have hc : c ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr hu) hkτ
  have he (i : Fin 7) : kσ * σ (x i) = c * τ (x i) := by
    rw [← hσ, hAB']
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hτ]
    rw [Algebra.smul_def, ← mul_assoc]
  have hs : kσ = c := by
    have h1 : σ (x 1 - x 3 - x 5) = 1 := by rw [hnorm, map_one]
    have h2 : τ (x 1 - x 3 - x 5) = 1 := by rw [hnorm, map_one]
    simp only [map_sub] at h1 h2
    linear_combination he 1 - he 3 - he 5 - kσ * h1 + c * h2
  let E : IntermediateField ℂ L :=
    (AlgHom.equalizer (σ : L →ₐ[ℂ] L) (τ : L →ₐ[ℂ] L)).toIntermediateField fun t ht => by
      simp only [AlgHom.mem_equalizer, map_inv₀] at ht ⊢
      rw [ht]
  have hxE (i : Fin 7) : x i ∈ E := by
    change σ (x i) = τ (x i)
    exact mul_left_cancel₀ hc (by rw [← hs, he i, hs])
  have ht : E = ⊤ := by
    apply intermediateField_eq_top_of_independent_sections hL _ hli (by simp)
      (add_nonneg hD0 hD0) (fun j => mul_mem_riemannRochSpace_add (hm _) (hm _))
    · norm_num [Divisor.degree_add, hD]
    · exact fun j => E.mul_mem (hxE _) (hxE _)
  apply AlgEquiv.ext
  intro t
  change t ∈ E
  rw [ht]
  exact IntermediateField.mem_top

end field

/-! ### From the matrix to a permutation of the branch points -/

/-- Inclusion of the hyperplane coordinates. -/
def ιM : Matrix (Fin 7) (Fin 6) ℂ :=
  !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; 1, 0, 1, 0, 0, 2;
    0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1]

theorem ιM_H6 {x : Fin 7 → ℂ} (hx : hC ⬝ᵥ x = 0) : ιM *ᵥ (fun b => x (H6 b)) = x := by
  have h4 : x 4 = x 0 + x 2 + 2 * x 6 := by
    simp [hC, hZ, dotProduct, Fin.sum_univ_succ] at hx
    linear_combination -hx
  funext i
  fin_cases i <;> simp [ιM, H6, mulVec, dotProduct, Fin.sum_univ_succ, h4]
  ring

theorem hC_ιM (y : Fin 6 → ℂ) : hC ⬝ᵥ (ιM *ᵥ y) = 0 := by
  simp [hC, hZ, ιM, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem H6_ιM (y : Fin 6 → ℂ) : (fun b => (ιM *ᵥ y) (H6 b)) = y := by
  funext b
  fin_cases b <;> simp [ιM, H6, mulVec, dotProduct, Fin.sum_univ_succ]

theorem symQK : ∀ k i j, sym (QK k) i j = ((QZ k i j : ℤ) : K) := by decide +kernel

theorem hK_eq : ∀ j, hK j = ((hZ j : ℤ) : K) := by decide +kernel

theorem two_quad_QK (k : Fin 10) (x : Fin 7 → ℂ) : x ⬝ᵥ (QC k *ᵥ x) = 2 * quad (QK k) x := by
  rw [two_mul_quad]
  simp only [symQK, map_intCast, dotProduct, mulVec, QC, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem lin_hK (x : Fin 7 → ℂ) : lin hK x = hC ⬝ᵥ x := by
  simp only [lin, hK_eq, map_intCast, dotProduct, hC]

theorem β_h (i : Fin 12) : hC ⬝ᵥ β i = 0 := by
  rw [← lin_hK]
  have := congrArg evalC (βK_h i)
  simpa [lin, β, map_sum, map_mul] using this

theorem β_quad (i : Fin 12) (k : Fin 10) : β i ⬝ᵥ (QC k *ᵥ β i) = 0 := by
  rw [two_quad_QK]
  have := congrArg evalC (βK_quad i k)
  simp only [map_sum, map_mul, map_zero] at this
  simp only [quad, β, this, mul_zero]

theorem β_six (i : Fin 12) : β i 6 = 4 := b6_five i

theorem β_injective : Function.Injective β := fun _ _ h =>
  b6_injective (funext fun a => congrFun h (H6 a))

/-- **Every transport permutes the branch points.** -/
theorem realize_of {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : A.det ≠ 0) {T : Matrix (Fin 10) (Fin 10) ℂ}
    (hT : Transports A T) : ∃ (g : Matrix (Fin 6) (Fin 6) ℂ) (π : Equiv.Perm (Fin 12)),
      Realizes g π ∧ ∀ x, hC ⬝ᵥ x = 0 → (fun a => (A *ᵥ x) (H6 a)) = g *ᵥ fun b => x (H6 b) := by
  obtain ⟨c, hc, hv⟩ := vertex hA hT
  have hh := hyper_inv hT hc hv
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  set g : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun a b => (A * ιM) (H6 a) b
  have hg (y : Fin 6 → ℂ) : g *ᵥ y = fun a => (A *ᵥ (ιM *ᵥ y)) (H6 a) := by
    funext a
    rw [mulVec_mulVec]
    rfl
  have hlink (x : Fin 7 → ℂ) (hx : hC ⬝ᵥ x = 0) :
      (fun a => (A *ᵥ x) (H6 a)) = g *ᵥ fun b => x (H6 b) := by
    rw [hg, ιM_H6 hx]
  -- images of the branch points
  have himg (i : Fin 12) : ∃ j : Fin 12, ∃ c' : ℂ, A *ᵥ β i = c' • β j := by
    apply elim
    · intro k
      have h := quad_transport hT k (β i)
      rw [two_quad_QK] at h
      have : ∑ l, T k l * (β i ⬝ᵥ (QC l *ᵥ β i)) = 0 := by simp [β_quad]
      rw [this] at h
      exact (mul_eq_zero.mp h).resolve_left two_ne_zero
    · rw [lin_hK, hh, β_h, mul_zero]
  choose J C hJ using himg
  have hβ0 (i : Fin 12) : β i ≠ 0 := fun h => by
    have := congrFun h 6
    rw [β_six] at this
    norm_num at this
  have hinj (y : Fin 7 → ℂ) (h : A *ᵥ y = 0) : y = 0 := by
    have := congrArg (fun z => A⁻¹ *ᵥ z) h
    simpa [mulVec_mulVec, nonsing_inv_mul _ hAu] using this
  have hC0 (i : Fin 12) : C i ≠ 0 := by
    intro h0
    have := hJ i
    rw [h0, zero_smul] at this
    exact hβ0 i (hinj _ this)
  have hJinj : Function.Injective J := by
    intro i i' h
    have e : A *ᵥ (C i' • β i - C i • β i') = 0 := by
      rw [mulVec_sub, mulVec_smul, mulVec_smul, hJ, hJ, h, smul_smul, smul_smul, mul_comm, sub_self]
    have e := sub_eq_zero.mp (hinj _ e)
    have e6 := congrFun e 6
    simp only [Pi.smul_apply, smul_eq_mul, β_six] at e6
    have hcc : C i' = C i := by linear_combination e6 / 4
    rw [hcc] at e
    exact β_injective (smul_right_injective _ (hC0 i) e)
  set π : Equiv.Perm (Fin 12) := Equiv.ofBijective J hJinj.bijective_of_finite
  refine ⟨g, π, ⟨?_, fun i => ⟨C i, hC0 i, ?_⟩⟩, hlink⟩
  · intro h0
    obtain ⟨y, hy, hgy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hy
    have hz : hC ⬝ᵥ (A *ᵥ (ιM *ᵥ y)) = 0 := by rw [hh, hC_ιM, mul_zero]
    have hAz : A *ᵥ (ιM *ᵥ y) = 0 := by
      rw [← ιM_H6 hz]
      have : (fun b => (A *ᵥ (ιM *ᵥ y)) (H6 b)) = 0 := by rw [← hg, hgy]
      rw [this, mulVec_zero]
    have hz0 := hinj _ hAz
    rw [← H6_ιM y, hz0]
    rfl
  · have e := hlink (β i) (β_h i)
    rw [hJ] at e
    show g *ᵥ (fun b => β i (H6 b)) = C i • fun a => β (π i) (H6 a)
    rw [← e]
    funext a
    simp [π]

/-! ### The count -/

/-- The reflection in the hyperplane. -/
noncomputable def wr (x : Fin 7 → ℂ) : Fin 7 → ℂ := x - ((hC ⬝ᵥ x) / 3) • vC

theorem wr_wr (x : Fin 7 → ℂ) : wr (wr x) = x := by
  have h : hC ⬝ᵥ wr x = -(hC ⬝ᵥ x) := by
    simp only [wr, dotProduct_sub, dotProduct_smul, hC_vC, smul_eq_mul]
    ring
  simp only [wr] at h ⊢
  rw [h]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Fibres with at most two points. -/
theorem card_le_two_mul {α β : Type*} [Finite α] [Finite β] (f : α → β)
    (h : ∀ a b c, f a = f b → f a = f c → a = b ∨ a = c ∨ b = c) :
    Nat.card α ≤ 2 * Nat.card β := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have key := Finset.card_le_mul_card_image (s := (Finset.univ : Finset α)) (f := f) 2 (by
    intro b _
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a1, a2, a3, h1, h2, h3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3
    rcases h a1 a2 a3 (h1.trans h2.symm) (h1.trans h3.symm) with e | e | e
    · exact h12 e
    · exact h13 e
    · exact h23 e)
  calc Fintype.card α = (Finset.univ : Finset α).card := rfl
    _ ≤ 2 * (Finset.univ.image f).card := key
    _ ≤ 2 * Fintype.card β := Nat.mul_le_mul_left _ (Finset.card_le_univ _)

section main

variable {L : Type*} [Field L] [Algebra ℂ L]

set_option maxHeartbeats 1000000 in
/-- **At most 24 automorphisms.** -/
theorem card_le (hL : IsFunctionField ℂ L) (hex : IsIntegrallyClosedIn ℂ L) (hg : genus ℂ L = 7)
    {D : Divisor ℂ L} (hD0 : 0 ≤ D) (hD : Divisor.degree D = 12)
    (r : Fin 7 → L) (hr : ∀ i, r i ∈ riemannRochSpace D) (hli : LinearIndependent ℂ r)
    (hprod : LinearIndependent ℂ (fun a : Fin 18 => r (prs a).1 * r (prs a).2))
    (hQ : ∀ k, quadL (QC k) r = 0) (hnorm : r 1 - r 3 - r 5 = 1) [Finite (L ≃ₐ[ℂ] L)] :
    Nat.card (L ≃ₐ[ℂ] L) ≤ 24 := by
  choose A k hdet hk hact using fun σ : L ≃ₐ[ℂ] L =>
    Row30.canonical_action_of_card_eq_genus hL hex (by simp [hg]) D (by rw [hD, hg]; norm_num)
      r hr hli σ
  have hT (σ : L ≃ₐ[ℂ] L) := transport_of_act hQ hprod σ (A σ) (k σ) (hact σ)
  choose g π hgπ hlink using fun σ => realize_of (hdet σ) (hT σ)
  let Φ : (L ≃ₐ[ℂ] L) → R := fun σ => ⟨π σ, g σ, hgπ σ⟩
  have hsame (σ τ : L ≃ₐ[ℂ] L) (h : π σ = π τ) : ∃ u : ℂ, u ≠ 0 ∧
      ((∀ x, A σ *ᵥ x = u • (A τ *ᵥ x)) ∨ (∀ x, A σ *ᵥ x = u • (A τ *ᵥ wr x))) := by
    have hreal := (hgπ σ).mul (hgπ τ).inv
    rw [h, inv_mul_cancel] at hreal
    obtain ⟨cc, hcc0, -, hsc⟩ := scalar_of_fix hreal (fun _ => rfl) rfl
    have hτu : IsUnit (g τ).det := isUnit_iff_ne_zero.mpr (hgπ τ).1
    have hgg (y : Fin 6 → ℂ) : g σ *ᵥ y = cc fP • (g τ *ᵥ y) := by
      calc g σ *ᵥ y = g τ *ᵥ (((g τ)⁻¹ * g σ) *ᵥ y) := by
            rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hτu, Matrix.one_mul]
        _ = cc fP • (g τ *ᵥ y) := by rw [hsc y, mulVec_smul]
    obtain ⟨a, ha, hav⟩ := vertex (hdet σ) (hT σ)
    obtain ⟨b, hb, hbv⟩ := vertex (hdet τ) (hT τ)
    have hBh := hyper_inv (hT τ) hb hbv
    have hAh := hyper_inv (hT σ) ha hav
    have hAB : ∀ x, hC ⬝ᵥ x = 0 → A σ *ᵥ x = cc fP • (A τ *ᵥ x) := by
      intro x hx
      have hx1 : hC ⬝ᵥ (A σ *ᵥ x) = 0 := by rw [hAh, hx, mul_zero]
      have hx2 : hC ⬝ᵥ (A τ *ᵥ x) = 0 := by rw [hBh, hx, mul_zero]
      rw [← ιM_H6 hx1, ← ιM_H6 hx2, hlink σ x hx, hlink τ x hx, hgg, mulVec_smul]
    refine ⟨cc fP, hcc0 fP, ?_⟩
    rcases dichotomy (hT σ) (hT τ) hav hbv hBh hAB with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hfaith (σ τ : L ≃ₐ[ℂ] L) {u : ℂ} (hu : u ≠ 0) (h : ∀ x, A σ *ᵥ x = u • (A τ *ᵥ x)) :
      σ = τ :=
    faithful hL hD0 hD r hr hnorm hprod (hk τ) (hact σ) (hact τ) hu h
  have hfib : ∀ σ τ ρ, Φ σ = Φ τ → Φ σ = Φ ρ → σ = τ ∨ σ = ρ ∨ τ = ρ := by
    intro σ τ ρ h1 h2
    have e1 : π σ = π τ := congrArg Subtype.val h1
    have e2 : π σ = π ρ := congrArg Subtype.val h2
    obtain ⟨u, hu, hs1 | hs1⟩ := hsame σ τ e1
    · exact Or.inl (hfaith σ τ hu hs1)
    obtain ⟨u', hu', hs2 | hs2⟩ := hsame σ ρ e2
    · exact Or.inr (Or.inl (hfaith σ ρ hu' hs2))
    · right; right
      apply hfaith τ ρ (div_ne_zero hu' hu)
      intro x
      have := (hs1 (wr x)).symm.trans (hs2 (wr x))
      rw [wr_wr] at this
      calc A τ *ᵥ x = u⁻¹ • (u • (A τ *ᵥ x)) := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
        _ = u⁻¹ • (u' • (A ρ *ᵥ x)) := by rw [this]
        _ = (u' / u) • (A ρ *ᵥ x) := by rw [smul_smul, div_eq_inv_mul]
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ 2 * Nat.card R := card_le_two_mul Φ hfib
    _ ≤ 2 * 12 := Nat.mul_le_mul_left _ card_R_le

end main

end Paper60.OpusBases.X60
