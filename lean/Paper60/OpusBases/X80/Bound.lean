import Paper60.OpusBases.X80.Curve
import Paper60.OpusBases.X80.RankData
import Paper60.Row30.Canonical
import Paper60.Level63CanonicalFieldGeneration

/-! # At most forty-eight automorphisms on the canonical model of X₀(80)

Let `L` be a function field of genus seven with canonical coordinates `r₀, …, r₆` (independent, in
`L(D)`, `D ≥ 0`, `deg D = 12`) satisfying the ten quadrics `QC k` of `X80.Curve`, with the eighteen
products `pairs` independent and `r₀ = 1`.

* Every automorphism `σ` acts on the coordinates by an invertible `A`
  (`Row30.canonical_action_of_card_eq_genus`), and `A` transports the span `Q` of the quadrics
  (`pres_of_act`, using the completeness `quad_complete`: a symmetric `E` with `E(r) = 0` lies in `Q`;
  the pivot of the diagonal quadric `C` is the monomial `z₂²`, whose entry in `CZ` is `2`).
* `X80.classify80`: `A` is monomial with one of the twelve admissible permutations `goodSet`.
* `X80.kernel80`: if `τ` has the same permutation, then `A_σ = A_τ · diag(ν)` with
  `ν = ν₀ · χ(ε₁, ε₃)` and `ε₁² = ε₃² = 1`.
* `faithful`: proportional matrices come from the same automorphism (the factor is fixed by
  `r₀ = 1`, and the eighteen products generate `L`).

For each `σ` let `β σ` be a fixed automorphism with the same triple (`Function.invFun`), and write
`A_σ = A_{β σ} · diag(ν₀ · χ(ε₁, ε₃))`. Then `σ ↦ (triple, ε₁ = 1, ε₃ = 1)` is injective into
`goodSet × Bool × Bool`, and `#Aut(L) ≤ 12 · 4 = 48` (`card_le`). -/

namespace Paper60.OpusBases.X80

open Matrix Finset TauCeti Paper60.OpusBases.DP6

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

/-- The pivot monomials: the `k`-th quadric is the only one containing `piv k`. -/
def piv : Fin 10 → Fin 7 × Fin 7 :=
  ![(1, 4), (2, 5), (3, 6), (1, 3), (2, 4), (3, 5), (4, 6), (1, 5), (2, 6), (2, 2)]

/-- The entry of the `k`-th quadric at its pivot (twice the coefficient for the diagonal pivot). -/
def pv : Fin 10 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 2]

theorem QZ_piv : ∀ c l, QZ c (piv l).1 (piv l).2 = if c = l then pv l else 0 := by decide

theorem pv_ne (l : Fin 10) : (pv l : ℂ) ≠ 0 := by
  have : pv l ≠ 0 := by fin_cases l <;> decide
  exact_mod_cast this

/-- The coefficient of the `a`-th product in a symmetric form. -/
def coeffA (A : Matrix (Fin 7) (Fin 7) ℂ) (a : Fin 18) : ℂ :=
  if (pairs a).1 = (pairs a).2 then A (pairs a).1 (pairs a).2 else 2 * A (pairs a).1 (pairs a).2

theorem pairs_eq : pairs = ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1),
    (1, 2), (1, 6), (2, 3), (3, 3), (3, 4), (4, 4), (4, 5), (5, 5), (5, 6), (6, 6)] := by
  decide

set_option maxHeartbeats 1000000 in
theorem quadL_expand (A : Matrix (Fin 7) (Fin 7) ℂ) (hs : Aᵀ = A)
    (hp : ∀ l, A (piv l).1 (piv l).2 = 0) (x : Fin 7 → L) :
    quadL A x = ∑ a, coeffA A a • (x (pairs a).1 * x (pairs a).2) := by
  have ht (i j : Fin 7) : A j i = A i j := congrFun (congrFun hs i) j
  have p0 : A 1 4 = 0 := hp 0
  have p1 : A 2 5 = 0 := hp 1
  have p2 : A 3 6 = 0 := hp 2
  have p3 : A 1 3 = 0 := hp 3
  have p4 : A 2 4 = 0 := hp 4
  have p5 : A 3 5 = 0 := hp 5
  have p6 : A 4 6 = 0 := hp 6
  have p7 : A 1 5 = 0 := hp 7
  have p8 : A 2 6 = 0 := hp 8
  have p9 : A 2 2 = 0 := hp 9
  simp only [quadL, coeffA, pairs_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, Algebra.smul_def]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.reduceSucc, Matrix.cons_val]
  simp only [ht 0 1, ht 0 2, ht 1 2, ht 0 3, ht 1 3, ht 2 3, ht 0 4, ht 1 4, ht 2 4, ht 3 4,
    ht 0 5, ht 1 5, ht 2 5, ht 3 5, ht 4 5, ht 0 6, ht 1 6, ht 2 6, ht 3 6, ht 4 6, ht 5 6, p0, p1,
    p2, p3, p4, p5, p6, p7, p8, p9]
  simp only [map_zero, map_mul, map_ofNat, zero_mul, add_zero, zero_add, Fin.reduceEq,
    ↓reduceIte]
  ring

theorem coeffA_eq_zero {A : Matrix (Fin 7) (Fin 7) ℂ} (hs : Aᵀ = A)
    (hp : ∀ l, A (piv l).1 (piv l).2 = 0) (hc : ∀ a, coeffA A a = 0) : A = 0 := by
  have ht (i j : Fin 7) : A j i = A i j := congrFun (congrFun hs i) j
  have hupper : ∀ i j : Fin 7, i ≤ j → A i j = 0 := by
    have hprs (a : Fin 18) : A (pairs a).1 (pairs a).2 = 0 := by
      have := hc a
      simp only [coeffA] at this
      split_ifs at this
      · exact this
      · simpa using this
    have cov : ∀ i j : Fin 7, i ≤ j → (∃ l, piv l = (i, j)) ∨ ∃ a, pairs a = (i, j) := by
      decide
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
    (hli : LinearIndependent ℂ (fun a : Fin 18 => x (pairs a).1 * x (pairs a).2))
    (E : Matrix (Fin 7) (Fin 7) ℂ) (hs : Eᵀ = E) (he : quadL E x = 0) :
    E = ∑ k, (E (piv k).1 (piv k).2 / pv k) • QC k := by
  set A := E - ∑ k, (E (piv k).1 (piv k).2 / pv k) • QC k
  have hsA : Aᵀ = A := by
    simp only [A, transpose_sub, transpose_sum, transpose_smul, QC_symm, hs]
  have hpA (l : Fin 10) : A (piv l).1 (piv l).2 = 0 := by
    have e (c : Fin 10) : E (piv c).1 (piv c).2 / pv c * ((QZ c (piv l).1 (piv l).2 : ℤ) : ℂ) =
        if c = l then E (piv l).1 (piv l).2 else 0 := by
      rw [QZ_piv c l]
      split_ifs with h
      · subst h; field_simp [pv_ne c]
      · simp
    simp only [A, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, QC,
      Matrix.map_apply, e, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have hq : quadL A x = 0 := by
    have : quadL A x = quadL E x - ∑ k, (E (piv k).1 (piv k).2 / pv k) • quadL (QC k) x := by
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

/-- Elements of `Q` vanish on the coordinates and are symmetric. -/
theorem mem_Q_props {x : Fin 7 → L} (hQ : ∀ k, quadL (QC k) x = 0) {E : Matrix (Fin 7) (Fin 7) ℂ}
    (hE : E ∈ Q) : quadL E x = 0 ∧ Eᵀ = E := by
  induction hE using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact ⟨hQ k, QC_symm k⟩
  | zero => exact ⟨by simp [quadL], by simp⟩
  | add y z _ _ hy hz => exact ⟨by rw [quadL_add, hy.1, hz.1, add_zero], by
      rw [transpose_add, hy.2, hz.2]⟩
  | smul c y _ hy => exact ⟨by rw [quadL_smul, hy.1, smul_zero], by rw [transpose_smul, hy.2]⟩

/-- **The canonical action transports `Q`.** -/
theorem pres_of_act {x : Fin 7 → L} (hQ : ∀ k, quadL (QC k) x = 0)
    (hli : LinearIndependent ℂ (fun a : Fin 18 => x (pairs a).1 * x (pairs a).2))
    (σ : L ≃ₐ[ℂ] L) (A : Matrix (Fin 7) (Fin 7) ℂ) (k : L)
    (hact : ∀ i, (∑ j, A i j • x j) = k * σ (x i)) : Pres Q A := by
  intro E hE
  obtain ⟨hE0, hEs⟩ := mem_Q_props hQ hE
  have hsym : (Aᵀ * E * A)ᵀ = Aᵀ * E * A := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hEs, Matrix.mul_assoc]
  have hzero : quadL (Aᵀ * E * A) x = 0 := by
    rw [quadL_congr]
    simp_rw [hact]
    rw [quadL_action, hE0, map_zero, mul_zero]
  rw [quad_complete x hQ hli _ hsym hzero]
  exact Submodule.sum_mem _ fun k _ => Q.smul_mem _ (QC_mem_Q k)

/-- **Faithfulness.** Two automorphisms with proportional matrices agree. -/
theorem faithful (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 12) (x : Fin 7 → L) (hm : ∀ i, x i ∈ riemannRochSpace D)
    (h0 : x 0 = 1)
    (hli : LinearIndependent ℂ (fun a : Fin 18 => x (pairs a).1 * x (pairs a).2))
    {σ τ : L ≃ₐ[ℂ] L} {A B : Matrix (Fin 7) (Fin 7) ℂ} {kσ kτ : L} (hkτ : kτ ≠ 0)
    (hσ : ∀ i, (∑ j, A i j • x j) = kσ * σ (x i)) (hτ : ∀ i, (∑ j, B i j • x j) = kτ * τ (x i))
    {u : ℂ} (hu : u ≠ 0) (hAB : A = u • B) : σ = τ := by
  set c := algebraMap ℂ L u * kτ
  have hc : c ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr hu) hkτ
  have he (i : Fin 7) : kσ * σ (x i) = c * τ (x i) := by
    rw [← hσ, hAB]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hτ]
    rw [Algebra.smul_def, ← mul_assoc]
  have hs : kσ = c := by simpa only [h0, map_one, mul_one] using he 0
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

/-- Two square roots of one with the same truth value of `· = 1` agree. -/
theorem eq_of_sq_one {e f : ℂ} (he : e ^ 2 = 1) (hf : f ^ 2 = 1)
    (h : decide (e = 1) = decide (f = 1)) : e = f := by
  rcases mul_self_eq_one_iff.mp (show e * e = 1 by rw [← sq]; exact he) with h1 | h1 <;>
    rcases mul_self_eq_one_iff.mp (show f * f = 1 by rw [← sq]; exact hf) with h2 | h2
  · rw [h1, h2]
  · subst h1 h2; norm_num at h
  · subst h1 h2; norm_num at h
  · rw [h1, h2]

/-- **At most forty-eight automorphisms.** -/
theorem card_le (hL : IsFunctionField ℂ L) (hex : IsIntegrallyClosedIn ℂ L) (hg : genus ℂ L = 7)
    {D : Divisor ℂ L} (hD0 : 0 ≤ D) (hD : Divisor.degree D = 12)
    (r : Fin 7 → L) (hr : ∀ i, r i ∈ riemannRochSpace D) (hli : LinearIndependent ℂ r)
    (hprod : LinearIndependent ℂ (fun a : Fin 18 => r (pairs a).1 * r (pairs a).2))
    (hQ : ∀ k, quadL (QC k) r = 0) (h0 : r 0 = 1) : Nat.card (L ≃ₐ[ℂ] L) ≤ 48 := by
  choose A k hdet hk hact using fun σ : L ≃ₐ[ℂ] L =>
    Row30.canonical_action_of_card_eq_genus hL hex (by simp [hg]) D (by rw [hD, hg]; norm_num)
      r hr hli σ
  have hP (σ : L ≃ₐ[ℂ] L) : Pres Q (A σ) := pres_of_act hQ hprod σ (A σ) (k σ) (hact σ)
  choose π hsupp hgood haff using fun σ => classify80 (hP σ) (hdet σ)
  let Φ : (L ≃ₐ[ℂ] L) → goodSet := fun σ => ⟨(π σ 0, π σ 1, π σ 3), hgood σ⟩
  let β : (L ≃ₐ[ℂ] L) → (L ≃ₐ[ℂ] L) := fun σ => Function.invFun Φ (Φ σ)
  have hβ (σ : L ≃ₐ[ℂ] L) : Φ (β σ) = Φ σ := Function.invFun_eq ⟨σ, rfl⟩
  have hπβ (σ : L ≃ₐ[ℂ] L) : π (β σ) = π σ :=
    eq_of_triple (haff _) (haff _) (congrArg Subtype.val (hβ σ))
  choose ν hν hAν he1 he3 hχ using fun σ =>
    kernel80 (hP σ) (hP (β σ)) (hdet (β σ)) (hsupp σ) ((hπβ σ).symm ▸ hsupp (β σ))
  let Ψ : (L ≃ₐ[ℂ] L) → goodSet × Bool × Bool := fun σ =>
    (Φ σ, decide (ν σ 1 / ν σ 0 = 1), decide (ν σ 3 / ν σ 0 = 1))
  have hinj : Function.Injective Ψ := by
    intro σ τ h
    simp only [Ψ, Prod.mk.injEq] at h
    obtain ⟨hΦ, h1, h3⟩ := h
    have hb : β σ = β τ := by simp only [β, hΦ]
    have e1 := eq_of_sq_one (he1 σ) (he1 τ) h1
    have e3 := eq_of_sq_one (he3 σ) (he3 τ) h3
    set u := ν σ 0 / ν τ 0 with hu_def
    have hu : u ≠ 0 := div_ne_zero (hν σ 0) (hν τ 0)
    have hνu : ν σ = u • ν τ := by
      rw [hχ σ, hχ τ, e1, e3, smul_smul, hu_def, div_mul_cancel₀ _ (hν τ 0)]
    have hA : A σ = u • A τ := by
      rw [hAν σ, hAν τ, hb, hνu, diagonal_smul, Matrix.mul_smul]
    exact faithful hL hD0 hD r hr h0 hprod (hk τ) (hact σ) (hact τ) hu hA
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ Nat.card (goodSet × Bool × Bool) :=
        Nat.card_le_card_of_injective Ψ hinj
    _ = 48 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
        goodSet_card, Fintype.card_bool]

end field

end Paper60.OpusBases.X80

#print axioms Paper60.OpusBases.X80.card_le
