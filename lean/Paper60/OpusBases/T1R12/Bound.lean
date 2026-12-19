import Paper60.OpusBases.T1R12.Curve
import Paper60.OpusBases.T1R12.RankData
import Paper60.OpusBases.X100.Bound

/-! # At most thirty-six automorphisms on the canonical model of `X_Δ(36)`

Let `L` be a function field of genus seven with canonical coordinates `r₀, …, r₆` (independent, in
`L(D)`, `D ≥ 0`, `deg D = 12`) satisfying the ten quadrics `QC k` of `T1R12.Curve`, with the
eighteen products `pairs` independent and `r₀ = 1`.

* Every automorphism `σ` acts on the coordinates by an invertible `A`
  (`Row30.canonical_action_of_card_eq_genus`), and `A` transports the span `Q` of the quadrics
  (`pres_of_act`, using the completeness `quad_complete`: a symmetric `E` with `E(r) = 0` lies in
  `Q`; the pivots and the expansion are those of `X100`, since the curve quadric contains `z₁z₂`
  with coefficient one and no other pivot).
* `T1R12.classify12`: `A` is monomial with one of the twelve admissible permutations `goodSet`;
  `T1R12.kernel12`: two automorphisms with the same permutation have matrices differing by
  `diag(ν₀ χ(a))`, `a³ = 1`.
* `X100.faithful`: proportional matrices come from the same automorphism.

Hence `σ ↦ ((π 0, π 1, π 3), a)` is injective into `goodSet × {a : a³ = 1}` and
`#Aut(L) ≤ 12 · 3 = 36` (`card_le`). -/

namespace Paper60.OpusBases.T1R12

open Matrix Finset TauCeti Paper60.OpusBases.DP6
open Paper60.L21 (ω)
open Paper60.OpusBases.X100 (quadL quadL_add quadL_sub quadL_smul quadL_sum quadL_congr
  quadL_action quadL_expand coeffA_eq_zero piv faithful)

theorem pairs_eq : pairs = X100.pairs := rfl

theorem BZ_piv : ∀ (c : Fin 9) (l : Fin 10),
    BZ c (piv l).1 (piv l).2 = if c.castSucc = l then 1 else 0 := by decide

theorem C_piv (l : Fin 10) : C (piv l).1 (piv l).2 = if Fin.last 9 = l then 1 else 0 := by
  fin_cases l <;> simp [C, CAZ, CBZ, piv]

theorem QC_piv (c l : Fin 10) : QC c (piv l).1 (piv l).2 = if c = l then 1 else 0 := by
  by_cases hc : (c : ℕ) < 9
  · rw [QC_lt c hc, B, Matrix.map_apply, BZ_piv]
    have : (⟨c, hc⟩ : Fin 9).castSucc = c := Fin.ext rfl
    rw [this]
    split_ifs <;> simp
  · have : c = Fin.last 9 := Fin.ext (by have := c.isLt; simp at hc ⊢; omega)
    subst this
    rw [QC_last, C_piv]

section field

variable {L : Type*} [Field L] [Algebra ℂ L]

/-- **Completeness of the ten quadrics.** -/
theorem quad_complete (x : Fin 7 → L) (hQ : ∀ k, quadL (QC k) x = 0)
    (hli : LinearIndependent ℂ (fun a : Fin 18 => x (pairs a).1 * x (pairs a).2))
    (E : Matrix (Fin 7) (Fin 7) ℂ) (hs : Eᵀ = E) (he : quadL E x = 0) :
    E = ∑ k, E (piv k).1 (piv k).2 • QC k := by
  set A := E - ∑ k, E (piv k).1 (piv k).2 • QC k
  have hsA : Aᵀ = A := by
    simp only [A, transpose_sub, transpose_sum, transpose_smul, QC_symm, hs]
  have hpA (l : Fin 10) : A (piv l).1 (piv l).2 = 0 := by
    simp only [A, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, QC_piv,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have hq : quadL A x = 0 := by
    have : quadL A x = quadL E x - ∑ k, E (piv k).1 (piv k).2 • quadL (QC k) x := by
      simp only [A, quadL_sub, quadL_sum, quadL_smul]
    rw [this, he, Finset.sum_eq_zero fun k _ => by rw [hQ k, smul_zero], sub_zero]
  rw [quadL_expand A hsA hpA x] at hq
  have hc := Fintype.linearIndependent_iff.mp (pairs_eq ▸ hli) _ hq
  exact sub_eq_zero.mp (coeffA_eq_zero hsA hpA hc)

/-- Elements of `Q` vanish on the coordinates and are symmetric. -/
theorem mem_Q_props {x : Fin 7 → L} (hQ : ∀ k, quadL (QC k) x = 0)
    {E : Matrix (Fin 7) (Fin 7) ℂ} (hE : E ∈ Q) : quadL E x = 0 ∧ Eᵀ = E := by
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

/-- The cube roots of unity. -/
noncomputable abbrev R3 : Finset ℂ := Polynomial.nthRootsFinset 3 (1 : ℂ)

theorem R3_card : R3.card ≤ 3 :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 1)

/-- **At most thirty-six automorphisms.** -/
theorem card_le (hL : IsFunctionField ℂ L) (hex : IsIntegrallyClosedIn ℂ L) (hg : genus ℂ L = 7)
    {D : Divisor ℂ L} (hD0 : 0 ≤ D) (hD : Divisor.degree D = 12)
    (r : Fin 7 → L) (hr : ∀ i, r i ∈ riemannRochSpace D) (hli : LinearIndependent ℂ r)
    (hprod : LinearIndependent ℂ (fun a : Fin 18 => r (pairs a).1 * r (pairs a).2))
    (hQ : ∀ k, quadL (QC k) r = 0) (h0 : r 0 = 1) : Nat.card (L ≃ₐ[ℂ] L) ≤ 36 := by
  choose A k hdet hk hact using fun σ : L ≃ₐ[ℂ] L =>
    Row30.canonical_action_of_card_eq_genus hL hex (by simp [hg]) D (by rw [hD, hg]; norm_num)
      r hr hli σ
  have hP (σ : L ≃ₐ[ℂ] L) : Pres Q (A σ) := pres_of_act hQ hprod σ (A σ) (k σ) (hact σ)
  choose π hsupp hgood haff using fun σ => classify12 (hP σ) (hdet σ)
  let Φ : (L ≃ₐ[ℂ] L) → goodSet := fun σ => ⟨(π σ 0, π σ 1, π σ 3), hgood σ⟩
  let β : (L ≃ₐ[ℂ] L) → (L ≃ₐ[ℂ] L) := fun σ => Function.invFun Φ (Φ σ)
  have hβ (σ : L ≃ₐ[ℂ] L) : Φ (β σ) = Φ σ := Function.invFun_eq ⟨σ, rfl⟩
  have hπβ (σ : L ≃ₐ[ℂ] L) : π (β σ) = π σ :=
    eq_of_triple (haff _) (haff _) (congrArg Subtype.val (hβ σ))
  choose ν hν hAν he3 hχ using fun σ =>
    kernel12 (hP σ) (hP (β σ)) (hdet (β σ)) (hsupp σ) ((hπβ σ).symm ▸ hsupp (β σ))
  have hmem (σ : L ≃ₐ[ℂ] L) : ν σ 1 / ν σ 0 ∈ R3 :=
    (Polynomial.mem_nthRootsFinset (by norm_num) 1).mpr (he3 σ)
  let Ψ : (L ≃ₐ[ℂ] L) → goodSet × R3 := fun σ => (Φ σ, ⟨ν σ 1 / ν σ 0, hmem σ⟩)
  have hinj : Function.Injective Ψ := by
    intro σ τ h
    simp only [Ψ, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hΦ, h1⟩ := h
    have hb : β σ = β τ := by simp only [β, hΦ]
    set u := ν σ 0 / ν τ 0 with hu_def
    have hu : u ≠ 0 := div_ne_zero (hν σ 0) (hν τ 0)
    have hνu : ν σ = u • ν τ := by
      rw [hχ σ, hχ τ, h1, smul_smul, hu_def, div_mul_cancel₀ _ (hν τ 0)]
    have hA : A σ = u • A τ := by
      rw [hAν σ, hAν τ, hb, hνu, diagonal_smul, Matrix.mul_smul]
    exact faithful hL hD0 hD r hr h0 (pairs_eq ▸ hprod) (hk τ) (hact σ) (hact τ) hu hA
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ Nat.card (goodSet × R3) := Nat.card_le_card_of_injective Ψ hinj
    _ = 12 * R3.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
        goodSet_card]
    _ ≤ 36 := by have := R3_card; omega

end field

end Paper60.OpusBases.T1R12

#print axioms Paper60.OpusBases.T1R12.card_le
