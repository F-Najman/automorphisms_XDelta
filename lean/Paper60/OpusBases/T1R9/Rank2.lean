import Paper60.OpusBases.T1R9.Skew
import Paper60.OpusBases.T1R9.KChecks
import Paper60.OpusBases.T1R9.Rank2Cert

/-! # The five decomposable forms of the annihilator

`N` is the space of skew forms `ω` with `Σ_{ab} AZ_i[a,b] ω_{ab} = 0` for all `i` (`InN`), the
annihilator of the linear span of `Ω`. It is spanned by the four matrices `NZ l`, with coordinates
`ω (pivN l)` (`N_span`, a linear certificate).

**Rank-two locus** (`rank2`): if the `4 × 4` Pfaffians of `Σ_l t_l NZ l` vanish, then `t` is a
multiple of one of the five points `ptC k` (the images of `ptK k ∈ ℤ[e]⁴`). If `t₁ = 0`, then
`t = 0` (`T1R9.zero_case`). Otherwise `t₀/t₁` is a root of `U = 5X⁵ + 21X⁴ + 8X³ − 59X² − 75X − 25`
(`T1R9.elimU`); the five values `ev(ptK k 0)/25` are distinct roots of `U`, so they are all of its
roots (`roots_U`), and `t₂`, `t₃` follow from `T1R9.elim2`, `T1R9.elim3`. -/

namespace Paper60.OpusBases.T1R9

open Matrix Finset Polynomial
open Paper60.OpusBases.X98 (sdot lin_cert')

/-- The basis of the annihilator over `ℂ`. -/
def NC (l : Fin 4) : Matrix (Fin 5) (Fin 5) ℂ := (NZ l).map (Int.cast : ℤ → ℂ)

/-- Membership in the annihilator `N`. -/
def InN (ω : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  (∀ a b, ω b a = -ω a b) ∧ ∀ i, ∑ a, ∑ b, (AZ i a b : ℂ) * ω a b = 0

/-- The equations of `N`: skew-symmetry and orthogonality to the `AZ i`. -/
def Mn (e : (Fin 5 × Fin 5) ⊕ Fin 6) (v : Fin 5 × Fin 5) : ℤ :=
  match e with
  | Sum.inl p => (if v = p then 1 else 0) + (if v = (p.2, p.1) then 1 else 0)
  | Sum.inr i => AZ i v.1 v.2

/-- The target `ω_{ab} − Σ_l ω(pivN l) NZ_l[a,b]`. -/
def tgN (a b : Fin 5) (v : Fin 5 × Fin 5) : ℤ :=
  (if v = (a, b) then 1 else 0) - ∑ l, (if v = pivN l then NZ l a b else 0)

theorem an_cert : ∀ (a b : Fin 5) (v : Fin 5 × Fin 5),
    sdot (lamN (cflat a b)).2 (fun e => Mn e v) = (lamN (cflat a b)).1 * tgN a b v := by
  decide +kernel

theorem an_ne : ∀ a b, (lamN (cflat a b)).1 ≠ 0 := by decide +kernel

/-- **The annihilator is spanned by the `NZ l`.** -/
theorem N_span (ω : Matrix (Fin 5) (Fin 5) ℂ) (h : InN ω) :
    ω = ∑ l, ω (pivN l).1 (pivN l).2 • NC l := by
  ext a b
  have hu : ∀ e, ∑ v : Fin 5 × Fin 5, (Mn e v : ℂ) * ω v.1 v.2 = 0 := by
    rintro (⟨c, d⟩ | i)
    · simp only [Mn, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul, ite_mul,
        one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h.1 c d]
      ring
    · simp only [Mn]
      rw [Fintype.sum_prod_type]
      exact h.2 i
  have hc := lin_cert' Mn (lamN (cflat a b)).2 (fun v => (lamN (cflat a b)).1 * tgN a b v)
    (an_cert a b) (fun v => ω v.1 v.2) hu
  have hD : ((lamN (cflat a b)).1 : ℂ) ≠ 0 := by exact_mod_cast an_ne a b
  simp only [Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hc
  have hs := (mul_eq_zero.mp hc).resolve_left hD
  simp only [tgN, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_sum, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul] at hs
  rw [Finset.sum_comm] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, NC, Matrix.map_apply, smul_eq_mul]
  simp only [Fin.sum_univ_four] at hs ⊢
  linear_combination hs

theorem Pf_NC (t : Fin 4 → ℂ) (j : Fin 5) : Pf j (∑ l, t l • NC l) = pq t j := by
  simp only [Pf, pf4, NC, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fin.sum_univ_four]
  fin_cases j <;> simp [pq, NZ] <;> ring

/-! ### The roots of `U` -/

/-- The five points over `ℂ`. -/
noncomputable def ptC (k : Fin 5) : Fin 4 → ℂ := fun l => ev (ptK k l)

theorem ev_khorner (cs : List ℤ) (a : K5) :
    ev (khorner cs a) = cs.foldr (fun (c : ℤ) (acc : ℂ) => (c : ℂ) + ev a * acc) 0 := by
  induction cs with
  | nil => simp [khorner, ev_zero]
  | cons c cs ih => simp only [khorner, List.foldr_cons, ev_add, ev_kofInt, ev_mul, ih]

/-- `U` as a polynomial. -/
noncomputable def polyU : ℂ[X] :=
  C 5 * X ^ 5 + C 21 * X ^ 4 + C 8 * X ^ 3 - C 59 * X ^ 2 - C 75 * X - C 25

theorem polyU_natDegree : polyU.natDegree = 5 := by
  unfold polyU
  compute_degree!

theorem polyU_ne : polyU ≠ 0 := by
  intro h
  have := polyU_natDegree
  rw [h, natDegree_zero] at this
  exact absurd this (by norm_num)

theorem polyU_eval (w : ℂ) :
    polyU.eval w = 5 * w ^ 5 + 21 * w ^ 4 + 8 * w ^ 3 - 59 * w ^ 2 - 75 * w - 25 := by
  simp [polyU]

theorem U_root (k : Fin 5) : polyU.IsRoot (ev (ptK k 0) / 25) := by
  have h := congrArg ev (ptK_root k)
  rw [ev_khorner, ev_zero] at h
  simp only [List.foldr_cons, List.foldr_nil] at h
  rw [IsRoot, polyU_eval]
  push_cast at h
  linear_combination h / 25 ^ 5

theorem ev_root_ne (i j : Fin 5) (h : i ≠ j) : ev (ptK i 0) / 25 ≠ ev (ptK j 0) / 25 := by
  intro e
  have hne := ev_ne_zero _ (root_inv i j h).2 (root_inv i j h).1
  rw [ev_sub] at hne
  apply hne
  linear_combination 25 * e

/-- **The roots of `U` are the five values `ev(ptK k 0)/25`.** -/
theorem roots_U (w : ℂ) (hw : 5 * w ^ 5 + 21 * w ^ 4 + 8 * w ^ 3 - 59 * w ^ 2 - 75 * w - 25 = 0) :
    ∃ k, w = ev (ptK k 0) / 25 := by
  classical
  by_contra hno'
  have hno : ∀ k, w ≠ ev (ptK k 0) / 25 := fun k e => hno' ⟨k, e⟩
  set r : Fin 5 → ℂ := fun k => ev (ptK k 0) / 25
  have hr : Function.Injective r := by
    intro i j e
    by_contra h
    exact ev_root_ne i j h e
  have hS : (insert w (Finset.univ.image r)).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hr, Finset.card_univ,
      Fintype.card_fin]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k e => hno k e.symm
  have hsub : insert w (Finset.univ.image r) ⊆ polyU.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots polyU_ne]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [IsRoot, polyU_eval]; exact hw
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
      exact U_root k
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le polyU.roots
  have h3 := card_roots' polyU
  rw [polyU_natDegree] at h3
  omega

/-! ### The rank-two locus -/

theorem ptC_one (k : Fin 5) : ptC k 1 = 25 := by
  simp [ptC, ptK_one, ev_kofInt]

/-- **The rank-two forms of `N` are multiples of the five `ω_k`.** -/
theorem rank2 (t : Fin 4 → ℂ) (h : ∀ j, Pf j (∑ l, t l • NC l) = 0) :
    ∃ k : Fin 5, ∃ c : ℂ, t = c • ptC k := by
  simp only [Pf_NC] at h
  by_cases ht1 : t 1 = 0
  · exact ⟨0, 0, by rw [zero_case t (h 0) (h 1) (h 2) (h 3) (h 4) ht1, zero_smul]⟩
  set w := t 0 / t 1 with hw_def
  have ht0 : t 0 = w * t 1 := by rw [hw_def, div_mul_cancel₀ _ ht1]
  have hU := elimU t (h 0) (h 1) (h 2) (h 3) (h 4)
  have hpow : t 1 ^ 5 ≠ 0 := pow_ne_zero 5 ht1
  have hw : 5 * w ^ 5 + 21 * w ^ 4 + 8 * w ^ 3 - 59 * w ^ 2 - 75 * w - 25 = 0 := by
    rw [ht0] at hU
    have : t 1 ^ 5 * (5 * w ^ 5 + 21 * w ^ 4 + 8 * w ^ 3 - 59 * w ^ 2 - 75 * w - 25) = 0 := by
      linear_combination hU
    exact (mul_eq_zero.mp this).resolve_left hpow
  obtain ⟨k, hk⟩ := roots_U w hw
  set A := ev (ptK k 0)
  refine ⟨k, t 1 / 25, ?_⟩
  have h3 : t 1 ^ 3 ≠ 0 := pow_ne_zero 3 ht1
  funext l
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases l
  · show t 0 = t 1 / 25 * ptC k 0
    rw [ht0, hk]
    simp only [ptC, A]
    ring
  · show t 1 = t 1 / 25 * ptC k 1
    rw [ptC_one]
    ring
  · show t 2 = t 1 / 25 * ptC k 2
    have KB := congrArg ev (ptK_two k)
    rw [ev_zsmul, ev_neg, ev_khorner] at KB
    simp only [List.foldr_cons, List.foldr_nil] at KB
    push_cast at KB
    have E2 := elim2 t (h 0) (h 1) (h 2) (h 3) (h 4)
    rw [ht0, hk] at E2
    have : t 1 ^ 3 * (5 * t 2 - t 1 * ev (ptK k 2) / 5) = 0 := by
      linear_combination E2 - t 1 ^ 4 / 25 ^ 4 * KB
    have := (mul_eq_zero.mp this).resolve_left h3
    simp only [ptC]
    linear_combination this / 5
  · show t 3 = t 1 / 25 * ptC k 3
    have KC := congrArg ev (ptK_three k)
    rw [ev_zsmul, ev_khorner] at KC
    simp only [List.foldr_cons, List.foldr_nil] at KC
    push_cast at KC
    have E3 := elim3 t (h 0) (h 1) (h 2) (h 3) (h 4)
    rw [ht0, hk] at E3
    have : t 1 ^ 3 * (5 * t 3 - t 1 * ev (ptK k 3) / 5) = 0 := by
      linear_combination E3 - t 1 ^ 4 / 25 ^ 4 * KC
    have := (mul_eq_zero.mp this).resolve_left h3
    simp only [ptC]
    linear_combination this / 5

end Paper60.OpusBases.T1R9
