import Paper60.OpusBases.X45.Homology
import Paper60.Row30.Canonical
import Paper60.Level63CanonicalFieldGeneration

/-! # At most 36 automorphisms on the plane quartic `F = 0`

Let `L` be a function field of genus three over `ℂ` with three independent functions `r` in
`L(D)`, `D ≥ 0`, `deg D = 4` (a basis of a canonical system), such that the six quadratic monomials
are independent, the fourteen quartic monomials other than `r₂⁴` are independent,
`F(r₀, r₁, r₂) = 0` for `F = x⁴ − 21x²y² + 9y⁴ + 7x²z² + 3y²z² + z⁴`, and `r₀ + r₂ = 2`.

* `preserves_of_act`: an automorphism `σ` acts on `r` projectively by a matrix `A`
  (`Row30.canonical_action_of_card_eq_genus`); then `F ∘ A` vanishes on `r`, and the only quartic
  forms vanishing on `r` are the multiples of `F`. So `F ∘ A = λF`.
* `adjoin_ratios_eq_top`: `ℂ(r₀/r₂, r₁/r₂) = L`.
* `card_le`: `#Aut(L) ≤ 36`. The third column of `A⁻¹` is one of the nine centres of
  `Homology.exists_centre`, and two automorphisms with the same centre differ on `r₀/r₂` and
  `r₁/r₂` by signs only (`diag_of_same_centre`); so `#Aut ≤ 9 · 4`. -/

namespace Paper60.OpusBases.X45

open TauCeti Matrix

noncomputable section

section Coefficients

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin 3) (Fin 3) R)

theorem cf0_map : cf0 (A.map f) = f (cf0 A) := by
  simp only [cf0, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf1_map : cf1 (A.map f) = f (cf1 A) := by
  simp only [cf1, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf2_map : cf2 (A.map f) = f (cf2 A) := by
  simp only [cf2, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf3_map : cf3 (A.map f) = f (cf3 A) := by
  simp only [cf3, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf4_map : cf4 (A.map f) = f (cf4 A) := by
  simp only [cf4, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf5_map : cf5 (A.map f) = f (cf5 A) := by
  simp only [cf5, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf6_map : cf6 (A.map f) = f (cf6 A) := by
  simp only [cf6, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf7_map : cf7 (A.map f) = f (cf7 A) := by
  simp only [cf7, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf8_map : cf8 (A.map f) = f (cf8 A) := by
  simp only [cf8, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf9_map : cf9 (A.map f) = f (cf9 A) := by
  simp only [cf9, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf10_map : cf10 (A.map f) = f (cf10 A) := by
  simp only [cf10, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf11_map : cf11 (A.map f) = f (cf11 A) := by
  simp only [cf11, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf12_map : cf12 (A.map f) = f (cf12 A) := by
  simp only [cf12, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf13_map : cf13 (A.map f) = f (cf13 A) := by
  simp only [cf13, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]
theorem cf14_map : cf14 (A.map f) = f (cf14 A) := by
  simp only [cf14, Matrix.map_apply, map_add, map_sub, map_mul, map_pow, map_ofNat]

end Coefficients

variable {L : Type*} [Field L] [Algebra ℂ L]

local notation "ι" => algebraMap ℂ L

/-- The fourteen quartic monomials other than `r₂⁴`, in lexicographic order. -/
def quartics (r : Fin 3 → L) : Fin 14 → L :=
  ![r 0 ^ 4, r 0 ^ 3 * r 1, r 0 ^ 3 * r 2, r 0 ^ 2 * r 1 ^ 2, r 0 ^ 2 * r 1 * r 2,
    r 0 ^ 2 * r 2 ^ 2, r 0 * r 1 ^ 3, r 0 * r 1 ^ 2 * r 2, r 0 * r 1 * r 2 ^ 2, r 0 * r 2 ^ 3,
    r 1 ^ 4, r 1 ^ 3 * r 2, r 1 ^ 2 * r 2 ^ 2, r 1 * r 2 ^ 3]

set_option maxHeartbeats 2000000 in
/-- **Quartic completeness.** A matrix through which an automorphism acts on the coordinates maps
the quartic to a multiple of itself. -/
theorem preserves_of_act {r : Fin 3 → L} (hq : LinearIndependent ℂ (quartics r))
    (hF : Fq (r 0) (r 1) (r 2) = 0) {A : Matrix (Fin 3) (Fin 3) ℂ} {k : L} {σ : L ≃ₐ[ℂ] L}
    (hact : ∀ i, ∑ j, A i j • r j = k * σ (r i)) : Preserves A := by
  have hσ : Fq (σ (r 0)) (σ (r 1)) (σ (r 2)) = 0 := by
    have := congrArg σ hF
    simp only [Fq, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at this
    simp only [Fq]
    exact this
  have hk : Fq (k * σ (r 0)) (k * σ (r 1)) (k * σ (r 2)) = 0 := by
    have e : Fq (k * σ (r 0)) (k * σ (r 1)) (k * σ (r 2)) =
        k ^ 4 * Fq (σ (r 0)) (σ (r 1)) (σ (r 2)) := by
      simp only [Fq]
      ring
    rw [e, hσ, mul_zero]
  have hrow (i : Fin 3) : k * σ (r i) = ι (A i 0) * r 0 + ι (A i 1) * r 1 + ι (A i 2) * r 2 := by
    rw [← hact i, Fin.sum_univ_three]
    simp only [Algebra.smul_def]
  rw [hrow 0, hrow 1, hrow 2] at hk
  have hexp := Fq_expand (A.map ι) (r 0) (r 1) (r 2)
  simp only [Matrix.map_apply] at hexp
  rw [hk] at hexp
  simp only [cf0_map, cf1_map, cf2_map, cf3_map, cf4_map, cf5_map, cf6_map, cf7_map, cf8_map,
    cf9_map, cf10_map, cf11_map, cf12_map, cf13_map, cf14_map] at hexp
  simp only [Fq] at hF
  have hg := Fintype.linearIndependent_iff.mp hq
    ![cf0 A - cf14 A, cf1 A, cf2 A, cf3 A + 21 * cf14 A, cf4 A, cf5 A - 7 * cf14 A, cf6 A,
      cf7 A, cf8 A, cf9 A, cf10 A - 9 * cf14 A, cf11 A, cf12 A - 3 * cf14 A, cf13 A] (by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, quartics, Matrix.cons_val_succ,
      Matrix.cons_val_zero, Algebra.smul_def, map_sub, map_add, map_mul, map_ofNat]
    linear_combination -hexp - ι (cf14 A) * hF)
  have e0 : cf0 A - cf14 A = 0 := by simpa using hg 0
  have e1 : cf1 A = 0 := by simpa using hg 1
  have e2 : cf2 A = 0 := by simpa using hg 2
  have e3 : cf3 A + 21 * cf14 A = 0 := by simpa using hg 3
  have e4 : cf4 A = 0 := by simpa using hg 4
  have e5 : cf5 A - 7 * cf14 A = 0 := by simpa using hg 5
  have e6 : cf6 A = 0 := by simpa using hg 6
  have e7 : cf7 A = 0 := by simpa using hg 7
  have e8 : cf8 A = 0 := by simpa using hg 8
  have e9 : cf9 A = 0 := by simpa using hg 9
  have e10 : cf10 A - 9 * cf14 A = 0 := by simpa using hg 10
  have e11 : cf11 A = 0 := by simpa using hg 11
  have e12 : cf12 A - 3 * cf14 A = 0 := by simpa using hg 12
  have e13 : cf13 A = 0 := by simpa using hg 13
  refine ⟨cf14 A, fun x => ?_⟩
  rw [Fv, Fv, mulVec_three, mulVec_three, mulVec_three, Fq_expand]
  simp only [Fq]
  linear_combination e0 * x 0 ^ 4 + e1 * (x 0 ^ 3 * x 1) + e2 * (x 0 ^ 3 * x 2) +
    e3 * (x 0 ^ 2 * x 1 ^ 2) + e4 * (x 0 ^ 2 * x 1 * x 2) + e5 * (x 0 ^ 2 * x 2 ^ 2) +
    e6 * (x 0 * x 1 ^ 3) + e7 * (x 0 * x 1 ^ 2 * x 2) + e8 * (x 0 * x 1 * x 2 ^ 2) +
    e9 * (x 0 * x 2 ^ 3) + e10 * x 1 ^ 4 + e11 * (x 1 ^ 3 * x 2) + e12 * (x 1 ^ 2 * x 2 ^ 2) +
    e13 * (x 1 * x 2 ^ 3)

/-- Automorphisms agreeing on generators are equal. -/
theorem algEquiv_eq_of_adjoin {s : Set L} (hs : IntermediateField.adjoin ℂ s = ⊤)
    (σ τ : L ≃ₐ[ℂ] L) (h : ∀ x ∈ s, σ x = τ x) : σ = τ := by
  have he := IntermediateField.adjoin_algHom_ext ℂ
    (φ₁ := (σ : L →ₐ[ℂ] L).comp (IntermediateField.adjoin ℂ s).val)
    (φ₂ := (τ : L →ₐ[ℂ] L).comp (IntermediateField.adjoin ℂ s).val) (fun x hx ↦ h x hx)
  ext y
  have hy : y ∈ IntermediateField.adjoin ℂ s := hs ▸ IntermediateField.mem_top
  exact congrArg (fun φ : IntermediateField.adjoin ℂ s →ₐ[ℂ] L ↦ φ ⟨y, hy⟩) he

/-- The two affine coordinates generate the function field. -/
theorem adjoin_ratios_eq_top (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 4) {r : Fin 3 → L} (hr : ∀ i, r i ∈ riemannRochSpace D)
    (pairs : Fin 6 → Fin 3 × Fin 3)
    (hprod : LinearIndependent ℂ (fun a : Fin 6 ↦ r (pairs a).1 * r (pairs a).2))
    (h2 : r 2 ≠ 0) (hconst : r 0 + r 2 = 2) :
    IntermediateField.adjoin ℂ ({r 0 / r 2, r 1 / r 2} : Set L) = ⊤ := by
  set K := IntermediateField.adjoin ℂ ({r 0 / r 2, r 1 / r 2} : Set L) with hKdef
  have hu : r 0 / r 2 ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have hv : r 1 / r 2 ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have e : (r 0 / r 2 + 1) * r 2 = 2 := by
    rw [add_mul, div_mul_cancel₀ _ h2, one_mul, hconst]
  have h2L : (2 : L) ≠ 0 := by
    have := (map_ne_zero (algebraMap ℂ L)).mpr (two_ne_zero : (2 : ℂ) ≠ 0)
    rwa [map_ofNat] at this
  have hne : r 0 / r 2 + 1 ≠ 0 := by
    intro h
    rw [h, zero_mul] at e
    exact h2L e.symm
  have h2K : r 2 ∈ K := by
    have h1 : r 2 = (1 + 1) / (r 0 / r 2 + 1) := by
      rw [eq_div_iff hne, mul_comm, e]
      norm_num
    rw [h1]
    exact div_mem (add_mem (one_mem K) (one_mem K)) (add_mem hu (one_mem K))
  have hK : ∀ i, r i ∈ K := by
    intro i
    fin_cases i
    · have h1 : r 0 = r 0 / r 2 * r 2 := (div_mul_cancel₀ _ h2).symm
      show r 0 ∈ K
      rw [h1]
      exact mul_mem hu h2K
    · have h1 : r 1 = r 1 / r 2 * r 2 := (div_mul_cancel₀ _ h2).symm
      show r 1 ∈ K
      rw [h1]
      exact mul_mem hv h2K
    · exact h2K
  apply intermediateField_eq_top_of_independent_sections hL _ hprod (by simp)
    (add_nonneg hD0 hD0)
    (fun j => mul_mem_riemannRochSpace_add (hr (pairs j).1) (hr (pairs j).2))
  · norm_num [Divisor.degree_add, hD]
  · exact fun j => mul_mem (hK _) (hK _)

set_option maxHeartbeats 2000000 in
/-- **At most 36 automorphisms on the plane quartic model.** -/
theorem card_le (hL : IsFunctionField ℂ L) (hex : IsIntegrallyClosedIn ℂ L)
    (hg : genus ℂ L = 3) {D : Divisor ℂ L} (hD0 : 0 ≤ D) (hD : Divisor.degree D = 4)
    (r : Fin 3 → L) (hr : ∀ i, r i ∈ riemannRochSpace D) (hli : LinearIndependent ℂ r)
    (pairs : Fin 6 → Fin 3 × Fin 3)
    (hprod : LinearIndependent ℂ (fun a : Fin 6 ↦ r (pairs a).1 * r (pairs a).2))
    (hq : LinearIndependent ℂ (quartics r)) (hF : Fq (r 0) (r 1) (r 2) = 0)
    (hconst : r 0 + r 2 = 2) : Nat.card (L ≃ₐ[ℂ] L) ≤ 36 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = -3 := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have h2 : r 2 ≠ 0 := hli.ne_zero 2
  have htop := adjoin_ratios_eq_top hL hD0 hD hr pairs hprod h2 hconst
  have hact (σ : L ≃ₐ[ℂ] L) := Row30.canonical_action_of_card_eq_genus hL hex
    (by simp [hg]) D (by rw [hD, hg]; norm_num) r hr hli σ
  choose A k hdet hk hA using hact
  have hpres (σ : L ≃ₐ[ℂ] L) : Preserves (A σ) := preserves_of_act hq hF (hA σ)
  have hdinv (σ : L ≃ₐ[ℂ] L) : (A σ)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (hdet σ)
  have hcen (σ : L ≃ₐ[ℂ] L) := exists_centre hs ((hpres σ).inv (hdet σ)) (hdinv σ)
  choose T t hT using hcen
  let rep : Fin 9 → (L ≃ₐ[ℂ] L) := fun i => if h : ∃ τ, T τ = i then h.choose else 1
  have hrep (σ : L ≃ₐ[ℂ] L) : T (rep (T σ)) = T σ := by
    have h : ∃ τ, T τ = T σ := ⟨σ, rfl⟩
    simp only [rep]
    split_ifs
    exact h.choose_spec
  -- two automorphisms with the same centre agree on the affine coordinates up to signs
  have key (σ : L ≃ₐ[ℂ] L) (i : Fin 3) (hi : i ≠ 2) :
      σ (r i / r 2) = rep (T σ) (r i / r 2) ∨ σ (r i / r 2) = -rep (T σ) (r i / r 2) := by
    set τ := rep (T σ) with hτ
    obtain ⟨c, hc2, hc0, hc1, hAB⟩ := diag_of_same_centre (hpres σ) (hpres τ) (hdet σ) (hdet τ)
      (hT σ) (hrep σ ▸ hT τ)
    have hrow (j : Fin 3) : k σ * σ (r j) = ι (c j) * (k τ * τ (r j)) := by
      rw [← hA σ j, ← hA τ j, hAB, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.diagonal_mul, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    have hci : c i ^ 2 = c 2 ^ 2 := by
      fin_cases i
      · exact hc0
      · exact hc1
      · exact absurd rfl hi
    have hb : σ (r 2) ≠ 0 := (map_ne_zero σ).mpr h2
    have hb' : τ (r 2) ≠ 0 := (map_ne_zero τ).mpr h2
    have hι : ι (c 2) ≠ 0 := (map_ne_zero ι).mpr hc2
    have hne : k σ * (ι (c 2) * k τ) ≠ 0 := mul_ne_zero (hk σ) (mul_ne_zero hι (hk τ))
    have Ei := hrow i
    have E2 := hrow 2
    rw [map_div₀, map_div₀]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hci with e | e
    · left
      rw [e] at Ei
      rw [div_eq_div_iff hb hb']
      have : k σ * (ι (c 2) * k τ) * (σ (r i) * τ (r 2) - τ (r i) * σ (r 2)) = 0 := by
        linear_combination (ι (c 2) * k τ * τ (r 2)) * Ei - (ι (c 2) * k τ * τ (r i)) * E2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
    · right
      rw [e, map_neg] at Ei
      rw [← neg_div, div_eq_div_iff hb hb']
      have : k σ * (ι (c 2) * k τ) * (σ (r i) * τ (r 2) - -τ (r i) * σ (r 2)) = 0 := by
        linear_combination (ι (c 2) * k τ * τ (r 2)) * Ei + (ι (c 2) * k τ * τ (r i)) * E2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
  let Φ : (L ≃ₐ[ℂ] L) → Fin 9 × Bool × Bool := fun σ =>
    (T σ, decide (σ (r 0 / r 2) = rep (T σ) (r 0 / r 2)),
      decide (σ (r 1 / r 2) = rep (T σ) (r 1 / r 2)))
  have hinj : Function.Injective Φ := by
    intro σ σ' h
    simp only [Φ, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨hTT, h0, h1⟩ := h
    have agree (i : Fin 3) (hi : i ≠ 2)
        (hd : σ (r i / r 2) = rep (T σ) (r i / r 2) ↔ σ' (r i / r 2) = rep (T σ') (r i / r 2)) :
        σ (r i / r 2) = σ' (r i / r 2) := by
      have a := key σ i hi
      have a' := key σ' i hi
      rw [← hTT] at a' hd
      by_cases hc : σ (r i / r 2) = rep (T σ) (r i / r 2)
      · rw [hc, hd.mp hc]
      · rw [a.resolve_left hc, a'.resolve_left (fun h => hc (hd.mpr h))]
    refine algEquiv_eq_of_adjoin htop σ σ' ?_
    rintro x (rfl | rfl)
    · exact agree 0 (by decide) h0
    · exact agree 1 (by decide) h1
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ Nat.card (Fin 9 × Bool × Bool) :=
        Nat.card_le_card_of_injective Φ hinj
    _ = 36 := by simp [Nat.card_eq_fintype_card]

end

end Paper60.OpusBases.X45
