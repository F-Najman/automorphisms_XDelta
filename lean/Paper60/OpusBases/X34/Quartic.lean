import Paper60.OpusBases.X34.Homology
import Paper60.Row30.Canonical
import Paper60.Level63CanonicalFieldGeneration

/-! # At most four automorphisms on the plane quartic `F = 0`

Let `L` be a function field of genus three over `ℂ` with three independent functions `r` in
`L(D)`, `D ≥ 0`, `deg D = 4` (a basis of a canonical system), such that the six quadratic monomials
are independent, the fourteen quartic monomials other than `r₂⁴` are independent,
`F(r₀, r₁, r₂) = 0` for the quartic `F = −x⁴ − 6x²y² + 8y⁴ − 8x²z² + 6y²z² + z⁴` of
`X34.QuarticCert`, and `r₀ = 1`.

* `preserves_of_act`: an automorphism `σ` acts on `r` projectively by a matrix `A`
  (`Row30.canonical_action_of_card_eq_genus`); then `F ∘ A` vanishes on `r`, and the only quartic
  forms vanishing on `r` are the multiples of `F`. So `F ∘ A = λF`.
* `adjoin_eq_top`: `ℂ(r₁, r₂) = L`, since `r₀ = 1`.
* `card_le`: `#Aut(L) ≤ 4`. By `diag_of_preserves`, `A = diag(a, b, c)` with `b, c = ±a`; so `σ`
  maps `r₁` to `±r₁` and `r₂` to `±r₂`, and `σ` is determined by the two signs. -/

namespace Paper60.OpusBases.X34

open TauCeti Matrix

noncomputable section

section Coefficients

set_option linter.unusedSimpArgs false

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin 3) (Fin 3) R)

theorem cf0_map : cf0 (A.map f) = f (cf0 A) := by
  simp only [cf0, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf1_map : cf1 (A.map f) = f (cf1 A) := by
  simp only [cf1, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf2_map : cf2 (A.map f) = f (cf2 A) := by
  simp only [cf2, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf3_map : cf3 (A.map f) = f (cf3 A) := by
  simp only [cf3, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf4_map : cf4 (A.map f) = f (cf4 A) := by
  simp only [cf4, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf5_map : cf5 (A.map f) = f (cf5 A) := by
  simp only [cf5, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf6_map : cf6 (A.map f) = f (cf6 A) := by
  simp only [cf6, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf7_map : cf7 (A.map f) = f (cf7 A) := by
  simp only [cf7, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf8_map : cf8 (A.map f) = f (cf8 A) := by
  simp only [cf8, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf9_map : cf9 (A.map f) = f (cf9 A) := by
  simp only [cf9, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf10_map : cf10 (A.map f) = f (cf10 A) := by
  simp only [cf10, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf11_map : cf11 (A.map f) = f (cf11 A) := by
  simp only [cf11, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf12_map : cf12 (A.map f) = f (cf12 A) := by
  simp only [cf12, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf13_map : cf13 (A.map f) = f (cf13 A) := by
  simp only [cf13, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
theorem cf14_map : cf14 (A.map f) = f (cf14 A) := by
  simp only [cf14, Matrix.map_apply, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

end Coefficients

variable {L : Type*} [Field L] [Algebra ℂ L]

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
    simp only [Fq, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, map_zero] at this
    simp only [Fq]
    exact this
  have hk : Fq (k * σ (r 0)) (k * σ (r 1)) (k * σ (r 2)) = 0 := by
    have e : Fq (k * σ (r 0)) (k * σ (r 1)) (k * σ (r 2)) =
        k ^ 4 * Fq (σ (r 0)) (σ (r 1)) (σ (r 2)) := by
      simp only [Fq]
      ring
    rw [e, hσ, mul_zero]
  have hrow (i : Fin 3) : k * σ (r i) =
      algebraMap ℂ L (A i 0) * r 0 + algebraMap ℂ L (A i 1) * r 1 +
        algebraMap ℂ L (A i 2) * r 2 := by
    rw [← hact i, Fin.sum_univ_three]
    simp only [Algebra.smul_def]
  rw [hrow 0, hrow 1, hrow 2] at hk
  have hexp := Fq_expand (A.map (algebraMap ℂ L)) (r 0) (r 1) (r 2)
  simp only [Matrix.map_apply] at hexp
  rw [hk] at hexp
  simp only [cf0_map, cf1_map, cf2_map, cf3_map, cf4_map, cf5_map, cf6_map, cf7_map, cf8_map,
    cf9_map, cf10_map, cf11_map, cf12_map, cf13_map, cf14_map] at hexp
  simp only [Fq] at hF
  have hg := Fintype.linearIndependent_iff.mp hq
    ![cf0 A + cf14 A, cf1 A, cf2 A, cf3 A + 6 * cf14 A, cf4 A,
      cf5 A + 8 * cf14 A, cf6 A, cf7 A, cf8 A, cf9 A,
      cf10 A - 8 * cf14 A, cf11 A, cf12 A - 6 * cf14 A, cf13 A] (by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, quartics, Matrix.cons_val_succ,
      Matrix.cons_val_zero, Algebra.smul_def, map_sub, map_add, map_mul, map_ofNat]
    linear_combination -hexp - algebraMap ℂ L (cf14 A) * hF)
  have e0 : cf0 A + cf14 A = 0 := by simpa using hg 0
  have e1 : cf1 A = 0 := by simpa using hg 1
  have e2 : cf2 A = 0 := by simpa using hg 2
  have e3 : cf3 A + 6 * cf14 A = 0 := by simpa using hg 3
  have e4 : cf4 A = 0 := by simpa using hg 4
  have e5 : cf5 A + 8 * cf14 A = 0 := by simpa using hg 5
  have e6 : cf6 A = 0 := by simpa using hg 6
  have e7 : cf7 A = 0 := by simpa using hg 7
  have e8 : cf8 A = 0 := by simpa using hg 8
  have e9 : cf9 A = 0 := by simpa using hg 9
  have e10 : cf10 A - 8 * cf14 A = 0 := by simpa using hg 10
  have e11 : cf11 A = 0 := by simpa using hg 11
  have e12 : cf12 A - 6 * cf14 A = 0 := by simpa using hg 12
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
theorem adjoin_eq_top (hL : IsFunctionField ℂ L) {D : Divisor ℂ L} (hD0 : 0 ≤ D)
    (hD : Divisor.degree D = 4) {r : Fin 3 → L} (hr : ∀ i, r i ∈ riemannRochSpace D)
    (pairs : Fin 6 → Fin 3 × Fin 3)
    (hprod : LinearIndependent ℂ (fun a : Fin 6 ↦ r (pairs a).1 * r (pairs a).2))
    (h0 : r 0 = 1) :
    IntermediateField.adjoin ℂ ({r 1, r 2} : Set L) = ⊤ := by
  set K := IntermediateField.adjoin ℂ ({r 1, r 2} : Set L) with hKdef
  have hK : ∀ i, r i ∈ K := by
    intro i
    fin_cases i
    · show r 0 ∈ K
      rw [h0]
      exact one_mem K
    · show r 1 ∈ K
      exact IntermediateField.subset_adjoin _ _ (by simp)
    · show r 2 ∈ K
      exact IntermediateField.subset_adjoin _ _ (by simp)
  apply intermediateField_eq_top_of_independent_sections hL _ hprod (by simp)
    (add_nonneg hD0 hD0)
    (fun j => mul_mem_riemannRochSpace_add (hr (pairs j).1) (hr (pairs j).2))
  · norm_num [Divisor.degree_add, hD]
  · exact fun j => mul_mem (hK _) (hK _)

/-- `a·s = b·t` with `b = ±a ≠ 0` forces `s = ±t`. -/
theorem eq_or_eq_neg_of_sq {a b : ℂ} {s t : L} (ha : a ≠ 0) (hab : b ^ 2 = a ^ 2)
    (h : algebraMap ℂ L a * s = algebraMap ℂ L b * t) : s = t ∨ s = -t := by
  have hι : algebraMap ℂ L a ≠ 0 := (map_ne_zero _).mpr ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with e | e
  · left
    rw [e] at h
    exact mul_left_cancel₀ hι h
  · right
    rw [e, map_neg] at h
    apply mul_left_cancel₀ hι
    linear_combination h

set_option maxHeartbeats 1000000 in
/-- **At most four automorphisms on the plane quartic model.** -/
theorem card_le (hL : IsFunctionField ℂ L) (hex : IsIntegrallyClosedIn ℂ L)
    (hg : genus ℂ L = 3) {D : Divisor ℂ L} (hD0 : 0 ≤ D) (hD : Divisor.degree D = 4)
    (r : Fin 3 → L) (hr : ∀ i, r i ∈ riemannRochSpace D) (hli : LinearIndependent ℂ r)
    (pairs : Fin 6 → Fin 3 × Fin 3)
    (hprod : LinearIndependent ℂ (fun a : Fin 6 ↦ r (pairs a).1 * r (pairs a).2))
    (hq : LinearIndependent ℂ (quartics r)) (hF : Fq (r 0) (r 1) (r 2) = 0)
    (h0 : r 0 = 1) : Nat.card (L ≃ₐ[ℂ] L) ≤ 4 := by
  classical
  have htop := adjoin_eq_top hL hD0 hD hr pairs hprod h0
  have hact (σ : L ≃ₐ[ℂ] L) := Row30.canonical_action_of_card_eq_genus hL hex
    (by simp [hg]) D (by rw [hD, hg]; norm_num) r hr hli σ
  choose A k hdet hk hA using hact
  -- every automorphism maps `r₁` to `±r₁` and `r₂` to `±r₂`
  have key (σ : L ≃ₐ[ℂ] L) :
      (σ (r 1) = r 1 ∨ σ (r 1) = -r 1) ∧ (σ (r 2) = r 2 ∨ σ (r 2) = -r 2) := by
    obtain ⟨h01, h02, h10, h12, h20, h21, h11, h22, ha⟩ :=
      diag_of_preserves (preserves_of_act hq hF (hA σ)) (hdet σ)
    have hrow (i : Fin 3) : k σ * σ (r i) = algebraMap ℂ L (A σ i 0) * r 0 +
        algebraMap ℂ L (A σ i 1) * r 1 + algebraMap ℂ L (A σ i 2) * r 2 := by
      rw [← hA σ i, Fin.sum_univ_three]
      simp only [Algebra.smul_def]
    have E0 := hrow 0
    have E1 := hrow 1
    have E2 := hrow 2
    simp only [h01, h02, map_zero, zero_mul, add_zero, h0, map_one, mul_one] at E0
    simp only [h10, h12, map_zero, zero_mul, zero_add, add_zero] at E1
    simp only [h20, h21, map_zero, zero_mul, zero_add] at E2
    rw [E0] at E1 E2
    exact ⟨eq_or_eq_neg_of_sq ha h11 E1, eq_or_eq_neg_of_sq ha h22 E2⟩
  let Φ : (L ≃ₐ[ℂ] L) → Bool × Bool := fun σ => (decide (σ (r 1) = r 1), decide (σ (r 2) = r 2))
  have hinj : Function.Injective Φ := by
    intro σ τ h
    simp only [Φ, Prod.mk.injEq, decide_eq_decide] at h
    refine algEquiv_eq_of_adjoin htop σ τ ?_
    rintro x (rfl | rfl)
    · by_cases hs : σ (r 1) = r 1
      · rw [hs, h.1.mp hs]
      · rw [(key σ).1.resolve_left hs, (key τ).1.resolve_left (fun ht => hs (h.1.mpr ht))]
    · by_cases hs : σ (r 2) = r 2
      · rw [hs, h.2.mp hs]
      · rw [(key σ).2.resolve_left hs, (key τ).2.resolve_left (fun ht => hs (h.2.mpr ht))]
  calc Nat.card (L ≃ₐ[ℂ] L) ≤ Nat.card (Bool × Bool) := Nat.card_le_card_of_injective Φ hinj
    _ = 4 := by simp [Nat.card_eq_fintype_card]

end

end Paper60.OpusBases.X34

#print axioms Paper60.OpusBases.X34.preserves_of_act
#print axioms Paper60.OpusBases.X34.card_le
