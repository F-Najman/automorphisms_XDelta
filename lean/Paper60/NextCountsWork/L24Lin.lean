import Paper60.NextCountsWork.L24Poly
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-! # Row 1 (`X_Δ(24)`): from a linearization of automorphisms to `#Aut ≤ 8`

Abstract part of the upper bound, independent of the modular curve.  Let `F / ℂ` be a field
with `x` transcendental, `ℂ⟮x, y⟯ = F`, `[F : ℂ(x)] = 4` and `GP(x, y, 1) = 0`.

* `quartic_kernel`: every quartic form vanishing at `(x, y, 1)` is a multiple of `GP`;
* `stab_of_linear`: if `(σx, σy, 1) = h · B (x, y, 1)` with `B ∈ GL₃(ℂ)`, then
  `B = B₀₀ • Mat z` with `z ∈ T8` (the stabilizer of the quartic, `L24Stab.stab_classify`);
* `card_algEquiv_le_eight_of_linear`: if every `σ ∈ Aut_ℂ(F)` admits such a linearization,
  then `#Aut_ℂ(F) ≤ 8`.

The linearization hypothesis is what the Riemann–Roch space of the canonical divisor provides
(`L(H) = span{1, x, y}` for the line section `H`, and `σ` moves `H` to a linearly equivalent
divisor); see `NOTES.md`. -/

namespace Paper60.L24

open MvPolynomial
open scoped IntermediateField

section Kernel

variable {F : Type*} [Field F] [Algebra ℂ F]

theorem deg_three {m : Fin 3 →₀ ℕ} (h : (Finsupp.weight 1) m = 4) : m 0 + m 1 + m 2 = 4 := by
  rw [show (Finsupp.weight (1 : Fin 3 → ℕ)) = Finsupp.weight (fun _ => 1) from rfl,
    ← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
  exact h

theorem GP_coeff_s4 : GP.coeff (Finsupp.single 1 4) = Complex.I := by
  have h1 : (Finsupp.single (0 : Fin 3) 4) ≠ Finsupp.single 1 4 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have h3 : (Finsupp.single (2 : Fin 3) 4) ≠ Finsupp.single 1 4 := by
    intro h; have := DFunLike.congr_fun h 2; simp at this
  simp [GP, coeff_C_mul, coeff_X_pow, coeff_mul_X', h1, h3]

/-- A homogeneous quartic without `X₁⁴` term vanishing at `(x, y, 1)` is zero, once the powers
`1, y, y², y³` are independent over `ℂ[x]`. -/
theorem eq_zero_of_aeval {x y : F}
    (hind : ∀ p : ℕ → Polynomial ℂ,
      ∑ j ∈ Finset.range 4, Polynomial.aeval x (p j) * y ^ j = 0 → ∀ j < 4, p j = 0)
    {R : MvPolynomial (Fin 3) ℂ} (hR : R.IsHomogeneous 4)
    (h4 : R.coeff (Finsupp.single 1 4) = 0) (h0 : aeval ![x, y, 1] R = 0) : R = 0 := by
  classical
  have hdeg : ∀ m ∈ R.support, m 0 + m 1 + m 2 = 4 := fun m hm =>
    deg_three (hR (mem_support_iff.mp hm))
  have hlt : ∀ m ∈ R.support, m 1 ∈ Finset.range 4 := by
    intro m hm
    have hd := hdeg m hm
    rw [Finset.mem_range]
    by_contra hge
    have e1 : m 1 = 4 := by omega
    have hm' : m = Finsupp.single 1 4 := by
      ext i; fin_cases i <;> simp <;> omega
    exact (mem_support_iff.mp hm) (hm' ▸ h4)
  set p : ℕ → Polynomial ℂ := fun j =>
    ∑ n ∈ R.support.filter (fun n => n 1 = j), Polynomial.monomial (n 0) (R.coeff n) with hp
  have hsum : ∑ j ∈ Finset.range 4, Polynomial.aeval x (p j) * y ^ j = 0 := by
    rw [← h0, aeval_def, eval₂_eq']
    rw [← Finset.sum_fiberwise_of_maps_to hlt]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hp, map_sum, Finset.sum_mul, Polynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter] at hm
    simp [Fin.prod_univ_three, hm.2]
    ring
  have hpz := hind p hsum
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [show (0 : MvPolynomial (Fin 3) ℂ).coeff m = 0 by simp]
  by_contra hne
  have hm : m ∈ R.support := mem_support_iff.mpr hne
  have hpm := hpz (m 1) (Finset.mem_range.mp (hlt m hm))
  have hc := congrArg (Polynomial.lcoeff ℂ (m 0)) hpm
  simp only [hp, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial, map_zero] at hc
  rw [Finset.sum_eq_single m] at hc
  · exact hne (by simpa using hc)
  · intro m' hm' hne'
    rw [Finset.mem_filter] at hm'
    have d1 := hdeg m' hm'.1
    have d2 := hdeg m hm
    have e1 := hm'.2
    rw [Finsupp.single_apply]
    split_ifs with h00
    · exfalso
      apply hne'
      ext i; fin_cases i <;> simp <;> omega
    · rfl
  · intro hm'
    exact absurd (Finset.mem_filter.mpr ⟨hm, rfl⟩ :
      m ∈ R.support.filter (fun n => n 1 = m 1)) hm'

/-- **Quartics through `(x, y, 1)` are multiples of `GP`.** -/
theorem quartic_kernel {x y : F}
    (hind : ∀ p : ℕ → Polynomial ℂ,
      ∑ j ∈ Finset.range 4, Polynomial.aeval x (p j) * y ^ j = 0 → ∀ j < 4, p j = 0)
    (hG : aeval ![x, y, 1] GP = 0)
    {Q : MvPolynomial (Fin 3) ℂ} (hQ : Q.IsHomogeneous 4) (hQ0 : aeval ![x, y, 1] Q = 0) :
    ∃ c : ℂ, Q = C c * GP := by
  set c : ℂ := Q.coeff (Finsupp.single 1 4) / Complex.I
  refine ⟨c, ?_⟩
  have hR : (Q - C c * GP).IsHomogeneous 4 := by
    have := (isHomogeneous_C (Fin 3) c).mul GP_isHomogeneous
    rw [zero_add] at this
    exact hQ.sub this
  have h4 : (Q - C c * GP).coeff (Finsupp.single 1 4) = 0 := by
    have e : (Q - C c * GP).coeff (Finsupp.single (1 : Fin 3) 4) =
        Q.coeff (Finsupp.single (1 : Fin 3) 4) - c * Complex.I := by
      rw [← GP_coeff_s4, ← coeff_C_mul]
      simp
    rw [e]
    simp only [c]
    field_simp [Complex.I_ne_zero]
    ring
  have h0 : aeval ![x, y, 1] (Q - C c * GP) = 0 := by
    rw [map_sub, map_mul, hQ0, hG, mul_zero, sub_zero]
  exact sub_eq_zero.mp (eq_zero_of_aeval hind hR h4 h0)

/-- `[F : ℂ(x)] = 4` and `ℂ⟮x, y⟯ = F` give the independence of `1, y, y², y³` over `ℂ[x]`. -/
theorem pow_indep {x y : F} (hx : Transcendental ℂ x) (hgen : ℂ⟮x, y⟯ = ⊤)
    (hrank : Module.finrank ℂ⟮x⟯ F = 4) :
    ∀ p : ℕ → Polynomial ℂ,
      ∑ j ∈ Finset.range 4, Polynomial.aeval x (p j) * y ^ j = 0 → ∀ j < 4, p j = 0 := by
  intro p hp j hj
  set K := ℂ⟮x⟯
  haveI : FiniteDimensional K F := Module.finite_of_finrank_pos (by omega)
  have hyint : IsIntegral K y := IsIntegral.of_finite K y
  have htop : K⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℂ
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hgen
  have hdeg : (minpoly K y).natDegree = 4 := by
    rw [← IntermediateField.adjoin.finrank hyint, htop, IntermediateField.finrank_top', hrank]
  have hli := linearIndependent_pow (K := K) y
  rw [hdeg] at hli
  set xK : K := ⟨x, IntermediateField.mem_adjoin_simple_self ℂ x⟩
  have hcoe : ∀ q : Polynomial ℂ, ((Polynomial.aeval xK q : K) : F) = Polynomial.aeval x q :=
    fun q => (Polynomial.aeval_algHom_apply K.val xK q).symm
  have hsum : ∑ i : Fin 4, Polynomial.aeval xK (p i) • y ^ (i : ℕ) = 0 := by
    rw [← hp, Fin.sum_univ_eq_sum_range (fun i => Polynomial.aeval xK (p i) • y ^ i) 4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.smul_def, hcoe, smul_eq_mul]
  have hzero := (Fintype.linearIndependent_iff.mp hli) _ hsum ⟨j, hj⟩
  have hxK : Transcendental ℂ xK := fun h => hx (by simpa [xK] using h.algHom K.val)
  have : Polynomial.aeval xK (p j) = 0 := hzero
  exact (transcendental_iff.mp hxK) (p j) this

end Kernel

section Linear

open scoped Matrix

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- A linear substitution carrying `(x, y, 1)` to a point of the curve preserves `GP` up to a
scalar, hence is one of the eight symmetries. -/
theorem stab_of_linear {x y : F}
    (hind : ∀ p : ℕ → Polynomial ℂ,
      ∑ j ∈ Finset.range 4, Polynomial.aeval x (p j) * y ^ j = 0 → ∀ j < 4, p j = 0)
    (hG : aeval ![x, y, 1] GP = 0) {w : Fin 3 → F} (hw : aeval w GP = 0) {h : F} (hh : h ≠ 0)
    {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : B.det ≠ 0)
    (hwB : w = h • (B.map (algebraMap ℂ F) *ᵥ ![x, y, 1])) :
    ∃ z ∈ T8, B = B 0 0 • Mat z := by
  set u := B.map (algebraMap ℂ F) *ᵥ ![x, y, 1]
  have hu : aeval u GP = 0 := by
    have e : aeval w GP = h ^ 4 * aeval u GP := by
      rw [hwB, aeval_GP, aeval_GP]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e] at hw
    exact (mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ hh)
  have hQ0 : aeval ![x, y, 1] (MvPolynomial.linearSubst B GP) = 0 := by
    rw [MvPolynomial.aeval_linearSubst]
    exact hu
  obtain ⟨c, hc⟩ := quartic_kernel hind hG (GP_isHomogeneous.linearSubst B) hQ0
  refine stab_classify B hB c fun v => ?_
  rw [← eval_GP, ← eval_GP, ← MvPolynomial.eval_linearSubst, hc, eval_mul, eval_C]

/-- **Upper bound from a linearization**: if every automorphism moves `(x, y, 1)` by an
invertible linear map up to a factor, then there are at most `8` automorphisms. -/
theorem card_algEquiv_le_eight_of_linear {x y : F} (hx : Transcendental ℂ x)
    (hgen : ℂ⟮x, y⟯ = ⊤) (hrank : Module.finrank ℂ⟮x⟯ F = 4) (hG : aeval ![x, y, 1] GP = 0)
    (hlin : ∀ σ : F ≃ₐ[ℂ] F, ∃ h : F, h ≠ 0 ∧ ∃ B : Matrix (Fin 3) (Fin 3) ℂ, B.det ≠ 0 ∧
      ![σ x, σ y, 1] = h • (B.map (algebraMap ℂ F) *ᵥ ![x, y, 1])) :
    Finite (F ≃ₐ[ℂ] F) ∧ Nat.card (F ≃ₐ[ℂ] F) ≤ 8 := by
  classical
  have hind := pow_indep hx hgen hrank
  have hσG : ∀ σ : F ≃ₐ[ℂ] F, aeval ![σ x, σ y, 1] GP = 0 := by
    intro σ
    have : ![σ x, σ y, 1] = fun i => (σ : F →ₐ[ℂ] F) (![x, y, 1] i) := by
      ext i; fin_cases i <;> simp
    rw [this, ← MvPolynomial.comp_aeval_apply, hG, map_zero]
  have hdata : ∀ σ : F ≃ₐ[ℂ] F, ∃ h : F, h ≠ 0 ∧ ∃ a : ℂ, ∃ z ∈ T8,
      ![σ x, σ y, 1] = (h * algebraMap ℂ F a) •
        ((Mat z).map (algebraMap ℂ F) *ᵥ ![x, y, 1]) := by
    intro σ
    obtain ⟨h, hh, B, hB, hw⟩ := hlin σ
    obtain ⟨z, hz, hBz⟩ := stab_of_linear hind hG (hσG σ) hh hB hw
    set a := B 0 0 with ha
    clear_value a
    subst hBz
    refine ⟨h, hh, a, z, hz, ?_⟩
    rw [hw, mul_smul]
    congr 1
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, Finset.mul_sum, map_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  choose hf hhf a z hz hrep using hdata
  let g : (F ≃ₐ[ℂ] F) → T8 := fun σ => ⟨z σ, hz σ⟩
  have hg : Function.Injective g := by
    intro σ τ hστ
    have hzz : z σ = z τ := congrArg Subtype.val hστ
    have rσ := hrep σ
    have rτ := hrep τ
    rw [hzz] at rσ
    set w := (Mat (z τ)).map (algebraMap ℂ F) *ᵥ ![x, y, 1]
    have e2σ := congrFun rσ 2
    have e2τ := congrFun rτ 2
    simp only [Pi.smul_apply, smul_eq_mul] at e2σ e2τ
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e2σ e2τ
    have hk : hf σ * algebraMap ℂ F (a σ) = hf τ * algebraMap ℂ F (a τ) := by
      have hw2 : w 2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at e2σ; exact one_ne_zero e2σ
      have := e2σ.symm.trans e2τ
      exact mul_right_cancel₀ hw2 this
    have ex : σ x = τ x := by
      have e0σ := congrFun rσ 0
      have e0τ := congrFun rτ 0
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at e0σ e0τ
      rw [e0σ, e0τ, hk]
    have ey : σ y = τ y := by
      have e1σ := congrFun rσ 1
      have e1τ := congrFun rτ 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
        at e1σ e1τ
      rw [e1σ, e1τ, hk]
    let E : IntermediateField ℂ F :=
      (AlgHom.equalizer (σ : F →ₐ[ℂ] F) (τ : F →ₐ[ℂ] F)).toIntermediateField fun t ht => by
        simp only [AlgHom.mem_equalizer, map_inv₀] at ht ⊢
        rw [ht]
    have hle : ℂ⟮x, y⟯ ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro t ht
      rcases ht with rfl | rfl
      · exact ex
      · exact ey
    rw [hgen] at hle
    ext t
    exact hle (IntermediateField.mem_top : t ∈ (⊤ : IntermediateField ℂ F))
  refine ⟨Finite.of_injective g hg, ?_⟩
  calc Nat.card (F ≃ₐ[ℂ] F) ≤ Nat.card T8 := Nat.card_le_card_of_injective g hg
    _ = T8.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ 8 := card_T8

end Linear

end Paper60.L24

#print axioms Paper60.L24.quartic_kernel
#print axioms Paper60.L24.pow_indep
#print axioms Paper60.L24.stab_of_linear
#print axioms Paper60.L24.card_algEquiv_le_eight_of_linear
