import Paper60.OpusFour.Separation

/-! # Separation with irreducible quadratic plus factors

Extension of `Separation` to plus annihilators with integer quadratic factors `H² + aH + b`,
for Table 1 row 32 (level 69), where the plus annihilator at 11 is `(H − 4)(H² + 6H + 4)`.

With `W = G²` and `E = 1` on `ε = 1`, `(W + p)² = H²W + A·B` where `A = G² − HG + p` vanishes on
`ε = 1` and `B = G² + HG + p`. So `quartW p a b = (W + p)⁴ − (a² − 2b) W (W + p)² + b² W²` equals
`W² (H² + aH + b)(H² − aH + b)` modulo `A` (`quart_identity`), and `∏ quadW · ∏ quartW` vanishes on
`ε = 1` (`plus_annihilator₂`).

A root `t` of `quartW p a b` with `t^k = (−ps)^k`, `s = ±1`, would give the algebraic integer
`v = 2 − s(z + z⁻¹)`, `z = t/(−ps)` a root of unity, with `p² v² − (a² − 2b) p v + b² = 0`
(`v = (t + p)²/(tp)`). Modulo a prime `p ∤ b` this equation is the nonzero constant `b²`, which has
no algebraic integer root (`not_isIntegral_root_const`). The two irrational roots of `H² + 6H + 4`
have product `4`, a unit at 11. -/

namespace Paper60.OpusFour.Separation

open Polynomial Paper60.Row48Hecke.Normality Paper60.Row72Hecke.Normality

/-- The quartic satisfied by `W = G²` where `H² + aH + b = 0` and `E = 1`. -/
noncomputable def quartW (K : Type*) [Field K] (p : ℕ) (a b : ℤ) : K[X] :=
  (X + C (p : K)) ^ 4 - C (((a ^ 2 - 2 * b : ℤ)) : K) * X * (X + C (p : K)) ^ 2 +
    C (((b ^ 2 : ℤ)) : K) * X ^ 2

/-- An algebraic integer root of `A v² + B v + C` with `p ∣ A`, `p ∣ B` and `p ∤ C` does not
exist. -/
theorem not_isIntegral_root_const {L : Type*} [Field L] [CharZero L] (p : ℕ) [Fact p.Prime]
    (A B C₀ : ℤ) (hA : (p : ℤ) ∣ A) (hB : (p : ℤ) ∣ B) (hC : ¬ (p : ℤ) ∣ C₀) {v : L}
    (hv : IsIntegral ℤ v) (h : (A : L) * v ^ 2 + B * v + C₀ = 0) : False := by
  let q : ℤ[X] := C A * X ^ 2 + C B * X + C C₀
  have hq : aeval v q = 0 := by
    simpa [q] using h
  have hdvd := minpoly.isIntegrallyClosed_dvd hv hq
  have hmon := minpoly.monic hv
  have hpos := minpoly.natDegree_pos hv
  let φ := Int.castRingHom (ZMod p)
  have hdvd' := Polynomial.map_dvd φ hdvd
  have hφA : φ A = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr hA
  have hφB : φ B = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mpr hB
  have hφC : φ C₀ ≠ 0 := fun h ↦ hC ((ZMod.intCast_zmod_eq_zero_iff_dvd C₀ p).mp h)
  have hpm : q.map φ = C (φ C₀) := by
    simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, hφA,
      hφB, C_0, zero_mul, zero_add]
  have hne : q.map φ ≠ 0 := by
    rw [hpm]
    exact C_ne_zero.mpr hφC
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd' hne
  rw [hmon.natDegree_map, hpm, natDegree_C] at hdeg
  omega

/-- **No common power with `∓p` for a quadratic factor.** -/
theorem isCoprime_quart_pow (K : Type*) [Field K] [CharZero K] (p : ℕ) [hp : Fact p.Prime]
    (a b : ℤ) (hpb : ¬ (p : ℤ) ∣ b) (s : ℤ) (hs : s = 1 ∨ s = -1) {k : ℕ} (hk : 0 < k) :
    IsCoprime (quartW K p a b) (X ^ k - C ((-((p : K) * s)) ^ k)) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun t ↦ ?_
  by_cases ht : aeval t (quartW K p a b) = 0
  · right
    have ht' : (t + p) ^ 4 - ((a ^ 2 - 2 * b : ℤ) : L) * t * (t + p) ^ 2 + ((b ^ 2 : ℤ) : L) * t ^ 2
        = 0 := by
      simpa only [quartW, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_intCast,
        map_natCast] using ht
    simp only [map_sub, map_pow, aeval_X, map_neg, map_mul, map_natCast, map_intCast]
    refine sub_ne_zero.mpr fun h ↦ ?_
    have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hpb' : ¬ (p : ℤ) ∣ b ^ 2 := fun h ↦
      hpb ((Int.Prime.dvd_mul' hp.out (by simpa [sq] using h)).elim id id)
    -- `σ = −s`, so that `t^k = (pσ)^k`
    obtain ⟨σ, hσ, hσ2, htk⟩ : ∃ σ : L, σ * σ = 1 ∧ σ ^ 2 = 1 ∧ t ^ k = ((p : L) * σ) ^ k := by
      refine ⟨-(s : L), ?_, ?_, ?_⟩
      · rcases hs with rfl | rfl <;> norm_num
      · rcases hs with rfl | rfl <;> norm_num
      · rw [h]
        ring
    have hσ0 : σ ≠ 0 := by
      rintro rfl
      norm_num at hσ
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_pow hk.ne'] at htk
      exact pow_ne_zero k (mul_ne_zero hp0 hσ0) htk.symm
    set z := t / ((p : L) * σ) with hzdef
    have hz : z ^ k = 1 := by
      rw [hzdef, div_pow, htk, div_self (pow_ne_zero _ (mul_ne_zero hp0 hσ0))]
    have hz0 : z ≠ 0 := div_ne_zero ht0 (mul_ne_zero hp0 hσ0)
    have hint : IsIntegral ℤ z :=
      ⟨X ^ k - C 1, monic_X_pow_sub_C 1 hk.ne', by simp [hz]⟩
    have hinv : z⁻¹ = z ^ (k - 1) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hz0, ← pow_succ, Nat.sub_add_cancel hk, hz]
    have hσint : IsIntegral ℤ σ := by
      refine ⟨X ^ 2 - C 1, monic_X_pow_sub_C 1 (by norm_num), by simp [hσ2]⟩
    -- `v = 2 + σ (z + z⁻¹)` is an algebraic integer
    set v := 2 + σ * (z + z⁻¹) with hvdef
    have hvint : IsIntegral ℤ v := by
      have h2 : IsIntegral ℤ (2 : L) := by
        rw [show (2 : L) = 1 + 1 by norm_num]
        exact isIntegral_one.add isIntegral_one
      exact h2.add (hσint.mul (hint.add (hinv ▸ hint.pow _)))
    -- `v = (t + p)² / (t p)`
    clear_value z v
    have hv : v = (t + p) ^ 2 / (t * p) := by
      have h1 : σ * z = t / p := by
        rw [hzdef]; field_simp
      have h2 : σ * z⁻¹ = p / t := by
        rw [hzdef, inv_div]; field_simp; linear_combination hσ
      rw [hvdef, mul_add, h1, h2]
      field_simp
      ring
    refine not_isIntegral_root_const (L := L) p ((p : ℤ) ^ 2) (-((a ^ 2 - 2 * b) * p)) (b ^ 2)
      (dvd_pow_self _ two_ne_zero) ⟨-(a ^ 2 - 2 * b), by ring⟩ hpb' hvint ?_
    rw [hv]
    push_cast at ht' ⊢
    field_simp
    linear_combination ht'
  · left
    exact ht

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The quartic identity: `quartW = W² F(h) F(−h) + A · B (2h²W + AB − (a² − 2b)W)`. -/
theorem quart_identity {R : Type*} [CommRing R] (p : ℕ) (a b : ℤ) (g h : R) :
    ((g ^ 2 + p) ^ 4 - ((a ^ 2 - 2 * b : ℤ) : R) * g ^ 2 * (g ^ 2 + p) ^ 2 + ((b ^ 2 : ℤ) : R) * (g ^ 2) ^ 2)
      = (h ^ 2 + a * h + b) * ((h ^ 2 - a * h + b) * (g ^ 2) ^ 2) +
        (g ^ 2 - h * g + p) * ((g ^ 2 + h * g + p) *
          (2 * h ^ 2 * g ^ 2 + (g ^ 2 - h * g + p) * (g ^ 2 + h * g + p) -
            ((a ^ 2 - 2 * b : ℤ) : R) * g ^ 2)) := by
  push_cast
  ring

omit [CharZero K] in
/-- **Plus annihilator with linear and quadratic factors.** -/
theorem plus_annihilator₂ (p : ℕ) (cs : List ℤ) (qs : List (ℤ × ℤ)) (G H ε E : Module.End K V)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hE : E = 1 ∨ E = ε) (hq : G ^ 2 - H * G + (p : Module.End K V) * E = 0)
    (hplus : ∀ x, ε x = x →
      ((cs.map fun c : ℤ ↦ H - (c : Module.End K V)).prod *
        (qs.map fun ab : ℤ × ℤ ↦ H ^ 2 + (ab.1 : Module.End K V) * H + (ab.2 : Module.End K V)).prod) x = 0)
    (x : V) (hx : ε x = x) :
    aeval (G ^ 2) ((cs.map (quadW K p)).prod * (qs.map fun ab ↦ quartW K p ab.1 ab.2).prod) x = 0 := by
  let _ : CommRing (commAlg G H ε) := commAlgCommRing hGH hGε hHε
  let g : commAlg G H ε := ⟨G, mem_commAlg (by simp)⟩
  let h : commAlg G H ε := ⟨H, mem_commAlg (by simp)⟩
  let A : commAlg G H ε := g ^ 2 - h * g + (p : commAlg G H ε)
  have hEx : E x = x := by
    rcases hE with rfl | rfl
    · rfl
    · exact hx
  have hAx : (A : Module.End K V) x = 0 := by
    have e := LinearMap.congr_fun hq x
    change (G ^ 2 - H * G + (p : Module.End K V) : Module.End K V) x = 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      mul_apply_eq_comp, natCast_apply_eq_smul, hEx] at e ⊢
    exact e
  have hlin (c : ℤ) : aeval (g ^ 2) (quadW K p c) =
      (h - c) * ((h + c) * g ^ 2) + A * (g ^ 2 + h * g + p) := by
    simp only [quadW, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one]
    simp only [← Algebra.algebraMap_eq_smul_one, map_intCast, map_natCast]
    push_cast
    ring
  have hquad (ab : ℤ × ℤ) : aeval (g ^ 2) (quartW K p ab.1 ab.2) =
      (h ^ 2 + ab.1 * h + ab.2) * ((h ^ 2 - ab.1 * h + ab.2) * (g ^ 2) ^ 2) +
        A * ((g ^ 2 + h * g + p) * (2 * h ^ 2 * g ^ 2 + A * (g ^ 2 + h * g + p) -
          ((ab.1 ^ 2 - 2 * ab.2 : ℤ) : commAlg G H ε) * g ^ 2)) := by
    rw [← quart_identity p ab.1 ab.2 g h]
    simp only [quartW, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one]
    simp only [← Algebra.algebraMap_eq_smul_one, map_intCast, map_natCast]
  obtain ⟨r₁, hr₁⟩ := prod_add_mul_eq A (fun c : ℤ ↦ (h - c) * ((h + c) * g ^ 2))
    (fun _ ↦ g ^ 2 + h * g + p) cs
  obtain ⟨r₂, hr₂⟩ := prod_add_mul_eq A
    (fun ab : ℤ × ℤ ↦ (h ^ 2 + ab.1 * h + ab.2) * ((h ^ 2 - ab.1 * h + ab.2) * (g ^ 2) ^ 2))
    (fun ab ↦ (g ^ 2 + h * g + p) * (2 * h ^ 2 * g ^ 2 + A * (g ^ 2 + h * g + p) -
      ((ab.1 ^ 2 - 2 * ab.2 : ℤ) : commAlg G H ε) * g ^ 2)) qs
  rw [List.prod_map_mul] at hr₁ hr₂
  -- the annihilator in the commutative algebra
  obtain ⟨P1, hP1⟩ : ∃ P1 : commAlg G H ε, P1 = (cs.map fun c : ℤ ↦ h - c).prod *
      (qs.map fun ab : ℤ × ℤ ↦ h ^ 2 + ab.1 * h + ab.2).prod := ⟨_, rfl⟩
  obtain ⟨P2, R, hPR⟩ : ∃ P2 R : commAlg G H ε, aeval (g ^ 2) ((cs.map (quadW K p)).prod *
      (qs.map fun ab ↦ quartW K p ab.1 ab.2).prod) = P2 * P1 + R * A := by
    refine ⟨(cs.map fun c : ℤ ↦ (h + c) * g ^ 2).prod *
      (qs.map fun ab : ℤ × ℤ ↦ (h ^ 2 - ab.1 * h + ab.2) * (g ^ 2) ^ 2).prod,
      r₁ * (qs.map fun ab : ℤ × ℤ ↦ h ^ 2 + ab.1 * h + ab.2).prod *
        (qs.map fun ab : ℤ × ℤ ↦ (h ^ 2 - ab.1 * h + ab.2) * (g ^ 2) ^ 2).prod +
      r₂ * (cs.map fun c : ℤ ↦ h - c).prod * (cs.map fun c : ℤ ↦ (h + c) * g ^ 2).prod +
      A * r₁ * r₂, ?_⟩
    rw [map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map, hP1]
    have e1 : (cs.map ((aeval (g ^ 2)) ∘ quadW K p)) =
        cs.map fun c : ℤ ↦ (h - c) * ((h + c) * g ^ 2) + A * (g ^ 2 + h * g + p) :=
      List.map_congr_left fun c _ ↦ hlin c
    have e2 : (qs.map ((aeval (g ^ 2)) ∘ fun ab ↦ quartW K p ab.1 ab.2)) =
        qs.map fun ab ↦ (h ^ 2 + ab.1 * h + ab.2) * ((h ^ 2 - ab.1 * h + ab.2) * (g ^ 2) ^ 2) +
          A * ((g ^ 2 + h * g + p) * (2 * h ^ 2 * g ^ 2 + A * (g ^ 2 + h * g + p) -
            ((ab.1 ^ 2 - 2 * ab.2 : ℤ) : commAlg G H ε) * g ^ 2)) :=
      List.map_congr_left fun ab _ ↦ hquad ab
    rw [e1, e2, hr₁, hr₂]
    ring
  have hcoe : aeval (G ^ 2) ((cs.map (quadW K p)).prod *
      (qs.map fun ab ↦ quartW K p ab.1 ab.2).prod) =
      ((aeval (g ^ 2) ((cs.map (quadW K p)).prod *
        (qs.map fun ab ↦ quartW K p ab.1 ab.2).prod) : commAlg G H ε) : Module.End K V) := by
    rw [Polynomial.aeval_subalgebra_coe]
    rfl
  have hP : (P1 : Module.End K V) =
      (cs.map fun c : ℤ ↦ H - (c : Module.End K V)).prod *
        (qs.map fun ab : ℤ × ℤ ↦ H ^ 2 + (ab.1 : Module.End K V) * H + (ab.2 : Module.End K V)).prod := by
    rw [hP1, Subalgebra.coe_mul, ← Subalgebra.coe_val, map_list_prod, map_list_prod, List.map_map,
      List.map_map]
    rfl
  rw [hcoe, hPR, Subalgebra.coe_add, LinearMap.add_apply, Subalgebra.coe_mul, Subalgebra.coe_mul,
    mul_apply_eq_comp, mul_apply_eq_comp, hP, hplus x hx, hAx, map_zero, map_zero, add_zero]

/-- **Separation with linear and quadratic plus factors.** -/
theorem commute_of_plus_factors (p : ℕ) [Fact p.Prime] (cs : List ℤ) (qs : List (ℤ × ℤ))
    (hpc : ∀ c ∈ cs, ¬ (p : ℤ) ∣ c ^ 2) (hpq : ∀ ab ∈ qs, ¬ (p : ℤ) ∣ ab.2)
    (G H ε E u : Module.End K V)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hE : E = 1 ∨ E = ε) (hq : G ^ 2 - H * G + (p : Module.End K V) * E = 0)
    (hε : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hplus : ∀ x, ε x = x →
      ((cs.map fun c : ℤ ↦ H - (c : Module.End K V)).prod *
        (qs.map fun ab : ℤ × ℤ ↦ H ^ 2 + (ab.1 : Module.End K V) * H + (ab.2 : Module.End K V)).prod) x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u ε := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨s, hs, hEs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, ε x = -x → E x = (s : K) • x := by
    rcases hE with rfl | rfl
    · exact ⟨1, Or.inl rfl, fun x _ ↦ by simp⟩
    · exact ⟨-1, Or.inr rfl, fun x hx ↦ by simp [hx]⟩
  set W : Module.End K V := G ^ 2 with hW
  have hWε : Commute W ε := hGε.pow_left 2
  have hB (x : V) (hx : ε x = -x) :
      (W - algebraMap K (Module.End K V) (-((p : K) * s))) x = 0 := by
    have e := LinearMap.congr_fun hq x
    have hHx : (H * G) x = 0 := by
      rw [← hGH.eq, mul_apply_eq_comp, hzero x hx, map_zero]
    rw [LinearMap.add_apply, LinearMap.sub_apply, hHx, sub_zero, mul_apply_eq_comp, hEs x hx,
      LinearMap.zero_apply, natCast_apply_eq_smul] at e
    rw [LinearMap.sub_apply, Module.algebraMap_end_apply, hW, neg_smul, sub_neg_eq_add, mul_smul,
      Nat.cast_smul_eq_nsmul]
    exact e
  have hcop : IsCoprime ((cs.map (quadW K p)).prod * (qs.map fun ab ↦ quartW K p ab.1 ab.2).prod)
      (X ^ k - C ((-((p : K) * s)) ^ k)) := by
    refine IsCoprime.mul_left (isCoprime_prod_quad_pow K p hp cs hpc s hs hk) ?_
    clear hplus
    induction qs with
    | nil => exact isCoprime_one_left
    | cons ab qs ih =>
      rw [List.map_cons, List.prod_cons]
      exact (isCoprime_quart_pow K p ab.1 ab.2 (hpq ab (by simp)) s hs hk).mul_left
        (ih fun ab' h ↦ hpq ab' (List.mem_cons_of_mem _ h))
  obtain ⟨α, β, hab⟩ := hcop
  let P : Module.End K V := aeval W (X ^ k - C ((-((p : K) * s)) ^ k))
  have hPε : Commute P ε := (commute_aeval hWε.symm _).symm
  refine commute_of_separating ε u P (aeval W β) two_ne_zero hε hPε
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ : (X - C (-((p : K) * s))) ∣ X ^ k - C ((-((p : K) * s)) ^ k) := by
      rw [C_pow]
      exact sub_dvd_pow_sub_pow _ _ _
    change aeval W (X ^ k - C ((-((p : K) * s)) ^ k)) x = 0
    rw [hM, mul_comm, map_mul, mul_apply_eq_comp]
    have : aeval W (X - C (-((p : K) * s))) =
        W - algebraMap K (Module.End K V) (-((p : K) * s)) := by
      simp only [map_sub, aeval_X, aeval_C]
    rw [this, hB x hx, map_zero]
  · intro x hx
    have e := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul (aeval W) α, map_mul (aeval W) β, map_one, LinearMap.add_apply,
      mul_apply_eq_comp, mul_apply_eq_comp,
      plus_annihilator₂ p cs qs G H ε E hGH hGε hHε hE hq hplus x hx, map_zero, zero_add,
      one_apply_eq_self] at e
    exact e
  · have hP : P = aeval (W ^ k) (X - C ((-((p : K) * s)) ^ k)) := by
      simp [P, map_sub, aeval_X_pow, aeval_X]
    rw [hP]
    apply commute_aeval
    rw [hW, ← pow_mul, mul_comm, pow_mul]
    exact hu.pow_right 2

/-- **Table 1, row 32 (level 69), separation at 11.** Here 11 ∈ Δ, so `E = 1`; the plus
annihilator is `(H − 4)(H² + 6H + 4)` and `H = 0` on the minus space. -/
theorem row32_commute {Γ : Type*} [Group Γ] [Finite Γ] (G H ε : Module.End K V)
    (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ) (δ₀ : Γ)
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 11 = 0) (hε2 : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hplus : ∀ x, ε x = x → ((H - 4) * (H ^ 2 + 6 * H + 4) : Module.End K V) x = 0)
    (hδ : ρ δ₀ = ε ∨ ρ δ₀ = -ε) (g : Γ) : Commute g δ₀ := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let e : Equiv.Perm Γ := σ.toEquiv
  have hm : 0 < orderOf e := orderOf_pos e
  have hper : σ^[orderOf e] g = g := by
    have hp' := congrArg (fun t : Equiv.Perm Γ ↦ t g) (pow_orderOf_eq_one e)
    simp only [Equiv.Perm.coe_pow, Equiv.Perm.one_apply] at hp'
    exact hp'
  have hcomm : Commute (ρ g) (G ^ orderOf e) := by
    have hpow (n : ℕ) (g : Γ) : G ^ n * ρ g = ρ (σ^[n] g) * G ^ n := by
      induction n generalizing g with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc, ih, ← mul_assoc, heq, mul_assoc,
          Function.iterate_succ_apply']
    have h := hpow (orderOf e) g
    rw [hper] at h
    exact h.symm
  have hcd := commute_of_plus_factors 11 [4] [(6, 4)] (by decide) (by decide) G H ε 1 (ρ g)
    hGH hGε hHε (Or.inl rfl) (by rw [mul_one]; exact_mod_cast hq) hε2 hzero
    (fun x hx ↦ by
      have e : ((([4] : List ℤ).map fun c : ℤ ↦ H - (c : Module.End K V)).prod *
          (([(6, 4)] : List (ℤ × ℤ)).map fun ab : ℤ × ℤ ↦
            H ^ 2 + (ab.1 : Module.End K V) * H + (ab.2 : Module.End K V)).prod) =
          (H - 4) * (H ^ 2 + 6 * H + 4) := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        push_cast
        rfl
      rw [e]
      exact hplus x hx) hm hcomm
  have hcd' : Commute (ρ g) (ρ δ₀) := by
    rcases hδ with h | h
    · rw [h]; exact hcd
    · rw [h]; exact hcd.neg_right
  apply hfaith
  rw [map_mul, map_mul]
  exact hcd'.eq

end Paper60.OpusFour.Separation

#print axioms Paper60.OpusFour.Separation.not_isIntegral_root_const
#print axioms Paper60.OpusFour.Separation.isCoprime_quart_pow
#print axioms Paper60.OpusFour.Separation.plus_annihilator₂
#print axioms Paper60.OpusFour.Separation.commute_of_plus_factors
#print axioms Paper60.OpusFour.Separation.row32_commute
