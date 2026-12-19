import Paper60.OpusBases.X60.KRing

/-! # Linear and quadratic forms with coefficients in `K`

Forms on `ℂ⁷` whose coefficients lie in `K = ℤ[√5][√−3]` are evaluated through `evalC`. An
identity between such forms is an identity of coefficient arrays in `K`, which the kernel checks by
`decide`; the lemmas here transport it to the complex values. The two shapes used for X₀(60):

* `node`: an identity `N · ℓ ℓ' = Σₖ cₖ Qₖ + h · m` shows that a common zero of the quadrics `Qₖ` and
  of `h` is a zero of `ℓ` or of `ℓ'`;
* `leaf`: six linear forms whose common zeros form the line through `w`.
-/

namespace Paper60.OpusBases.X60

open Finset

/-- The linear form `Σⱼ ℓⱼ xⱼ`. -/
noncomputable def lin (ℓ : Fin 7 → K) (x : Fin 7 → ℂ) : ℂ := ∑ j, evalC (ℓ j) * x j

/-- The quadratic form `Σᵢⱼ Mᵢⱼ xᵢ xⱼ`. -/
noncomputable def quad (M : Fin 7 → Fin 7 → K) (x : Fin 7 → ℂ) : ℂ :=
  ∑ i, ∑ j, evalC (M i j) * (x i * x j)

/-- `M + Mᵀ`. -/
def sym (M : Fin 7 → Fin 7 → K) : Fin 7 → Fin 7 → K := fun i j => M i j + M j i

theorem two_mul_quad (M : Fin 7 → Fin 7 → K) (x : Fin 7 → ℂ) :
    2 * quad M x = ∑ i, ∑ j, evalC (sym M i j) * (x i * x j) := by
  simp only [quad, sym, map_add, add_mul, sum_add_distrib, two_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem quad_eq_of_sym {M M' : Fin 7 → Fin 7 → K} (h : sym M = sym M') (x : Fin 7 → ℂ) :
    quad M x = quad M' x := by
  have h2 := two_mul_quad M x
  rw [h, ← two_mul_quad M' x] at h2
  exact mul_left_cancel₀ two_ne_zero h2

theorem quad_outer (ℓ ℓ' : Fin 7 → K) (x : Fin 7 → ℂ) :
    quad (fun i j => ℓ i * ℓ' j) x = lin ℓ x * lin ℓ' x := by
  simp only [quad, lin, map_mul, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem quad_smul (N : K) (M : Fin 7 → Fin 7 → K) (x : Fin 7 → ℂ) :
    quad (fun i j => N * M i j) x = evalC N * quad M x := by
  simp only [quad, map_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem quad_add (M M' : Fin 7 → Fin 7 → K) (x : Fin 7 → ℂ) :
    quad (fun i j => M i j + M' i j) x = quad M x + quad M' x := by
  simp only [quad, map_add, add_mul, sum_add_distrib]

theorem quad_sum {ι : Type*} (s : Finset ι) (M : ι → Fin 7 → Fin 7 → K) (x : Fin 7 → ℂ) :
    quad (fun (i j : Fin 7) => (∑ k ∈ s, M k i j : K)) x = ∑ k ∈ s, quad (M k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [quad_add, ih]

/-- **Splitting by a rank-two quadric.** -/
theorem node {Q : Fin 10 → Fin 7 → Fin 7 → K} {h ℓ ℓ' m : Fin 7 → K} {c : Fin 10 → K} {N : K}
    (hN : N ≠ 0)
    (hid : sym (fun i j => N * (ℓ i * ℓ' j)) = sym (fun i j => ∑ k, c k * Q k i j + h i * m j))
    {x : Fin 7 → ℂ} (hq : ∀ k, quad (Q k) x = 0) (hh : lin h x = 0) :
    lin ℓ x = 0 ∨ lin ℓ' x = 0 := by
  have e := quad_eq_of_sym hid x
  rw [quad_smul, quad_outer, quad_add, quad_sum, quad_outer] at e
  simp only [quad_smul, hq, mul_zero, sum_const_zero, hh, zero_mul, add_zero] at e
  have hN' : evalC N ≠ 0 := (map_ne_zero_iff _ evalC_injective).mpr hN
  exact mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hN')

/-- **A leaf of the splitting tree.** Six linear forms `L` vanish at `x`; for every `j` the form
`D (w_{j₀} xⱼ − wⱼ x_{j₀})` is a combination of them. Then `x` is a multiple of `w`. -/
theorem leaf {L : Fin 6 → Fin 7 → K} {w : Fin 7 → K} {j₀ : Fin 7} {D : K} {μ : Fin 7 → Fin 6 → K}
    (hD : D ≠ 0) (hw : w j₀ ≠ 0)
    (hμ : ∀ j a, D * ((if a = j then w j₀ else 0) - (if a = j₀ then w j else 0)) =
      ∑ n, μ j n * L n a)
    {x : Fin 7 → ℂ} (hL : ∀ n, lin (L n) x = 0) :
    x = (x j₀ / evalC (w j₀)) • fun j => evalC (w j) := by
  have hD' : evalC D ≠ 0 := (map_ne_zero_iff _ evalC_injective).mpr hD
  have hw' : evalC (w j₀) ≠ 0 := (map_ne_zero_iff _ evalC_injective).mpr hw
  funext j
  have key : evalC D * (evalC (w j₀) * x j - evalC (w j) * x j₀) = 0 := by
    have e : ∑ a, evalC (D * ((if a = j then w j₀ else 0) - (if a = j₀ then w j else 0))) * x a =
        ∑ n, evalC (μ j n) * lin (L n) x := by
      simp only [hμ, map_sum, map_mul, sum_mul, lin, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun n _ => ?_
      ring
    simp only [hL, mul_zero, sum_const_zero] at e
    rw [← e]
    simp only [map_mul, map_sub, apply_ite evalC, map_zero, mul_sub, sub_mul, sum_sub_distrib,
      mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    ring
  have : evalC (w j₀) * x j = evalC (w j) * x j₀ :=
    sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hD')
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination this

/-- `leaf` with the six forms listed. -/
theorem leaf6 {L₀ L₁ L₂ L₃ L₄ L₅ w : Fin 7 → K} {j₀ : Fin 7} {D : K} {μ : Fin 7 → Fin 6 → K}
    (hD : D ≠ 0) (hw : w j₀ ≠ 0)
    (hμ : ∀ j a, D * ((if a = j then w j₀ else 0) - (if a = j₀ then w j else 0)) =
      ∑ n, μ j n * (![L₀, L₁, L₂, L₃, L₄, L₅] : Fin 6 → Fin 7 → K) n a)
    {x : Fin 7 → ℂ} (h₀ : lin L₀ x = 0) (h₁ : lin L₁ x = 0) (h₂ : lin L₂ x = 0)
    (h₃ : lin L₃ x = 0) (h₄ : lin L₄ x = 0) (h₅ : lin L₅ x = 0) :
    x = (x j₀ / evalC (w j₀)) • fun j => evalC (w j) :=
  leaf hD hw hμ (fun n => by fin_cases n <;> simp [h₀, h₁, h₂, h₃, h₄, h₅])

/-- An empty leaf: the line through `w` meets the quadric `M` only at the origin. -/
theorem leaf_zero {M : Fin 7 → Fin 7 → K} {w : Fin 7 → K} (hM : ∑ i, ∑ j, M i j * (w i * w j) ≠ 0)
    {x : Fin 7 → ℂ} (c : ℂ) (hx : x = c • fun j => evalC (w j)) (hq : quad M x = 0) : x = 0 := by
  have e : quad M x = c ^ 2 * evalC (∑ i, ∑ j, M i j * (w i * w j)) := by
    simp only [hx, quad, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have hne : evalC (∑ i, ∑ j, M i j * (w i * w j)) ≠ 0 :=
    (map_ne_zero_iff _ evalC_injective).mpr hM
  rw [e] at hq
  have hc : c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    ((mul_eq_zero.mp hq).resolve_right hne)
  rw [hx, hc, zero_smul]

end Paper60.OpusBases.X60
