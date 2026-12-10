import Paper60.Congruence
import Paper60.CompactCurve
import Paper60.Exceptional108Work.Involution

/-! # `X₀(108)`: Harrison's involution, conditional on the analytic comparison

`CanonicalModel108` is exactly the analytic comparison that is **not** proved here: a canonical
model of the actual compact curve `Analytic.Curve (gammaDelta 108 ⊤)` by the ten cusp forms
`e₁,…,e₁₀` of Definition 4.2.  Given it, the algebra of `Quadrics.lean` and `Involution.lean`
produces a non-modular automorphism. -/

namespace Paper60

open TauCeti Exceptional108
open scoped Manifold MatrixGroups

/-- The actual compact curve `X₀(108)`. -/
abbrev X108 := Analytic.Curve (gammaDelta 108 ⊤)

/-- A modular automorphism sends cusps to cusps, so an automorphism sending some cusp to a
non-cusp is non-modular. -/
theorem not_isModular_of_cusp_to_noncusp {H : Subgroup SL(2, ℤ)} {u : Analytic.Aut H}
    (c : (Analytic.projectiveGroup H).CuspOrbit)
    (h : ∀ c' : (Analytic.projectiveGroup H).CuspOrbit,
      u (Subgroup.CompactifiedQuotient.ofCusp c) ≠ Subgroup.CompactifiedQuotient.ofCusp c') :
    ¬ Analytic.IsModular u := fun hu => by
  obtain ⟨c', hc'⟩ := Analytic.modular_preserves_cusps hu c
  exact h c' hc'

/-- **The missing analytic comparison.**  A canonical model of the actual curve `X₀(108)` in
`ℙ⁹`: an injective map `ι` onto the common zero locus of Harrison's 28 quadrics (with the
cusp `∞` at `(1:1:1:1:1:0:1:1:1:1)` and all cusps in the hyperplane `x₆ = 0`) through which every
projective linear automorphism preserving the image lifts to a biholomorphism of the curve.
Each field is a statement about the modular forms `e₁,…,e₁₀` on `Γ₀(108)`. -/
structure CanonicalModel108 where
  ι : X108 → Projectivization ℂ (Fin 10 → ℂ)
  injective : Function.Injective ι
  range_subset : ∀ x, ∃ (v : Fin 10 → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = ι x ∧ v ∈ variety
  variety_subset : ∀ (v : Fin 10 → ℂ) (hv : v ≠ 0), v ∈ variety →
    ∃ x, ι x = Projectivization.mk ℂ v hv
  cusp_infty : ∃ (c : (Analytic.projectiveGroup (gammaDelta 108 ⊤)).CuspOrbit)
    (hv : (cuspInfty : Fin 10 → ℂ) ≠ 0),
      ι (Subgroup.CompactifiedQuotient.ofCusp c) = Projectivization.mk ℂ cuspInfty hv
  cusps_coord : ∀ c : (Analytic.projectiveGroup (gammaDelta 108 ⊤)).CuspOrbit,
    ∃ (v : Fin 10 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv = ι (Subgroup.CompactifiedQuotient.ofCusp c) ∧ v 5 = 0
  lift : ∀ A : (Fin 10 → ℂ) ≃ₗ[ℂ] (Fin 10 → ℂ),
    (∀ x, ∃ y, ι y = Projectivization.map (A : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ)) A.injective (ι x)) →
    ∃ u : Analytic.Aut (gammaDelta 108 ⊤),
      ∀ x, ι (u x) = Projectivization.map (A : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ)) A.injective (ι x)

/-- Harrison's Theorem 4.4, given the analytic comparison. -/
theorem exists_nonmodular_gamma0_108_of_model (M : CanonicalModel108) :
    ∃ u : Analytic.Aut (gammaDelta 108 ⊤), ¬ Analytic.IsModular u := by
  -- `z = √3 i`, `c = 2^(1/3)`
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = -3 := ⟨Complex.I * (Real.sqrt 3 : ℝ), by
    rw [mul_pow, Complex.I_sq]
    have : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow]; simp
    rw [this]; ring⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 3 = 2 :=
    ⟨((2 : ℝ) ^ ((1 : ℝ) / 3) : ℝ), by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num⟩
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  let A := sigmaLE hz hc
  have hA : ∀ x, ∃ y, M.ι y =
      Projectivization.map (A : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ)) A.injective (M.ι x) := by
    intro x
    obtain ⟨v, hv, hvx, hvar⟩ := M.range_subset x
    have hσv : sigma z c v ∈ variety := sigma_mem_variety hz hc hvar
    have hσv0 : sigma z c v ≠ 0 := fun h0 => hv (A.injective (by
      rw [map_zero]; exact (sigmaLE_apply hz hc v).trans h0))
    obtain ⟨y, hy⟩ := M.variety_subset _ hσv0 hσv
    refine ⟨y, hy.trans ?_⟩
    rw [← hvx, Projectivization.map_mk]
    rfl
  obtain ⟨u, hu⟩ := M.lift A hA
  refine ⟨u, ?_⟩
  obtain ⟨c0, hinf, hc0'⟩ := M.cusp_infty
  apply not_isModular_of_cusp_to_noncusp c0
  intro c' heq
  obtain ⟨v, hv, hvc, hv5⟩ := M.cusps_coord c'
  have h1 : M.ι (u (Subgroup.CompactifiedQuotient.ofCusp c0)) =
      Projectivization.mk ℂ (sigma z c cuspInfty)
        (fun h0 => by
          have := sigma_infty_coord_five_ne hz0 hc0
          simp [h0] at this) := by
    rw [hu, hc0', Projectivization.map_mk]
    rfl
  rw [heq, ← hvc] at h1
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp h1
  have h5 : v 5 = (a : ℂ) * sigma z c cuspInfty 5 := by
    rw [← ha]; rfl
  rw [hv5] at h5
  exact sigma_infty_coord_five_ne hz0 hc0 ((mul_eq_zero.mp h5.symm).resolve_left a.ne_zero)

#print axioms exists_nonmodular_gamma0_108_of_model

end Paper60
