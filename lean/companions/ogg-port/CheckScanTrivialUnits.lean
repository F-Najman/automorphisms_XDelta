import CheckRibetComplete

/-! # The additional unit condition in the two exceptional fields

For trivial nebentypus, inversion preserves the quadratic character
prescribed on rational integers. A unit whose square is nontrivial
separates the finite parts of Hecke characters from all their inverses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paper60.OggPort.Trivial
open NumberField Ideal CMBridgeWork CMBridgeWork.IdealCharacters
open CMBridgeWork.DimensionBridge TauCeti GlobalNumberFields
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K] {N D : ℕ}

private theorem exceptional_unit (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hex : D = 3 ∨ D = 4) :
    ∃ u : (𝓞 K)ˣ, u ≠ u⁻¹ := by
  obtain ⟨δ,hδ⟩ := Multiquadratic.exists_sq_eq_discr hK
  rw [hd] at hδ
  suffices ∃ (x : K) (m : ℕ), 0 < m ∧ x ^ m = 1 ∧ x ^ 2 ≠ 1 by
    obtain ⟨x, m, hm, hx, hn⟩ := this
    let a : 𝓞 K := ⟨x, IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one)⟩
    have ha : a ^ m = 1 := by
      apply Subtype.ext
      exact hx
    have hu : IsUnit a := (isUnit_pow_iff hm.ne').mp (by rw [ha]; exact isUnit_one)
    refine ⟨hu.unit, fun he => hn ?_⟩
    have he' : hu.unit * hu.unit = 1 := (congrArg (· * hu.unit) he).trans (inv_mul_cancel _)

    have : a * a = 1 := congrArg Units.val he'
    rw [pow_two]
    exact congrArg Subtype.val this
  rcases hex with rfl | rfl
  · norm_num at hδ
    let x := (δ - 1) / 2
    have h : x ^ 2 + x + 1 = 0 := by
      unfold x
      linear_combination hδ / 4
    refine ⟨x, 3, by decide, ?_, ?_⟩
    · linear_combination (x - 1) * h
    · intro he
      have hh : x = -2 := by linear_combination h - he
      rw [hh] at he
      norm_num at he
  · norm_num at hδ
    have h : (δ / 2) ^ 2 = -1 := by linear_combination hδ / 4
    refine ⟨δ / 2, 4, by decide, ?_, ?_⟩
    · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h]
      norm_num
    · rw [h]; norm_num

variable [NeZero N] {f : Ideal (𝓞 K)}

private theorem allowed_inv (h : absNorm f ∣ N)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hd : D ∣ N)
    (ρ : Allowed h D 1) : Exact ρ.val⁻¹ ∧ (ρ.val⁻¹).comp (integers h) =
      (epsChar N D).toUnitHom / 1 := by
  refine ⟨(exact_inv _).mpr ρ.property.1, ?_⟩
  change (ρ.val.comp (integers h))⁻¹ = _
  rw [ρ.property.2, inverse_target hD hd, target]
  simp

private theorem card_allowed_unit (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hex : D = 3 ∨ D = 4)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hdN : D ∣ N)
    (hf : f ≠ ⊥) (h : absNorm f ∣ N) :
    2 * Nat.card {ρ : Allowed h D 1 // Compatible σ ρ.val} ≤ Nat.card (Allowed h D 1) := by
  have := finite_allowed (D := D) hf h 1
  obtain ⟨u, hu⟩ := exceptional_unit hK hd hex
  have hu' : arch σ u ≠ (arch σ u)⁻¹ := by
    rw [← map_inv]
    intro he
    exact hu (Units.ext (Subtype.ext (σ.injective (congrArg Units.val he))))
  let X := {ρ : Allowed h D 1 // Compatible σ ρ.val}
  let j : Bool × X → Allowed h D 1 := fun ⟨b, ρ⟩ =>
    if b then ρ.val else ⟨ρ.val.val⁻¹, allowed_inv h hD hdN ρ.val⟩
  have hj : Function.Injective j := by
    rintro ⟨b, ρ⟩ ⟨c, η⟩ he
    have hval := congrArg Subtype.val he
    have hv := DFunLike.congr_fun hval (red f u)
    cases b <;> cases c <;> simp only [j, Bool.false_eq_true, ↓reduceIte,
      MonoidHom.inv_apply, ρ.property u, η.property u] at hval hv
    · exact Prod.ext rfl (Subtype.ext (Subtype.ext (inv_injective hval)))
    · exact (hu' hv.symm).elim
    · exact (hu' hv).elim
    · exact Prod.ext rfl (Subtype.ext (Subtype.ext hval))
  simpa only [Nat.card_prod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; rfl] using Nat.card_le_card_of_injective j hj

private theorem twice_count (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hex : D = 3 ∨ D = 4)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hdN : D ∣ N)
    (hf : f ≠ ⊥) (h : absNorm f ∣ N) :
    2 * Nat.card (AtConductor σ f D (1 : (ZMod N)ˣ →* ℂˣ)) ≤
      classNum D * Nat.card (Allowed h D 1) := by
  have hn : classNumber K = classNum D :=
    TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hd
  rw [count_with_units hf h hD hdN, hn, mul_left_comm]
  exact Nat.mul_le_mul_left _ (card_allowed_unit σ hK hd hex hD hdN hf h)

/-- For discriminants −3 and −4 the extra unit halves the bound at
each primitive level inducing the trivial character. -/
theorem twice_cmCount (hex : D = 3 ∨ D = 4)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hdN : D ∣ N)
    (M : {M : ℕ+ // (M : ℕ) ∣ N}) :
    2 * (cmCount N 1 D M.val : ℤ) ≤ classNum D * idealSum N D 1 M.val := by
  obtain ⟨K, _, _, σ, hK, hd⟩ := quadratic_field hD
  let S : Shapes K N D := fun p =>
    Classical.choice (quadratic_shape hK hd (Nat.prime_of_mem_primeFactors p.property))
  erw [cmCount_eq, CMThetaForms.card_cmNewforms_eq hK hd (Ribet.heckeRibet σ hK hd) 1 M.val M.2,
    decompose S σ 1 M.2, ideal_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have ha := (Finset.mem_filter.mp a.property).1
  have h : absNorm (globalIdeal S a.val) ∣ N := by
    rw [norm_tuple S ha]
    exact dvd_of_mul_left_dvd (dvd_of_mem_tuples (NeZero.ne N) hdN ha)
  rw [← local_product S ha hD hdN h 1]
  exact_mod_cast twice_count σ hK hd hex hD hdN (tuple_ne_zero S ha) h

/-- The factor of two survives summing over all degeneracy divisors. -/
theorem twice_by (hex : D = 3 ∨ D = 4)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hdN : D ∣ N) :
    2 * (Module.finrank ℂ (cmSubspaceBy N 1 D) : ℤ) ≤
      classNum D * ∏ p ∈ N.primeFactors, EFactor N D 1 p := by
  rw [natCast_finrank_cmSubspaceBy, ← sum_card_divisors_mul_idealSum hdN 1,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun M _ => ?_
  rw [mul_left_comm, mul_left_comm (classNum D : ℤ)]
  exact mul_le_mul_of_nonneg_left (twice_cmCount hex hD hdN M) (by positivity)

#print axioms twice_by
end
end Paper60.OggPort.Trivial
