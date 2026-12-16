import CheckRibetComplete

/-! # The unit correction for arbitrary nebentypus

For both embeddings of a quadratic imaginary field the Hecke–Ribet
bijection counts the same newforms. At discriminant −3 or −4 the two
compatibility conditions on finite characters are disjoint, since
a unit distinguishes the embeddings. This gives a factor of two
without any assumption that the nebentypus is self-inverse.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace Paper60.OggPort.Scan
open NumberField Ideal CMBridgeWork CMBridgeWork.IdealCharacters
open CMBridgeWork.DimensionBridge TauCeti GlobalNumberFields
open scoped NumberField ComplexConjugate

noncomputable section

variable {K : Type} [Field K] [NumberField K] {N D : ℕ}

private theorem separate_units (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hex : D = 3 ∨ D = 4) :
    ∃ (τ : K →+* ℂ) (u : (𝓞 K)ˣ), arch σ u ≠ arch τ u := by
  obtain ⟨δ, hδ⟩ := Multiquadratic.exists_sq_eq_discr hK
  rw [hd] at hδ
  let τ : K →+* ℂ := (starRingEnd ℂ).comp σ
  have hn : σ δ ≠ τ δ := by
    intro he
    have him : (σ δ).im = 0 := by
      have hh := congrArg Complex.im he
      change (σ δ).im = (conj (σ δ)).im at hh
      rw [Complex.conj_im] at hh
      linarith
    have hh := congrArg σ hδ
    norm_num at hh
    have hr := congrArg Complex.re hh
    norm_num [pow_two, Complex.mul_re, him] at hr
    rcases hex with rfl | rfl <;> norm_num at hr <;> nlinarith
  suffices ∃ (x : K) (m : ℕ), 0 < m ∧ x ^ m = 1 ∧ σ x ≠ τ x by
    obtain ⟨x, m, hm, hx, hne⟩ := this
    let a : 𝓞 K := ⟨x, IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one)⟩
    have ha : a ^ m = 1 := by
      apply Subtype.ext
      exact hx
    have hu : IsUnit a := (isUnit_pow_iff hm.ne').mp (by rw [ha]; exact isUnit_one)
    exact ⟨τ, hu.unit, fun eq => hne (congrArg Units.val eq)⟩
  rcases hex with rfl | rfl
  · norm_num at hδ
    have h : ((δ - 1) / 2) ^ 2 + (δ - 1) / 2 + 1 = 0 := by
      linear_combination hδ / 4
    refine ⟨(δ - 1) / 2, 3, by decide, ?_, ?_⟩
    · linear_combination ((δ - 1) / 2 - 1) * h
    · intro he
      apply hn
      rw [show (2 : K) = 1 + 1 by norm_num] at he
      simp only [map_div₀, map_sub, map_one, map_add] at he
      linear_combination 2 * he
  · norm_num at hδ
    have h : (δ / 2) ^ 2 = -1 := by linear_combination hδ / 4
    refine ⟨δ / 2, 4, by decide, ?_, ?_⟩
    · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h]; norm_num
    · intro he
      apply hn
      rw [show (2 : K) = 1 + 1 by norm_num] at he
      simp only [map_div₀, map_one, map_add] at he
      linear_combination 2 * he

variable [NeZero N] {f : Ideal (𝓞 K)} (χ : (ZMod N)ˣ →* ℂˣ)

private theorem add_count (σ τ : K →+* ℂ) (u : (𝓞 K)ˣ) (hu : arch σ u ≠ arch τ u)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hdN : D ∣ N)
    (hf : f ≠ ⊥) (h : absNorm f ∣ N) :
    Nat.card (AtConductor σ f D χ) + Nat.card (AtConductor τ f D χ) ≤
      classNum D * Nat.card (Allowed h D χ) := by
  have hn : classNumber K = classNum D :=
    TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hd
  rw [count_with_units hf h hD hdN, count_with_units hf h hD hdN, hn, ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have := finite_allowed (D := D) hf h χ
  let A (ι : K →+* ℂ) := {ρ : Allowed h D χ // Compatible ι ρ.val}
  let j : A σ ⊕ A τ → Allowed h D χ := Sum.elim Subtype.val Subtype.val
  have hj : Function.Injective j := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · have hval : a.val = b.val := he
      exact (hu ((a.property u).symm.trans (hval ▸ b.property u))).elim
    · have hval : b.val = a.val := he.symm
      exact (hu ((b.property u).symm.trans (hval ▸ a.property u))).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective j hj

theorem twice_cmCount (hex : D = 3 ∨ D = 4)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hdN : D ∣ N)
    (M : {M : ℕ+ // (M : ℕ) ∣ N}) :
    2 * (cmCount N χ D M.val : ℤ) ≤ classNum D * idealSum N D χ M.val := by
  obtain ⟨K, _, _, σ, hK, hd⟩ := quadratic_field hD
  obtain ⟨τ, u, hu⟩ := separate_units σ hK hd hex
  let S : Shapes K N D := fun p =>
    Classical.choice (quadratic_shape hK hd (Nat.prime_of_mem_primeFactors p.property))
  have eq (ι : K →+* ℂ) : (cmCount N χ D M.val : ℤ) =
      ∑ a : atLevel N D M.val, (Nat.card (AtConductor ι (globalIdeal S a.val) D χ) : ℤ) := by
    erw [cmCount_eq, CMThetaForms.card_cmNewforms_eq hK hd (Ribet.heckeRibet ι hK hd) χ M.val M.2,
      decompose S ι χ M.2]
  rw [two_mul, eq σ]
  conv_lhs => rhs; rw [← eq σ, eq τ]
  rw [← Finset.sum_add_distrib, ideal_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have ha := (Finset.mem_filter.mp a.property).1
  have h : absNorm (globalIdeal S a.val) ∣ N := by
    rw [norm_tuple S ha]
    exact dvd_of_mul_left_dvd (dvd_of_mem_tuples (NeZero.ne N) hdN ha)
  rw [← local_product S ha hD hdN h χ]
  exact_mod_cast add_count χ σ τ u hu hK hd hD hdN (tuple_ne_zero S ha) h

theorem twice_by (hex : D = 3 ∨ D = 4)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hdN : D ∣ N) :
    2 * (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) ≤
      classNum D * ∏ p ∈ N.primeFactors, EFactor N D χ p := by
  rw [natCast_finrank_cmSubspaceBy, ← sum_card_divisors_mul_idealSum hdN χ,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun M _ => ?_
  rw [mul_left_comm, mul_left_comm (classNum D : ℤ)]
  exact mul_le_mul_of_nonneg_left (twice_cmCount χ hex hD hdN M) (by positivity)

#print axioms twice_cmCount
#print axioms twice_by

end
end Paper60.OggPort.Scan
