import Paper60.NextCountsWork.Quartic

/-! # Fibres of the quartic invariant

With `F^S = ℂ(t)` and `φ = p(t)` a `K`-invariant quartic (`Quartic.lean`), let `P` be a place
over `t = τ` with nontrivial `S`-stabilizer, and suppose some `K`-translate `P' = k P` has trivial
`S`-stabilizer.  Then `p'(τ) ≠ 0`, and `p(τ)` is a critical value of `p`
(`fiber_conditions`).  The proof compares `ord_P(φ - p(τ)) = #Stab_S(P) · mult_τ` with
`ord_{P'}(φ - p(τ)) = mult_c` at the point `c = t(P') ≠ τ`, and uses `mult_τ + mult_c ≤ 4`.
-/

namespace Paper60.Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction IntermediateField Polynomial
open scoped IntermediateField

local notation "Gal" => CoverField ≃ₐ[ℂ] CoverField

theorem rootMultiplicity_add_le (r : ℂ[X]) {a b : ℂ} (hab : a ≠ b) :
    rootMultiplicity a r + rootMultiplicity b r ≤ r.natDegree := by
  classical
  refine le_trans ?_ (card_roots' r)
  have hle : Multiset.replicate (rootMultiplicity a r) a +
      Multiset.replicate (rootMultiplicity b r) b ≤ r.roots := by
    rw [Multiset.le_iff_count]
    intro x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate, count_roots]
    by_cases hxa : a = x
    · subst hxa
      simp [Ne.symm hab]
    · by_cases hxb : b = x
      · subst hxb
        simp [hxa]
      · simp [hxa, hxb]
  simpa using Multiset.card_le_card hle

section

variable (G : Subgroup Gal) [Finite G]

/-- At a place where a generator `t` of `F^G` has no pole, `t` takes a value. -/
theorem exists_value {t : CoverField} (ht : Transcendental ℂ t) (hE : fixedField G = ℂ⟮t⟯)
    (P : Place ℂ CoverField) (h : 0 ≤ P.ord t) :
    ∃ c : ℂ, 0 < P.ord (t - algebraMap ℂ CoverField c) := by
  classical
  set e := ratEquiv G ht hE
  set R := (P.restrict ℂ (fixedField G)).map e.symm
  have hRe : P.restrict ℂ (fixedField G) = R.map e := (Place.map_map_symm _ _).symm
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible R with hR | ⟨q, hq, hR⟩
  · exfalso
    rw [hR] at hRe
    have h1 := ord_aeval_infty G ht hE P hRe X
    simp only [aeval_X, natDegree_X, Nat.cast_one, mul_one] at h1
    have h2 : 0 < Nat.card {g : G // P.map (g : Gal) = P} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨1, Place.map_refl P⟩⟩, inferInstance⟩
    omega
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_pos_of_irreducible hq).ne'
    have hassoc : Associated (X - C c) q :=
      (irreducible_X_sub_C c).associated_of_dvd hq (dvd_iff_isRoot.mpr hc)
    have hR' : R = Place.adicOfIrreducible (irreducible_X_sub_C c) := by
      rw [hR]; exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq _).mpr hassoc.symm
    rw [hR'] at hRe
    refine ⟨c, ?_⟩
    have h1 := ord_aeval_adic G ht hE P c hRe (X - C c) (X_sub_C_ne_zero c)
    rw [rootMultiplicity_X_sub_C_self] at h1
    simp only [map_sub, aeval_X, aeval_C] at h1
    have h2 : 0 < Nat.card {g : G // P.map (g : Gal) = P} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨1, Place.map_refl P⟩⟩, inferInstance⟩
    rw [h1]
    push_cast
    omega

end

section

variable {S K : Subgroup Gal} [Finite S]

/-- **Fibre conditions for the quartic.** -/
theorem fiber_conditions {t : CoverField} (ht : Transcendental ℂ t) (hE : fixedField S = ℂ⟮t⟯)
    (p : ℂ[X]) (hp4 : p.natDegree = 4) (hinv : ∀ k : K, (k : Gal) (aeval t p) = aeval t p)
    (P : Place ℂ CoverField) (τ : ℂ) (hτ : 0 < P.ord (t - algebraMap ℂ CoverField τ))
    (hns : ∃ s : S, s ≠ 1 ∧ P.map (s : Gal) = P) (k : K)
    (hk : ∀ s : S, (P.map (k : Gal)).map (s : Gal) = P.map (k : Gal) → s = 1) :
    (derivative p).eval τ ≠ 0 ∧
      ∃ c : ℂ, (derivative p).eval c = 0 ∧ p.eval c = p.eval τ := by
  classical
  set B := p.eval τ
  set r := p - C B with hr
  have hrdeg : r.natDegree = 4 := by rw [hr, natDegree_sub_C, hp4]
  have hr0 : r ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hrdeg; omega
  have hderiv : derivative r = derivative p := by rw [hr, derivative_sub, derivative_C, sub_zero]
  have hrτ : r.IsRoot τ := by simp [hr, B]
  obtain ⟨-, hresP⟩ := ord_sub_eq_card S ht hE P τ hτ
  have hordP := ord_aeval_adic S ht hE P τ hresP r hr0
  have hn : 2 ≤ Nat.card {g : S // P.map (g : Gal) = P} := by
    obtain ⟨s, hs1, hs⟩ := hns
    have : Nontrivial {g : S // P.map (g : Gal) = P} :=
      ⟨⟨⟨1, Place.map_refl P⟩, ⟨s, hs⟩, fun h ↦ hs1 (congrArg Subtype.val h).symm⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  set n := Nat.card {g : S // P.map (g : Gal) = P}
  set m := rootMultiplicity τ r
  have hm : 0 < m := (rootMultiplicity_pos hr0).mpr hrτ
  -- `k` preserves `r(t) = φ - B`
  set P' := P.map (k : Gal)
  have hrt : aeval t r = aeval t p - algebraMap ℂ CoverField B := by
    simp [hr, Polynomial.algebraMap_apply]
  have hordP' : P'.ord (aeval t r) = P.ord (aeval t r) := by
    rw [Place.ord_map, ← AlgEquiv.aut_inv, ← Subgroup.coe_inv, hrt, map_sub, AlgEquiv.commutes,
      hinv]
  -- `P'` is not a pole of `t`
  have hP'0 : 0 ≤ P'.ord t := by
    by_contra hneg
    push_neg at hneg
    obtain ⟨-, hres'⟩ := ord_eq_neg_card S ht hE P' hneg
    have h1 := ord_aeval_infty S ht hE P' hres' r
    rw [hordP', hordP] at h1
    have : (0 : ℤ) < n * m := by exact_mod_cast Nat.mul_pos (by omega) hm
    have h2 : (0 : ℤ) ≤ (Nat.card {g : S // P'.map (g : Gal) = P'} : ℤ) * r.natDegree := by
      positivity
    omega
  obtain ⟨c, hc⟩ := exists_value S ht hE P' hP'0
  obtain ⟨-, hresP'⟩ := ord_sub_eq_card S ht hE P' c hc
  have hordc := ord_aeval_adic S ht hE P' c hresP' r hr0
  have htriv : Nat.card {g : S // P'.map (g : Gal) = P'} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨1, Place.map_refl P'⟩, fun x ↦ Subtype.ext ((hk x.1 x.2).trans rfl)⟩
  rw [htriv, hordP', hordP] at hordc
  set m' := rootMultiplicity c r
  have hmm : m' = n * m := by
    have : ((n * m : ℕ) : ℤ) = ((1 * m' : ℕ) : ℤ) := by push_cast; exact hordc
    omega
  -- `c ≠ τ`
  have hcτ : c ≠ τ := by
    rintro rfl
    obtain ⟨s₁, hs₁⟩ := exists_conj_of_restrict_eq S (hresP.trans hresP'.symm)
    obtain ⟨s, hs1, hs⟩ := hns
    have hfix : P'.map ((s₁ * s * s₁⁻¹ : S) : Gal) = P' := by
      rw [hs₁, ← place_map_mul, ← Subgroup.coe_mul, inv_mul_cancel_right, Subgroup.coe_mul,
        place_map_mul, hs]
    have h1 := hk _ hfix
    rw [mul_inv_eq_one, mul_eq_left] at h1
    exact hs1 h1
  have hsum := rootMultiplicity_add_le r hcτ.symm
  rw [hrdeg] at hsum
  have hnm : 2 * m ≤ n * m := Nat.mul_le_mul_right m hn
  have hm1 : m = 1 := by omega
  refine ⟨fun h ↦ ?_, c, ?_⟩
  · have : 1 < m := (one_lt_rootMultiplicity_iff_isRoot hr0).mpr ⟨hrτ, by
      rw [hderiv]; exact h⟩
    omega
  · have h2 : 1 < m' := by omega
    obtain ⟨h3, h4⟩ := (one_lt_rootMultiplicity_iff_isRoot hr0).mp h2
    rw [hderiv] at h4
    refine ⟨h4, ?_⟩
    have : (p - C B).eval c = 0 := h3
    rw [eval_sub, eval_C, sub_eq_zero] at this
    exact this

end

end Paper60.Level37

#print axioms Paper60.Level37.rootMultiplicity_add_le
#print axioms Paper60.Level37.exists_value
#print axioms Paper60.Level37.fiber_conditions
