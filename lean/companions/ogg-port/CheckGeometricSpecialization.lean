import CheckSpecializationInjective
import Definitions.Def_ModularCurve_QExpCoeffSemilinearAut
import Theorems.Thm_ValuationSubring_nonempty_residueField_ringEquiv_algebraicClosure_zmod_of_liesOverPrime

/-! Transport the specialization homomorphism to a fixed algebraic closure of
the prime field, so the resulting order tests do not depend on a valuation. -/

set_option autoImplicit false

namespace Paper60.Specialization

open ModularCurve

noncomputable section

variable (N : ℕ) (Δ : Subgroup (ZMod N)ˣ)
local notation "Γ" => CohCarrier.GammaH N Δ

section Transport

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)
local notation "X" => xHFunctionFieldC K N Δ
local notation "Y" => xHFunctionFieldC E N Δ

/-- Apply an isomorphism of coefficient fields to every Laurent coefficient. -/
def coeffFieldEquiv : X ≃+* Y where
  toFun x := ⟨coeffMap e.toRingHom x, coeffMap_mem_qExpFunctionFieldC_of_mem e.toRingHom Γ x.2⟩
  invFun x := ⟨coeffMap e.symm.toRingHom x,
    coeffMap_mem_qExpFunctionFieldC_of_mem e.symm.toRingHom Γ x.2⟩
  left_inv x := Subtype.ext (by
    change coeffMap e.symm.toRingHom (coeffMap e.toRingHom (x : LaurentSeries K)) = (x : LaurentSeries K)
    rw [coeffMap_coeffMap,
      coeffMap_congr (g := RingHom.id K) (RingHom.ext fun a => e.symm_apply_apply a) _, coeffMap_id])
  right_inv x := Subtype.ext (by
    change coeffMap e.toRingHom (coeffMap e.symm.toRingHom (x : LaurentSeries E)) = (x : LaurentSeries E)
    rw [coeffMap_coeffMap,
      coeffMap_congr (g := RingHom.id E) (RingHom.ext fun a => e.apply_symm_apply a) _, coeffMap_id])
  map_mul' x y := Subtype.ext (map_mul (coeffMap e.toRingHom) (x : LaurentSeries K) y)
  map_add' x y := Subtype.ext (map_add (coeffMap e.toRingHom) (x : LaurentSeries K) y)

theorem coeffFieldEquiv_constant (x : K) :
    coeffFieldEquiv N Δ e (algebraMap K X x) = algebraMap E Y (e x) := by
  apply Subtype.ext
  change coeffMap e.toRingHom (algebraMap K (LaurentSeries K) x) =
    algebraMap E (LaurentSeries E) (e x)
  rw [algebraMap_laurentSeries_eq_single, algebraMap_laurentSeries_eq_single, coeffMap_single]
  rfl

/-- Transport automorphisms by conjugation. In particular the target
automorphisms fix the entire new constant field. -/
def coeffAutHom : (X ≃ₐ[K] X) →* (Y ≃ₐ[E] Y) where
  toFun a := {
    (coeffFieldEquiv N Δ e).symm.trans (a.toRingEquiv.trans (coeffFieldEquiv N Δ e)) with
    commutes' := by
      intro c
      obtain ⟨x, rfl⟩ := e.surjective c
      change coeffFieldEquiv N Δ e (a ((coeffFieldEquiv N Δ e).symm (algebraMap E Y (e x)))) =
        algebraMap E Y (e x)
      rw [← coeffFieldEquiv_constant, RingEquiv.symm_apply_apply, AlgEquiv.commutes] }
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact (coeffFieldEquiv N Δ e).apply_symm_apply x
  map_mul' a b := by
    apply AlgEquiv.ext
    intro x
    let r := coeffFieldEquiv N Δ e
    change r (a (b (r.symm x))) = r (a (r.symm (r (b (r.symm x)))))
    rw [RingEquiv.symm_apply_apply]

theorem coeffAutHom_injective : Function.Injective (coeffAutHom N Δ e) := by
  intro a b hab
  apply AlgEquiv.ext
  intro x
  let r := coeffFieldEquiv N Δ e
  have he := DFunLike.congr_fun hab (r x)
  change r (a (r.symm (r x))) = r (b (r.symm (r x))) at he
  rw [RingEquiv.symm_apply_apply] at he
  exact r.injective he

end Transport

variable [NeZero N] {ℓ : ℕ} [Fact ℓ.Prime]
local notation "ℚbar" => AlgebraicClosure ℚ
local notation "𝔽bar" => AlgebraicClosure (ZMod ℓ)
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Fs" => xHFunctionFieldC 𝔽bar N Δ

/-- The good-reduction injection in Section 8, over the two indicated
algebraic closures and for every intermediate subgroup. -/
theorem exists_geometric_specialization (hℓ : ¬ ℓ ∣ N)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) :
    ∃ r : (Fa ≃ₐ[ℚbar] Fa) →* (Fs ≃ₐ[𝔽bar] Fs), Function.Injective r := by
  obtain ⟨A, hA⟩ := ValuationSubring.exists_liesOverPrime_algebraicClosure_rat ⟨ℓ, Fact.out⟩
  change A.LiesOverPrime ℓ at hA
  obtain ⟨e⟩ := ValuationSubring.nonempty_residueField_ringEquiv_algebraicClosure_zmod_of_liesOverPrime A hA
  let r := specialization N Δ hℓ A hA (by rw [genusFF_eq_analyticGenus]; omega)
  exact ⟨(coeffAutHom N Δ e).comp r,
    (coeffAutHom_injective N Δ e).comp (specialization_injective N Δ hℓ A hA hg)⟩

/-- Exact divisibility test for the geometric automorphism orders. -/
theorem geometric_aut_card_dvd (hℓ : ¬ ℓ ∣ N) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) :
    Nat.card (Fa ≃ₐ[ℚbar] Fa) ∣ Nat.card (Fs ≃ₐ[𝔽bar] Fs) := by
  obtain ⟨r, hr⟩ := exists_geometric_specialization N Δ hℓ hg
  exact Subgroup.card_dvd_of_injective r hr

/-- If the geometric special-fibre order and the order of an exhibited finite
subgroup agree, that subgroup exhausts the generic automorphism group. A
positive cardinal rules out the infinite-group convention for Nat.card. -/
theorem geometric_aut_exhaustion (hℓ : ¬ ℓ ∣ N) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (B : Subgroup (Fa ≃ₐ[ℚbar] Fa)) [Finite B]
    (hcount : Nat.card (Fs ≃ₐ[𝔽bar] Fs) = Nat.card B) :
    B = ⊤ ∧ Nat.card (Fa ≃ₐ[ℚbar] Fa) = Nat.card B := by
  have hdiv := geometric_aut_card_dvd N Δ hℓ hg
  rw [hcount] at hdiv
  have hpos : 0 < Nat.card B := Nat.card_pos
  have : Finite (Fa ≃ₐ[ℚbar] Fa) :=
    Nat.finite_of_card_ne_zero (ne_of_gt (Nat.pos_of_dvd_of_pos hdiv hpos))
  have heq := le_antisymm (Nat.le_of_dvd hpos hdiv) (Subgroup.card_le_card_group B)
  exact ⟨Subgroup.eq_top_of_card_eq B heq.symm, heq⟩

#print axioms coeffFieldEquiv
#print axioms coeffAutHom
#print axioms coeffAutHom_injective
#print axioms exists_geometric_specialization
#print axioms geometric_aut_card_dvd
#print axioms geometric_aut_exhaustion

end
end Paper60.Specialization
