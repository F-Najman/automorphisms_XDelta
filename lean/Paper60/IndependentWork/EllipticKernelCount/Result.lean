import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Counting cyclic subgroups of order `ℓⁿ` of an elliptic curve (Lemma 5.4(a), non-CM)

Manuscript revision `395e542`, §5, proof of Lemma 5.4 (`lem:descending`, removed in `71261d1`): for
`E/ℚ̄` without CM "all the `(ℓ+1)ℓ^{n-1}` cyclic subgroups of order `ℓⁿ` are descending", which
gives (a).

* `card_cyclicSubgroupsOfCard_mul_totient` (any group): `#{cyclic C, #C = m} · φ(m) = #{ord g = m}`.
* `card_addOrderOf_eq_prime_pow_succ` (any abelian group): `#{ord g = ℓ^{k+1}} = #A[ℓ^{k+1}] - #A[ℓ^k]`.
* `card_cyclicSubgroupsOfCard_of_torsion`: if `#A[ℓ^j] = ℓ^{2j}` for `j = k, k+1`, the count of
  cyclic subgroups of order `ℓ^{k+1}` is `(ℓ+1)ℓ^k`.
* `card_cyclicSubgroupsOfCard_ellipticCurve`: on `E(K)`, `K` separably closed, `ℓ ≠ char K`, via
  Tau Ceti's `WeierstrassCurve.natCard_torsionBy` (`#E[N] = N²`). The torsion realization is
  therefore proved upstream, not assumed. -/

namespace Paper60.IndependentWork.EllipticKernelCount

open AddSubgroup

/-- The set of cyclic subgroups of order `m` of an additive group. -/
def cyclicSubgroupsOfCard (G : Type*) [AddGroup G] (m : ℕ) : Set (AddSubgroup G) :=
  {C | IsAddCyclic C ∧ Nat.card C = m}

section Group

variable {G : Type*} [AddGroup G]

/-- In a cyclic subgroup of order `m > 0`, every element of order `m` generates it. -/
theorem zmultiples_eq_of_mem {m : ℕ} (hm : 0 < m) {C : AddSubgroup G}
    (hC : C ∈ cyclicSubgroupsOfCard G m) {g : G} (hg : g ∈ C) (hord : addOrderOf g = m) :
    zmultiples g = C := by
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [hC.2]; omega)
  refine AddSubgroup.eq_of_le_of_card_ge (zmultiples_le_of_mem hg) ?_
  rw [Nat.card_zmultiples, hord, hC.2]

theorem zmultiples_mem_cyclicSubgroupsOfCard {m : ℕ} {g : G} (hg : addOrderOf g = m) :
    zmultiples g ∈ cyclicSubgroupsOfCard G m :=
  ⟨inferInstance, by rw [Nat.card_zmultiples, hg]⟩

/-- **Generators versus cyclic subgroups**: `#{cyclic C ≤ G, #C = m} · φ(m) = #{g ∈ G, ord g = m}`,
whenever the right side is finite and `m > 0`. -/
theorem card_cyclicSubgroupsOfCard_mul_totient {m : ℕ} (hm : 0 < m)
    [Finite {g : G // addOrderOf g = m}] :
    Nat.card (cyclicSubgroupsOfCard G m) * m.totient = Nat.card {g : G // addOrderOf g = m} := by
  classical
  let S := {g : G // addOrderOf g = m}
  let T := ↥(cyclicSubgroupsOfCard G m)
  let f : S → T := fun g => ⟨zmultiples g.1, zmultiples_mem_cyclicSubgroupsOfCard g.2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨C, hC⟩
    have := hC.1
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := C)
    have hord : addOrderOf (g : G) = m := by
      rw [AddSubgroup.addOrderOf_coe, addOrderOf_eq_card_of_forall_mem_zmultiples hg, hC.2]
    exact ⟨⟨g, hord⟩, Subtype.ext (zmultiples_eq_of_mem hm hC g.2 hord)⟩
  have : Finite T := Finite.of_surjective f hsurj
  have : Fintype T := Fintype.ofFinite T
  have hfib : ∀ C : T, Nat.card {g : S // f g = C} = m.totient := by
    rintro ⟨C, hC⟩
    have : Finite C := Nat.finite_of_card_ne_zero (by rw [hC.2]; omega)
    have : Fintype C := Fintype.ofFinite C
    have := hC.1
    let e : {g : S // f g = ⟨C, hC⟩} ≃ {x : C // addOrderOf x = m} :=
      { toFun := fun g => ⟨⟨g.1.1, by
            have h := congrArg Subtype.val g.2
            simp only [f] at h
            have hm := mem_zmultiples (g.1.1 : G)
            rw [h] at hm
            exact hm⟩, by
              rw [← AddSubgroup.addOrderOf_coe]; exact g.1.2⟩
        invFun := fun x => ⟨⟨x.1.1, by rw [AddSubgroup.addOrderOf_coe]; exact x.2⟩,
          Subtype.ext (zmultiples_eq_of_mem hm hC x.1.2
            (by rw [AddSubgroup.addOrderOf_coe]; exact x.2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply IsAddCyclic.card_addOrderOf_eq_totient
    rw [← Nat.card_eq_fintype_card, hC.2]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

end Group

section Abelian

variable {A : Type*} [AddCommGroup A]

/-- Elements of order exactly `ℓ^{k+1}` are `A[ℓ^{k+1}] ∖ A[ℓ^k]`. -/
theorem addOrderOf_eq_prime_pow_succ_iff {ℓ k : ℕ} (hℓ : ℓ.Prime) (g : A) :
    addOrderOf g = ℓ ^ (k + 1) ↔
      g ∈ torsionBy A ((ℓ ^ (k + 1) : ℕ) : ℤ) ∧ g ∉ torsionBy A ((ℓ ^ k : ℕ) : ℤ) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [torsionBy.nsmul_iff, torsionBy.nsmul_iff]
  constructor
  · intro h
    refine ⟨h ▸ addOrderOf_nsmul_eq_zero g, fun h0 => ?_⟩
    have := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [h, Nat.pow_dvd_pow_iff_le_right hℓ.one_lt] at this
    omega
  · rintro ⟨h1, h2⟩
    exact addOrderOf_eq_prime_pow h2 h1

/-- `#{g : ord g = ℓ^{k+1}} = #A[ℓ^{k+1}] - #A[ℓ^k]`, when `A[ℓ^k]` is finite. -/
theorem card_addOrderOf_eq_prime_pow_succ {ℓ k : ℕ} (hℓ : ℓ.Prime)
    (hfin : Finite (torsionBy A ((ℓ ^ k : ℕ) : ℤ))) :
    Nat.card {g : A // addOrderOf g = ℓ ^ (k + 1)} =
      Nat.card (torsionBy A ((ℓ ^ (k + 1) : ℕ) : ℤ)) -
        Nat.card (torsionBy A ((ℓ ^ k : ℕ) : ℤ)) := by
  have hset : {g : A | addOrderOf g = ℓ ^ (k + 1)} =
      (torsionBy A ((ℓ ^ (k + 1) : ℕ) : ℤ) : Set A) \ (torsionBy A ((ℓ ^ k : ℕ) : ℤ) : Set A) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe]
    exact addOrderOf_eq_prime_pow_succ_iff hℓ g
  have hsub : (torsionBy A ((ℓ ^ k : ℕ) : ℤ) : Set A) ⊆ torsionBy A ((ℓ ^ (k + 1) : ℕ) : ℤ) := by
    intro g hg
    simp only [SetLike.mem_coe, torsionBy.nsmul_iff] at hg ⊢
    rw [pow_succ', mul_nsmul', hg, nsmul_zero]
  have h := Set.ncard_sdiff hsub (Set.toFinite _)
  rw [← hset] at h
  rw [← Nat.card_coe_set_eq] at h
  exact h

/-- Every subgroup of order `m > 0` lies in the `m`-torsion. -/
theorem le_torsionBy_of_card {m : ℕ} {C : AddSubgroup A} (hC : Nat.card C = m) (hm : 0 < m) :
    C ≤ torsionBy A (m : ℤ) := by
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [hC]; omega)
  intro g hg
  rw [torsionBy.nsmul_iff, ← hC]
  have := card_nsmul_eq_zero' (G := C) (x := ⟨g, hg⟩)
  exact congrArg Subtype.val this

/-- **Abstract count.** If `#A[ℓ^{k+1}] = ℓ^{2(k+1)}` and `#A[ℓ^k] = ℓ^{2k}` (as for `A = (ℤ/ℓⁿ)²`
or an elliptic curve away from the characteristic), then `A` has exactly `(ℓ+1)ℓ^k` cyclic
subgroups of order `ℓ^{k+1}`. -/
theorem card_cyclicSubgroupsOfCard_of_torsion {ℓ k : ℕ} (hℓ : ℓ.Prime)
    (h1 : Nat.card (torsionBy A ((ℓ ^ (k + 1) : ℕ) : ℤ)) = (ℓ ^ (k + 1)) ^ 2)
    (h0 : Nat.card (torsionBy A ((ℓ ^ k : ℕ) : ℤ)) = (ℓ ^ k) ^ 2) :
    Nat.card (cyclicSubgroupsOfCard A (ℓ ^ (k + 1))) = (ℓ + 1) * ℓ ^ k := by
  have hℓ0 : 0 < ℓ := hℓ.pos
  have hfin0 : Finite (torsionBy A ((ℓ ^ k : ℕ) : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [h0]; positivity)
  have : Finite {g : A // addOrderOf g = ℓ ^ (k + 1)} := by
    have : Finite (torsionBy A ((ℓ ^ (k + 1) : ℕ) : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
    exact Finite.of_injective (β := torsionBy A ((ℓ ^ (k + 1) : ℕ) : ℤ))
      (fun g => ⟨g.1, ((addOrderOf_eq_prime_pow_succ_iff hℓ g.1).mp g.2).1⟩)
      (by
        intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h)
  have key := card_cyclicSubgroupsOfCard_mul_totient (G := A) (m := ℓ ^ (k + 1)) (by positivity)
  rw [card_addOrderOf_eq_prime_pow_succ hℓ hfin0, h1, h0, Nat.totient_prime_pow_succ hℓ] at key
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
  have hj : 0 < j := by have := hℓ.two_le; omega
  have hsub : ((j + 1) ^ (k + 1)) ^ 2 - ((j + 1) ^ k) ^ 2 =
      ((j + 1 + 1) * (j + 1) ^ k) * ((j + 1) ^ k * (j + 1 - 1)) := by
    apply Nat.sub_eq_of_eq_add
    simp only [Nat.add_sub_cancel]
    ring
  rw [hsub] at key
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (pow_pos (Nat.succ_pos j) k) (by rw [Nat.add_sub_cancel]; exact hj)) key

end Abelian

section Elliptic

variable {K : Type*} [Field K] [IsSepClosed K] [DecidableEq K]

/-- `#E[N] = N²` on the points of `W` over `K` itself, for the ambient decidable-equality
instance (Tau Ceti states it for the classical one). -/
theorem natCard_torsionBy' (W : WeierstrassCurve K) [W.IsElliptic] {N : ℕ} (hN : (N : K) ≠ 0) :
    Nat.card (torsionBy W.toAffine.Point (N : ℤ)) = N ^ 2 := by
  have h := W.natCard_torsionBy (n := (N : ℤ)) (by exact_mod_cast hN)
  rw [Int.natAbs_natCast] at h
  convert h

/-- **Count of cyclic subgroups of order `ℓⁿ` of `E(K)`**, `K` separably closed, `ℓ ≠ char K`,
`n ≥ 1`: there are exactly `(ℓ+1)ℓ^{n-1}`. -/
theorem card_cyclicSubgroupsOfCard_ellipticCurve (W : WeierstrassCurve K) [W.IsElliptic]
    {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0) (hn : 1 ≤ n) :
    Nat.card (cyclicSubgroupsOfCard W.toAffine.Point (ℓ ^ n)) = (ℓ + 1) * ℓ ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact card_cyclicSubgroupsOfCard_of_torsion hℓ
    (natCard_torsionBy' W (by push_cast; exact pow_ne_zero _ hℓK))
    (natCard_torsionBy' W (by push_cast; exact pow_ne_zero _ hℓK))

omit [IsSepClosed K] in
/-- The cyclic subgroups of `E` of order `m` are exactly the cyclic subgroups of `E[m]` of
order `m`. -/
theorem cyclicSubgroupsOfCard_eq_torsion (W : WeierstrassCurve K) {m : ℕ} (hm : 0 < m) :
    {C : AddSubgroup W.toAffine.Point |
        C ≤ torsionBy W.toAffine.Point (m : ℤ) ∧ IsAddCyclic C ∧ Nat.card C = m} =
      cyclicSubgroupsOfCard W.toAffine.Point m := by
  ext C
  exact ⟨fun h => h.2, fun h => ⟨le_torsionBy_of_card h.2 hm, h⟩⟩

end Elliptic

/-- **Endpoint.** Let `E = W` be an elliptic curve over `ℚ̄ = AlgebraicClosure ℚ`, `ℓ` prime and
`n ≥ 1`.
1. `E[ℓⁿ] ⊆ E(ℚ̄)` has exactly `(ℓ+1)ℓ^{n-1}` cyclic subgroups of order `ℓⁿ`; these are all the
   cyclic subgroups of `E(ℚ̄)` of order `ℓⁿ`.
2. **Lemma 5.4(a), non-CM case**: if `E` has no geometric CM, every cyclic subgroup of order `ℓⁿ`
   is descending by the paper's definition, so there are at least `(ℓ-1)ℓ^{n-1}` of them. -/
theorem result [DecidableEq (AlgebraicClosure ℚ)]
    (W : WeierstrassCurve (AlgebraicClosure ℚ)) [W.IsElliptic] {ℓ n : ℕ} (hℓ : ℓ.Prime)
    (hn : 1 ≤ n) :
    Set.ncard {C : AddSubgroup W.toAffine.Point |
        C ≤ AddSubgroup.torsionBy W.toAffine.Point ((ℓ ^ n : ℕ) : ℤ) ∧ IsAddCyclic C ∧
          Nat.card C = ℓ ^ n} = (ℓ + 1) * ℓ ^ (n - 1) ∧
    Set.ncard {C : AddSubgroup W.toAffine.Point | IsAddCyclic C ∧ Nat.card C = ℓ ^ n} =
      (ℓ + 1) * ℓ ^ (n - 1) ∧
    (¬ W.HasGeometricCM →
      (ℓ - 1) * ℓ ^ (n - 1) ≤
        Set.ncard {C : AddSubgroup W.toAffine.Point | IsAddCyclic C ∧ Nat.card C = ℓ ^ n}) := by
  have hcount :=
    card_cyclicSubgroupsOfCard_ellipticCurve W hℓ (Nat.cast_ne_zero.mpr hℓ.ne_zero) hn
  rw [Nat.card_coe_set_eq] at hcount
  have hcount' : Set.ncard {C : AddSubgroup W.toAffine.Point | IsAddCyclic C ∧ Nat.card C = ℓ ^ n}
      = (ℓ + 1) * ℓ ^ (n - 1) := hcount
  refine ⟨?_, hcount', fun _ => ?_⟩
  · rw [cyclicSubgroupsOfCard_eq_torsion W (pow_pos hℓ.pos n)]; exact hcount
  · rw [hcount']
    exact Nat.mul_le_mul_right _ (by omega)

end Paper60.IndependentWork.EllipticKernelCount
