import Mathlib

/-! # Units modulo a prime power

Reduction to a positive lower power reflects invertibility. For a nonzero prime
ideal of a number field, the nonunits modulo its `n`th power are exactly the
additive kernel of reduction modulo the prime itself.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open scoped NumberField

/-- Reduction to a positive lower power reflects invertibility, for any ideal. -/
theorem isUnit_factorPow_iff {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hm : m ≠ 0) (hmn : m ≤ n) (x : R ⧸ I ^ n) :
    IsUnit (Ideal.Quotient.factorPow I hmn x) ↔ IsUnit x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk I hm,
    Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk I (by omega : n ≠ 0)]

/-- Every unit at a lower power of an ideal lifts to a unit at the higher power. -/
theorem units_factorPow_surjective {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (Units.map (Ideal.Quotient.factorPow I hmn).toMonoidHom) := by
  intro u
  by_cases hm : m = 0
  · subst m
    have : Subsingleton (R ⧸ I ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      infer_instance
    exact ⟨1, Subsingleton.elim _ _⟩
  · obtain ⟨x, hx⟩ := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right hmn) u.val
    have hu : IsUnit x := (isUnit_factorPow_iff I hm hmn x).mp (hx.symm ▸ u.isUnit)
    refine ⟨hu.unit, Units.ext ?_⟩
    change Ideal.Quotient.factorPow I hmn (hu.unit : R ⧸ I ^ n) = u.val
    rw [hu.unit_spec]
    exact hx

/-- The order of the unit group of the residue ring at a prime power of a number field. -/
theorem card_units_prime_pow {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hP0 : P ≠ ⊥) (n : ℕ) :
    Nat.card (𝓞 K ⧸ P ^ n)ˣ =
      if n = 0 then 1 else Ideal.absNorm P ^ n - Ideal.absNorm P ^ (n - 1) := by
  classical
  by_cases hn : n = 0
  · subst n
    have : Subsingleton (𝓞 K ⧸ P ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      infer_instance
    exact Nat.card_unique
  rw [ite_eq_right hn]
  have : P.IsMaximal := hP.isMaximal hP0
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  have : Finite (𝓞 K ⧸ P ^ n) := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n hP0)
  let q := Ideal.Quotient.factor (Ideal.pow_le_self (I := P) hn)
  let f := q.toAddMonoidHom
  have hNonunit (x : 𝓞 K ⧸ P ^ n) : ¬ IsUnit x ↔ x ∈ f.ker := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.isUnit_mk_pow_iff_notMem P hn, not_not, AddMonoidHom.mem_ker]
    change y ∈ P ↔ Ideal.Quotient.mk P y = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have hsplit : Nat.card (𝓞 K ⧸ P ^ n)ˣ + Nat.card f.ker = Nat.card (𝓞 K ⧸ P ^ n) := by
    rw [Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid (M := 𝓞 K ⧸ P ^ n)).toEquiv,
      Nat.card_congr (Equiv.subtypeEquivRight hNonunit).symm,
      ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun x : 𝓞 K ⧸ P ^ n ↦ IsUnit x))
  have hkernel := AddSubgroup.card_ker_mul_card_of_surjective
    (show Function.Surjective f from Ideal.Quotient.factor_surjective (Ideal.pow_le_self hn))
  rw [← Ideal.absNorm_eq_natCard P, ← Ideal.absNorm_eq_natCard (P ^ n), map_pow] at hkernel
  rw [← Ideal.absNorm_eq_natCard (P ^ n), map_pow] at hsplit
  have hpos : 0 < Ideal.absNorm P := by
    rw [Ideal.absNorm_eq_natCard]
    exact Nat.card_pos
  have hker : Nat.card f.ker = Ideal.absNorm P ^ (n - 1) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [hkernel, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  omega

end Paper60.CMBridgeWork.IdealCharacters

#print axioms Paper60.CMBridgeWork.IdealCharacters.units_factorPow_surjective
#print axioms Paper60.CMBridgeWork.IdealCharacters.card_units_prime_pow
