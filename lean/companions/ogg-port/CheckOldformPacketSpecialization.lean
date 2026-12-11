import CheckNewformMultiplicity
import Mathlib.Algebra.MvPolynomial.Rename

/-! A specialization of a primitive packet at the ambient level restricts to
the same specialization at the primitive level, after omitting the primes
dividing the ambient level. -/

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke

noncomputable section

/-- At the lower level, omit the bad primes from the ambient level as well. -/
def oldformLowerOmissions (M : ℕ) (S : Set ℕ) : Set ℕ :=
  S ∪ (↑M.primeFactors : Set ℕ)

theorem oldformLowerOmissions_finite (M : ℕ) {S : Set ℕ} (hS : S.Finite) :
    (oldformLowerOmissions M S).Finite :=
  hS.union M.primeFactors.finite_toSet

/-- Match the same good prime at both levels and reduce units modulo the
primitive level. -/
def oldformLowerGenerator {M L : ℕ} [NeZero M] (S : Set ℕ) (hL : L ∣ M) :
    GoodHeckeGen M S → GoodHeckeGen L (oldformLowerOmissions M S)
  | .inl q => .inl ⟨q.val, q.property.1, fun h => q.property.2.1 (h.trans hL),
      fun h => h.elim q.property.2.2 (fun h => q.property.2.1 (Nat.dvd_of_mem_primeFactors h))⟩
  | .inr u => .inr (ZMod.unitsMap hL u)

theorem oldformLowerGenerator_prime {M L : ℕ} [NeZero M] (S : Set ℕ) (hL : L ∣ M)
    {q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hqS : q ∉ S) :
    oldformLowerGenerator S hL (.inl ⟨q, hq, hqM, hqS⟩) =
      .inl ⟨q, hq, fun h => hqM (h.trans hL),
        fun h => h.elim hqS (fun h => hqM (Nat.dvd_of_mem_primeFactors h))⟩ := rfl

theorem oldformLowerGenerator_primeDiamond {M L : ℕ} [NeZero M] (S : Set ℕ) (hL : L ∣ M)
    (q : ℕ) (hq : q.Coprime M) :
    oldformLowerGenerator S hL (.inr (ZMod.unitOfCoprime q hq)) =
      .inr (ZMod.unitOfCoprime q (hq.coprime_dvd_right hL)) := by
  apply congrArg Sum.inr
  apply Units.ext
  rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hL]

theorem oldformLowerGenerator_surjective {M L : ℕ} [NeZero M] (S : Set ℕ) (hL : L ∣ M) :
    Function.Surjective (oldformLowerGenerator S hL) := by
  rintro (q | u)
  · have hqM : ¬ q.val ∣ M := fun hd => q.property.2.2 (Or.inr
      (Nat.mem_primeFactors.mpr ⟨q.property.1, hd, NeZero.ne M⟩))
    exact ⟨.inl ⟨q.val, q.property.1, hqM, fun h => q.property.2.2 (.inl h)⟩, rfl⟩
  · obtain ⟨u', hu'⟩ := ZMod.unitsMap_surjective hL u
    exact ⟨.inr u', congrArg Sum.inr hu'⟩

private theorem evalRange_le_of_generatorMap {J K : Type} (a : J → ℂ) (b : K → ℂ)
    (u : J → K) (h : ∀ j, a j = b (u j)) :
    (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) a).range ≤
      (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) b).range := by
  rintro z ⟨P, rfl⟩
  refine ⟨MvPolynomial.rename u P, ?_⟩
  rw [MvPolynomial.eval₂Hom_rename]
  exact congrArg (fun c => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) c P) (funext h).symm

theorem primitivePacket_oldformLowerGenerator {M L : ℕ} [NeZero M] (S : Set ℕ)
    (hL : L ∣ M) (ε : DirichletCharacter ℂ L) (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2)
    (j : GoodHeckeGen M S) :
    primitivePacket M S hL ε g j =
      primitivePacket L (oldformLowerOmissions M S) (dvd_refl L) ε g (oldformLowerGenerator S hL j) := by
  rcases j with q | u
  · rfl
  · change DirichletCharacter.changeLevel hL ε (u : ZMod M) =
      DirichletCharacter.changeLevel (dvd_refl L) ε (ZMod.unitsMap hL u : (ZMod L)ˣ)
    rw [DirichletCharacter.changeLevel_self, DirichletCharacter.changeLevel_eq_cast_of_dvd,
      ZMod.unitsMap_val]

/-- With the common set of good primes and all diamond units, both levels
generate the same subring of ℂ. -/
theorem primitivePacket_oldform_evalRange_eq {M L : ℕ} [NeZero M] (S : Set ℕ)
    (hL : L ∣ M) (ε : DirichletCharacter ℂ L) (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2) :
    (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)).range =
      (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
        (primitivePacket L (oldformLowerOmissions M S) (dvd_refl L) ε g)).range := by
  have h := primitivePacket_oldformLowerGenerator S hL ε g
  refine le_antisymm (evalRange_le_of_generatorMap _ _ _ h) ?_
  let u := oldformLowerGenerator S hL
  let v := Function.surjInv (oldformLowerGenerator_surjective S hL)
  have hv : Function.RightInverse v u := Function.rightInverse_surjInv _
  apply evalRange_le_of_generatorMap _ _ v
  intro j
  rw [h (v j)]
  exact congrArg (primitivePacket L (oldformLowerOmissions M S) (dvd_refl L) ε g) (hv j).symm

/-- Use the very same complex coefficient elements to specialize the packet at
its primitive level. -/
def primitivePacket_specializationAtLowerLevel {M L : ℕ} [NeZero M] (S : Set ℕ)
    (hL : L ∣ M) (ε : DirichletCharacter ℂ L) (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2)
    {k : Type} [Field k]
    (ϕ : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)).range →+* k) :
    (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
      (primitivePacket L (oldformLowerOmissions M S) (dvd_refl L) ε g)).range →+* k :=
  ϕ.comp (Subring.inclusion (primitivePacket_oldform_evalRange_eq S hL ε g).ge)

theorem primitivePacket_specializationAtLowerLevel_generator {M L : ℕ} [NeZero M] (S : Set ℕ)
    (hL : L ∣ M) (ε : DirichletCharacter ℂ L) (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2)
    {k : Type} [Field k]
    (ϕ : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)).range →+* k)
    (j : GoodHeckeGen M S) :
    primitivePacket_specializationAtLowerLevel S hL ε g ϕ
      ((MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
        (primitivePacket L (oldformLowerOmissions M S) (dvd_refl L) ε g)).rangeRestrict
          (MvPolynomial.X (oldformLowerGenerator S hL j))) =
    ϕ ((MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)).rangeRestrict
      (MvPolynomial.X j)) := by
  unfold primitivePacket_specializationAtLowerLevel
  rw [RingHom.comp_apply]
  congr 1
  apply Subtype.ext
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X _) = MvPolynomial.eval₂Hom _ _ (MvPolynomial.X _)
  simpa only [MvPolynomial.eval₂Hom_X'] using (primitivePacket_oldformLowerGenerator S hL ε g j).symm

section LowerTateEigencharacter

variable {M L : ℕ} [NeZero M] [NeZero L] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

variable (hL : L ∣ M) {ε : DirichletCharacter ℂ L} {g : CuspForm (CongruenceSubgroup.Gamma1 L) 2}
variable (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
variable (htriv : ∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1)
variable (ϕ : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)).range →+* k)

local notation "H₀" => H.map (ZMod.unitsMap hL)
local notation "S₀" => oldformLowerOmissions M S

omit [NeZero M] [NeZero L] in
include htriv in
private theorem oldformLowerSubgroup_trivial :
    ∀ u : (ZMod L)ˣ, u ∈ H₀ → DirichletCharacter.changeLevel (dvd_refl L) ε (u : ZMod L) = 1 := by
  rintro _ ⟨d, hd, rfl⟩
  simpa only [DirichletCharacter.changeLevel_self, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    ZMod.unitsMap_val] using htriv d hd

include hg hS htriv ϕ in
/-- The arithmetic packet at the primitive level, with the reduced diamond
subgroup and the same specialization as at the ambient level. -/
def oldformLowerEigencharacter : IntermediateTateEigencharacters L H₀ S₀ p k :=
  intermediateTateEigencharacter_of_primitivePacket L H₀ S₀ p k
    (oldformLowerOmissions_finite M hS) (dvd_refl L) hg (oldformLowerSubgroup_trivial H hL htriv)
    (primitivePacket_specializationAtLowerLevel S hL ε g ϕ)

theorem oldformLowerEigencharacter_apply (j : GoodHeckeGen M S) :
    (oldformLowerEigencharacter H S p k hL hg hS htriv ϕ).val (oldformLowerGenerator S hL j) =
      (intermediateTateEigencharacter_of_primitivePacket M H S p k hS hL hg htriv ϕ).val j :=
  primitivePacket_specializationAtLowerLevel_generator S hL ε g ϕ j

theorem oldformLowerEigencharacter_finrank :
    Module.finrank k (heckeEigenspace (intermediateGoodTateOperator L H₀ S₀ p k)
      (oldformLowerEigencharacter H S p k hL hg hS htriv ϕ).val) = 2 := by
  have hd := finrank_intermediateTateEigenspace_of_primitivePacket L H₀ S₀ p k
    (oldformLowerOmissions_finite M hS) (dvd_refl L) hg (oldformLowerSubgroup_trivial H hL htriv)
    (primitivePacket_specializationAtLowerLevel S hL ε g ϕ)
  change Module.finrank k (heckeEigenspace (intermediateGoodTateOperator L H₀ S₀ p k)
    (oldformLowerEigencharacter H S p k hL hg hS htriv ϕ).val) = 2 * (L / L).divisors.card at hd
  simpa only [Nat.div_self (NeZero.pos L), Nat.divisors_one, Finset.card_singleton, mul_one] using hd

end LowerTateEigencharacter

#print axioms oldformLowerEigencharacter_apply
#print axioms oldformLowerEigencharacter_finrank

#print axioms primitivePacket_oldform_evalRange_eq
#print axioms primitivePacket_specializationAtLowerLevel_generator

end
end Paper60.OggPort
