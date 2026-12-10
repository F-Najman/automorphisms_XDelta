import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
import TauCeti.NumberTheory.Cyclotomic.ModularCharacter
import TauCeti.NumberTheory.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.ModularForms.Newforms.Twist

/-!
# Conductors of twists and cyclotomic descent

The nebentypus identity for the primitive twist controls the conductor of the square
of the twisting character. It gives the full conductor bound in Lemma 3.1(b) for an
odd-order character. A separate theorem turns a Dirichlet conductor bound into
triviality on the Galois group fixing the cyclotomic field.
-/

namespace Paper60

open HeckeRing.GL2

/-- If the level of a newform and that of its primitive twist both divide `D`,
the square of the twisting character has conductor dividing `D`. -/
theorem twist_character_sq_conductor_dvd {N M D : ℕ} [NeZero N] [NeZero M] [NeZero D]
    {k : ℤ} (f : Newform N k) (ψ : DirichletCharacter ℂ M)
    (hf : N ∣ D) (ht : f.primitiveTwistLevel ψ ∣ D) : (ψ ^ 2).conductor ∣ D := by
  let L := D.lcm M
  have : NeZero L := ⟨Nat.lcm_ne_zero (NeZero.ne D) (NeZero.ne M)⟩
  have hDL : D ∣ L := Nat.dvd_lcm_left _ _
  have hML : M ∣ L := Nat.dvd_lcm_right _ _
  let θ := DirichletCharacter.changeLevel hML (ψ ^ 2)
  have hθ : θ.FactorsThrough D := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hDL]
    intro u hu
    change ZMod.unitsMap hDL u = 1 at hu
    have huN : ZMod.unitsMap (hf.trans hDL) u = 1 := by
      rw [← ZMod.unitsMap_comp hf hDL, MonoidHom.comp_apply, hu, map_one]
    have hut : ZMod.unitsMap (ht.trans hDL) u = 1 := by
      rw [← ZMod.unitsMap_comp ht hDL, MonoidHom.comp_apply, hu, map_one]
    have hχ := DFunLike.congr_fun
      (f.primitiveTwist_χ_comp_unitsMap ψ (ht.trans hDL) (hf.trans hDL) hML) u
    simp only [MonoidHom.comp_apply, MonoidHom.pow_apply, MonoidHom.mul_apply, huN, hut,
      map_one, one_mul] at hχ
    change θ.toUnitHom u = 1
    rw [show θ = (DirichletCharacter.changeLevel hML ψ) ^ 2 by simp [θ]]
    apply Units.ext
    rw [MulChar.coe_toUnitHom, MulChar.pow_apply_coe, ← MulChar.coe_toUnitHom,
      DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_apply]
    exact congrArg (fun x : ℂˣ => (x : ℂ)) hχ.symm
  have hdvd := DirichletCharacter.conductor_dvd_of_mem_conductorSet θ hθ
  rwa [show θ.conductor = (ψ ^ 2).conductor from
    DirichletCharacter.conductor_changeLevel (ψ ^ 2) hML] at hdvd

/-- The conductor divisibility in Lemma 3.1(b) for a twisting character of odd order. -/
theorem twist_character_conductor_dvd_of_odd_order {N M D : ℕ}
    [NeZero N] [NeZero M] [NeZero D] {k : ℤ}
    (f : Newform N k) (ψ : DirichletCharacter ℂ M) (hψ : Odd (orderOf ψ))
    (hf : N ∣ D) (ht : f.primitiveTwistLevel ψ ∣ D) : ψ.conductor ∣ D := by
  obtain ⟨m, hm⟩ := hψ
  have hpow : ψ ^ (2 * m + 1) = 1 := hm ▸ pow_orderOf_eq_one ψ
  have hrestore : (ψ ^ 2) ^ (m + 1) = ψ := by
    rw [← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, hpow, one_mul]
  have hdiv := DirichletCharacter.conductor_pow_dvd (ψ ^ 2) (m + 1)
  rw [hrestore] at hdiv
  exact hdiv.trans (twist_character_sq_conductor_dvd f ψ hf ht)

section Cyclotomic

local notation "Ω" => AlgebraicClosure ℚ
local notation "Gℚ" => Ω ≃ₐ[ℚ] Ω

/-- The action of the absolute Galois group of the rationals on the `n`th roots of unity. -/
noncomputable def cyclotomicResidue (n : ℕ) [NeZero n] : Gℚ →* (ZMod n)ˣ :=
  (modularCyclotomicCharacter Ω (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω n)).comp
    (MulSemiringAction.toRingAut Gℚ Ω)

private theorem cyclotomicResidue_reduce {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    (σ : Gℚ) : ZMod.unitsMap h (cyclotomicResidue n σ) = cyclotomicResidue m σ :=
  modularCyclotomicCharacter.unitsMap h _ _ σ.toRingEquiv

/-- The absolute Galois character obtained by evaluating a Dirichlet character
on the action on the roots of unity of its modulus. -/
noncomputable def dirichletGaloisCharacter {R : Type*} [CommMonoidWithZero R]
    {M : ℕ} [NeZero M] (ψ : DirichletCharacter R M) : Gℚ →* Rˣ :=
  ψ.toUnitHom.comp (cyclotomicResidue M)

noncomputable abbrev cyclotomicSubfield (N : ℕ) : IntermediateField ℚ Ω :=
  IntermediateField.adjoin ℚ {ζ : Ω | ζ ^ N = 1}

private theorem cyclotomicResidue_eq_one_iff {N : ℕ} [NeZero N] (σ : Gℚ) :
    cyclotomicResidue N σ = 1 ↔ σ ∈ (cyclotomicSubfield N).fixingSubgroup := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω N
  change _ ↔ σ ∈ (IntermediateField.adjoin ℚ {ζ : Ω | ζ ^ N = 1}).fixingSubgroup
  rw [hζ.fixingSubgroup_adjoin_nth_roots_eq_ker_autToPow, MonoidHom.mem_ker]
  exact (hζ.autToPow_eq_modularCyclotomicCharacter N ℚ σ).symm ▸ Iff.rfl

theorem cyclotomicResidue_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (cyclotomicResidue n) :=
  TauCeti.modularCyclotomicCharacter_surjective_of_irreducible
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω n)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))

/-- The cyclotomic conclusion of Lemma 3.1(b). If the conductor of a Dirichlet
character divides `N`, its absolute Galois character is trivial on the subgroup
fixing the field generated by the `N`th roots of unity. -/
theorem dirichletGaloisCharacter_eq_one_of_conductor_dvd {R : Type*} [CommMonoidWithZero R]
    {M N : ℕ} [NeZero M] [NeZero N] (ψ : DirichletCharacter R M) (hc : ψ.conductor ∣ N)
    (σ : Gℚ) (hσ : σ ∈ (cyclotomicSubfield N).fixingSubgroup) :
    dirichletGaloisCharacter ψ σ = 1 := by
  let c := ψ.conductor
  have : NeZero c := ⟨ψ.conductor_ne_zero⟩
  have hf : ψ.FactorsThrough c := ψ.factorsThrough_conductor
  obtain ⟨hcM, χ, hχ⟩ := hf
  have hσc : cyclotomicResidue c σ = 1 := by
    rw [← cyclotomicResidue_reduce hc, (cyclotomicResidue_eq_one_iff σ).2 hσ, map_one]
  rw [hχ, dirichletGaloisCharacter, DirichletCharacter.changeLevel_toUnitHom,
    MonoidHom.comp_apply, MonoidHom.comp_apply, cyclotomicResidue_reduce hcM, hσc, map_one]

/-- The arithmetic restriction condition of Lemma 3.1(b) detects precisely whether
the Dirichlet conductor divides the cyclotomic level. -/
theorem conductor_dvd_iff_dirichletGaloisCharacter_eq_one {R : Type*}
    [CommMonoidWithZero R] {M N : ℕ} [NeZero M] [NeZero N] (ψ : DirichletCharacter R M) :
    ψ.conductor ∣ N ↔
      ∀ σ ∈ (cyclotomicSubfield N).fixingSubgroup, dirichletGaloisCharacter ψ σ = 1 := by
  refine ⟨dirichletGaloisCharacter_eq_one_of_conductor_dvd ψ, fun h => ?_⟩
  let L := N.lcm M
  have : NeZero L := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)⟩
  have hNL : N ∣ L := Nat.dvd_lcm_left _ _
  have hML : M ∣ L := Nat.dvd_lcm_right _ _
  let θ := DirichletCharacter.changeLevel hML ψ
  have hθ : θ.FactorsThrough N := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hNL]
    intro u hu
    obtain ⟨σ, rfl⟩ := cyclotomicResidue_surjective L u
    have hu' : cyclotomicResidue N σ = 1 := (cyclotomicResidue_reduce hNL σ).symm.trans hu
    rw [MonoidHom.mem_ker, DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_apply,
      cyclotomicResidue_reduce hML]
    exact h σ ((cyclotomicResidue_eq_one_iff σ).1 hu')
  have hdvd := DirichletCharacter.conductor_dvd_of_mem_conductorSet θ hθ
  rwa [show θ.conductor = ψ.conductor from
    DirichletCharacter.conductor_changeLevel ψ hML] at hdvd

/-- A twist of odd order whose original and twisted levels divide `D` has trivial
character on the absolute Galois group of the `D`th cyclotomic field. -/
theorem odd_order_twist_eq_one_on_cyclotomic_fixingSubgroup {N M D : ℕ}
    [NeZero N] [NeZero M] [NeZero D] {k : ℤ}
    (f : Newform N k) (ψ : DirichletCharacter ℂ M) (hψ : Odd (orderOf ψ))
    (hf : N ∣ D) (ht : f.primitiveTwistLevel ψ ∣ D)
    (σ : Gℚ) (hσ : σ ∈ (cyclotomicSubfield D).fixingSubgroup) :
    dirichletGaloisCharacter ψ σ = 1 :=
  dirichletGaloisCharacter_eq_one_of_conductor_dvd ψ
    (twist_character_conductor_dvd_of_odd_order f ψ hψ hf ht) σ hσ

end Cyclotomic

end Paper60
