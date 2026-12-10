import Paper60.SectionThreeConductors
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent

/-!
# Dirichlet conductors and local Artin conductors

A complex Dirichlet character determines a Galois character of its cyclotomic
field. At each rational prime, the conductor exponent of its local restriction
is the exponent of that prime in the Dirichlet conductor.
-/

namespace Paper60

open IsDedekindDomain NumberField IntermediateField
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LocalFieldsRamification
open scoped NumberField AdicCompletionExtension Pointwise

private theorem rat_modulus_exponent_eq_factorization (m : Modulus ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) {c : ℕ} (hc : c ≠ 0)
    (h : m.finitePart = Ideal.span {(c : 𝓞 ℚ)}) :
    m.exponent v = c.factorization (Ideal.absNorm v.asIdeal) := by
  refine eq_of_forall_le_iff fun n => ?_
  have hp := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have hv := Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal
  have hvn : v.asIdeal ^ n = Ideal.span {(↑(Ideal.absNorm v.asIdeal ^ n) : 𝓞 ℚ)} := by
    rw [Nat.cast_pow, ← Ideal.span_singleton_pow, hv]
  rw [← Modulus.pow_dvd_finitePart_iff_le_exponent, ← hp.pow_dvd_iff_le_factorization hc,
    h, hvn, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton,
    RingOfIntegers.natCast_dvd_natCast]

section Cyclotomic

variable (M : ℕ) [NeZero M] (F : Type) [Field F] [NumberField F]
  [IsCyclotomicExtension {M} ℚ F]

/-- A Dirichlet character read on the Galois group of the cyclotomic field of its modulus. -/
noncomputable def cyclotomicDirichletCharacter {R : Type*} [CommMonoidWithZero R]
    (ψ : DirichletCharacter R M) : Gal(F/ℚ) →* Rˣ :=
  ψ.toUnitHom.comp (IsCyclotomicExtension.Rat.galEquivZMod M F).toMonoidHom

section Absolute

local notation "Ω" => AlgebraicClosure ℚ

variable [Algebra F Ω] [IsScalarTower ℚ F Ω] [Normal ℚ F]

/-- The finite cyclotomic realization agrees with the absolute Galois character
upon restriction from the algebraic closure, for every embedding of the cyclotomic field. -/
theorem cyclotomicDirichletCharacter_restrictNormal {R : Type*} [CommMonoidWithZero R]
    (ψ : DirichletCharacter R M) (σ : Ω ≃ₐ[ℚ] Ω) :
    cyclotomicDirichletCharacter M F ψ (σ.restrictNormal F) =
      dirichletGaloisCharacter ψ σ := by
  let ζ := IsCyclotomicExtension.zeta M ℚ F
  have hζ : IsPrimitiveRoot ζ M := IsCyclotomicExtension.zeta_spec M ℚ F
  have hΩ : IsPrimitiveRoot (algebraMap F Ω ζ) M :=
    hζ.map_of_injective (algebraMap F Ω).injective
  change ψ.toUnitHom (IsCyclotomicExtension.Rat.galEquivZMod M F (σ.restrictNormal F)) =
    ψ.toUnitHom (cyclotomicResidue M σ)
  apply congrArg ψ.toUnitHom
  apply Units.ext
  apply ZMod.val_injective
  apply hΩ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← map_pow, ← IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq _ _ _ hζ.pow_eq_one,
    AlgEquiv.restrictNormal_commutes]
  have hres : hΩ.autToPow ℚ σ = cyclotomicResidue M σ :=
    hΩ.autToPow_eq_modularCyclotomicCharacter M ℚ σ
  simpa only [hres] using (IsPrimitiveRoot.autToPow_spec ℚ hΩ σ).symm

end Absolute

variable [IsAbelianGalois ℚ F]

private theorem ideleClassArtinMap_apply_dirichletCharacter
    (ψ : DirichletCharacter ℂ M) (c : IdeleClassGroup (𝓞 ℚ) ℚ) :
    cyclotomicDirichletCharacter M F ψ (ideleClassArtinMap ℚ F c) =
      HeckeCharacter.ofDirichletCharacter M (NeZero.ne M) ψ c := by
  rw [ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient M,
    HeckeCharacter.ofDirichletCharacter_apply]
  exact congrArg ψ.toUnitHom (galEquivZMod_ratModulusEquivGal M F _)

private theorem abelianConductor_exponent_eq_dirichletHecke_exponent
    (ψ : DirichletCharacter ℂ M) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (abelianConductor ℚ (fixedField (cyclotomicDirichletCharacter M F ψ).ker)).exponent v =
      (HeckeCharacter.ofDirichletCharacter M (NeZero.ne M) ψ).conductorExponent v := by
  refine eq_of_forall_ge_iff fun n => ?_
  rw [exponent_abelianConductor_le_iff, HeckeCharacter.conductorExponent_le_iff]
  refine forall₂_congr fun u _ => ?_
  rw [← ker_ideleClassArtinMap, MonoidHom.mem_ker, ideleClassArtinMap_intermediateField_eq_one_iff,
    IntermediateField.fixingSubgroup_fixedField, MonoidHom.mem_ker,
    HeckeCharacter.finiteComponent_apply]
  rw [ideleClassArtinMap_apply_dirichletCharacter, IdeleClassGroup.ofAdicCompletion_apply]

section Completion

variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 F))
  [w.asIdeal.LiesOver v.asIdeal]

/-- The restriction to the Galois group of the completions at a finite place. -/
noncomputable def localDirichletGaloisCharacter (ψ : DirichletCharacter ℂ M) :
    Gal(w.adicCompletion F / v.adicCompletion ℚ) →* ℂˣ :=
  (cyclotomicDirichletCharacter M F ψ).comp
    ((MulAction.stabilizer Gal(F/ℚ) w.asIdeal).subtype.comp
      (HeightOneSpectrum.decompositionEquiv v w).symm.toMonoidHom)

/-- The local Artin conductor is the exponent of the rational prime in the Dirichlet
conductor, including at the prime 2. -/
theorem localDirichletGaloisCharacter_artinConductor_eq_factorization
    (ψ : DirichletCharacter ℂ M) :
    artinConductorExponent (v.adicCompletion ℚ) (w.adicCompletion F)
      (localDirichletGaloisCharacter M F v w ψ) =
      ψ.conductor.factorization (Ideal.absNorm v.asIdeal) := by
  rw [localDirichletGaloisCharacter, ← exponent_abelianConductor_fixedField_ker v w,
    abelianConductor_exponent_eq_dirichletHecke_exponent,
    ← HeckeCharacter.exponent_conductor (HeckeCharacter.isFiniteOrder_ofDirichletCharacter ψ)]
  exact rat_modulus_exponent_eq_factorization _ v ψ.conductor_ne_zero
    (HeckeCharacter.conductor_ofDirichletCharacter_finitePart_eq_span ψ)

end Completion

/-- Bounds for the local Artin conductor at every rational prime assemble to
divisibility of the Dirichlet conductor. -/
theorem dirichlet_conductor_dvd_iff_local_artinConductor_le
    (ψ : DirichletCharacter ℂ M) {D : ℕ} (hD : D ≠ 0) :
    ψ.conductor ∣ D ↔
      ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 F))
        [w.asIdeal.LiesOver v.asIdeal],
        artinConductorExponent (v.adicCompletion ℚ) (w.adicCompletion F)
          (localDirichletGaloisCharacter M F v w ψ) ≤
          D.factorization (Ideal.absNorm v.asIdeal) := by
  rw [← Nat.factorization_le_iff_dvd ψ.conductor_ne_zero hD]
  constructor
  · intro h q r hqr
    rw [localDirichletGaloisCharacter_artinConductor_eq_factorization]
    exact h _
  · intro h p
    by_cases hp : p.Prime
    · obtain ⟨q, hq⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      obtain ⟨Q, _, hQ, hQq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal
        (⊥ : Ideal (𝓞 F)) (by simp [← RingHom.ker_eq_comap_bot])
      let : Q.LiesOver q.asIdeal := (Ideal.liesOver_iff _ _).mpr hQq.symm
      let r : HeightOneSpectrum (𝓞 F) :=
        ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot Q⟩
      have : r.asIdeal.LiesOver q.asIdeal := inferInstanceAs (Q.LiesOver q.asIdeal)
      have hr := h q r
      rwa [localDirichletGaloisCharacter_artinConductor_eq_factorization, hq] at hr
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Cyclotomic

end Paper60
