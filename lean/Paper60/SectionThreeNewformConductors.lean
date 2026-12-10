import Paper60.SectionThreeLocalGlobal
import Paper60.SectionThreeWeilDeligne

/-!
# Lemma 3.1(b) from local newform realizations

The required local inputs are the Weil–Deligne conductor-level identities for a
newform and its primitive twist and compatibility with twisting by the local
Dirichlet character. The local and global character conductor comparisons establish
the conclusion for a character of any order.
-/

namespace Paper60

open HeckeRing.GL2 IsDedekindDomain NumberField IntermediateField
open TauCeti TauCeti.ClassFieldTheory TauCeti.LocalFieldsRamification
open scoped NumberField AdicCompletionExtension Topology

variable {M : ℕ} [NeZero M] (F : Type) [Field F] [NumberField F]
  [IsCyclotomicExtension {M} ℚ F] [IsAbelianGalois ℚ F]
  (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 F))
  [w.asIdeal.LiesOver v.asIdeal]

local notation "Kᵥ" => v.adicCompletion ℚ
local notation "F𝑤" => w.adicCompletion F

/-- At the given finite place, a common finite inertia model computes the conductors
of the original and twisted Weil–Deligne parameters from the two newform levels.
The twisting Weil character restricts on inertia to the cyclotomic Dirichlet character. -/
def HasLocalNewformTwistRealization (ψ : DirichletCharacter ℂ M) (N N' : ℕ) : Prop :=
  ∃ E : FiniteGaloisIntermediateField Kᵥ (AlgebraicClosure Kᵥ),
    let L := E.toIntermediateField
    letI := finiteIntermediateFieldValuativeRel Kᵥ (AlgebraicClosure Kᵥ) L
    letI := finiteIntermediateFieldTopology Kᵥ (AlgebraicClosure Kᵥ) L
    letI := finiteIntermediateField_isNonarchimedeanLocalField Kᵥ (AlgebraicClosure Kᵥ) L
    letI := finiteIntermediateField_valuativeExtension Kᵥ (AlgebraicClosure Kᵥ) L
    ∃ j : F𝑤 →ₐ[Kᵥ] L,
      letI : Algebra F𝑤 L := j.toAlgebra
      letI : IsScalarTower Kᵥ F𝑤 L := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
      let χ := (localDirichletGaloisCharacter M F v w ψ).comp (AlgEquiv.restrictNormalHom F𝑤)
      ∃ (D : LocalWeilDeligneParameter Kᵥ ℂ (Fin 2 → ℂ)) (A : WeilInertiaModel Kᵥ L D)
        (θ : WeilGroup Kᵥ →* ℂˣ) (hθ : IsOpen (θ.ker : Set (WeilGroup Kᵥ)))
        (hχ : ∀ g : inertiaSubgroup Kᵥ,
          θ (inertiaToWeil Kᵥ g) = χ (AlgEquiv.restrictNormal g.val L)),
        A.conductor = (N.factorization (Ideal.absNorm v.asIdeal) : ℚ) ∧
          (A.twist θ hθ χ hχ).conductor = (N'.factorization (Ideal.absNorm v.asIdeal) : ℚ)

/-- Lemma 3.1(b) given compatible local Weil–Deligne realizations of the newform
and its primitive twist, with their conductor exponents computed by their levels. -/
theorem twist_character_conductor_dvd_of_local_weilDeligne
    {N B : ℕ} [NeZero N] [NeZero B] {k : ℤ}
    (f : Newform N k) (ψ : DirichletCharacter ℂ M)
    (hf : N ∣ B) (ht : f.primitiveTwistLevel ψ ∣ B)
    (hLocal : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 F))
      [w.asIdeal.LiesOver v.asIdeal],
      HasLocalNewformTwistRealization F v w ψ N (f.primitiveTwistLevel ψ)) :
    ψ.conductor ∣ B ∧
      ∀ σ ∈ (cyclotomicSubfield B).fixingSubgroup, dirichletGaloisCharacter ψ σ = 1 := by
  have hdvd : ψ.conductor ∣ B := by
    apply (dirichlet_conductor_dvd_iff_local_artinConductor_le M F ψ (NeZero.ne B)).mpr
    intro q r _
    let K := q.adicCompletion ℚ
    let Fq := r.adicCompletion F
    obtain ⟨E, j, D, A, θ, hθ, hχ, hA, hT⟩ := hLocal q r
    let L := E.toIntermediateField
    let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
    let := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
    let := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
    let := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
    let : Algebra Fq L := j.toAlgebra
    let : IsScalarTower K Fq L := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
    have : Module.Finite Fq L := Module.Finite.of_restrictScalars_finite K Fq L
    let χ := localDirichletGaloisCharacter M F q r ψ
    let χ' := χ.comp (AlgEquiv.restrictNormalHom Fq : Gal(L/K) →* Gal(Fq/K))
    have ht0 : f.primitiveTwistLevel ψ ≠ 0 := by
      intro he
      simp [he, NeZero.ne B] at ht
    let p := Ideal.absNorm q.asIdeal
    have hNA := (Nat.factorization_le_iff_dvd (NeZero.ne N) (NeZero.ne B)).mpr hf p
    have hNT := (Nat.factorization_le_iff_dvd ht0 (NeZero.ne B)).mpr ht p
    have hbound := A.artinConductorExponent_character_le_of_twist θ hθ χ' hχ
      (B.factorization p) (by rw [hA]; exact_mod_cast hNA) (by rw [hT]; exact_mod_cast hNT)
    rwa [artinConductorExponent_comp_restrictNormalHom K Fq L χ] at hbound
  exact ⟨hdvd, dirichletGaloisCharacter_eq_one_of_conductor_dvd ψ hdvd⟩

end Paper60
