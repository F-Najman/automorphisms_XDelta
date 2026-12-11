import CheckPrimitiveNewformRepresentationConjugate
import CheckCMSelfTwist
import CheckIntermediateTateContinuity
import CheckGoodFrobeniusDensity
import CheckOldformRepresentationComparison
import Paper60.Twists

/-! # Scalar twists of actual primitive Tate representations -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Polynomial
open scoped TensorProduct

noncomputable section

section ScalarTwist

variable {k G U W : Type} [Field k] [Group G]
  [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
  (ρ : Representation k G U) (σ : Representation k G W) (χ : G →* kˣ)

/-- The invariant subspaces of a scalar twist are the original invariant subspaces. -/
def scalarTwistSubrepresentationOrderIso :
    Subrepresentation (scalarTwist ρ χ) ≃o Subrepresentation ρ where
  toFun A :=
    ⟨A.toSubmodule, fun g x hx => by
      have h := A.toSubmodule.smul_mem (χ g : k)⁻¹ (A.apply_mem_toSubmodule g hx)
      simpa only [scalarTwist_apply, LinearMap.smul_apply, smul_smul,
        inv_mul_cancel₀ (Units.ne_zero (χ g)), one_smul] using h⟩
  invFun A :=
    ⟨A.toSubmodule, fun g x hx => A.toSubmodule.smul_mem (χ g : k) (A.apply_mem_toSubmodule g hx)⟩
  left_inv _ := Subrepresentation.toSubmodule_injective rfl
  right_inv _ := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

variable [CharZero k] [IsAlgClosed k] [TopologicalSpace G] [TopologicalSpace k]
  [T2Space k] [IsTopologicalRing k] [FiniteDimensional k U] [FiniteDimensional k W]

/-- The characteristic quadratic of a scalar twist determines a rank-two
representation on a dense set, when the untwisted representation is
irreducible. -/
theorem nonempty_equiv_scalarTwist_of_quadratic_on_dense
    [ρ.IsIrreducible] (hW : Module.finrank k W = 2)
    (b : Module.Basis (Fin 2) k U) (c : Module.Basis (Fin 2) k W)
    (hρ : Continuous fun g => LinearMap.toMatrix b b (ρ g))
    (hσ : Continuous fun g => LinearMap.toMatrix c c (σ g))
    (hχ : Continuous fun g => (χ g : k)) {D : Set G} (hD : Dense D)
    (hquad : ∀ g ∈ D, σ g ^ 2 - LinearMap.trace k U (scalarTwist ρ χ g) • σ g +
        LinearMap.det (scalarTwist ρ χ g) • (1 : Module.End k W) = 0) :
    Nonempty ((scalarTwist ρ χ).Equiv σ) := by
  let R := scalarTwist ρ χ
  let : R.IsIrreducible := (scalarTwistSubrepresentationOrderIso ρ χ).isSimpleOrder
  have hR : Continuous fun g => LinearMap.toMatrix b b (R g) := by
    simp only [R, scalarTwist_apply, map_smul]
    exact hχ.smul hρ
  obtain ⟨e, he⟩ := exists_equivariant_copies_of_quadratic_on_dense R σ
    (m := 1) (by rwa [mul_one]) b c hR hσ hD hquad
  let F := e.trans (LinearEquiv.funUnique (Fin 1) k U)
  refine ⟨(Representation.Equiv.mk F fun g => ?_).symm⟩
  apply LinearMap.ext
  intro x
  exact he g x 0

end ScalarTwist

/-- The good-prime Hecke coefficient and nebentypus of a primitive form
after specialization to the target coefficient field. -/
def specializedPrimitivePrimeValues (L : ℕ) (S : Set ℕ) (k : Type) [Field k]
    {ε : DirichletCharacter ℂ L} {g : CuspForm (CongruenceSubgroup.Gamma1 L) 2}
    (f : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket L S (dvd_refl L) ε g)).range →+* k)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓL : ¬ ℓ ∣ L) (hℓS : ℓ ∉ S) : k × k :=
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket L S (dvd_refl L) ε g)
  (f (ev.rangeRestrict (MvPolynomial.X (.inl ⟨ℓ, hℓ, hℓL, hℓS⟩))),
    f (ev.rangeRestrict (MvPolynomial.X
      (.inr (ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓL))))))

section Primitive

variable (M N : ℕ) [NeZero M] [NeZero N]
variable (H : Subgroup (ZMod M)ˣ) (K : Subgroup (ZMod N)ˣ) (S S' : Set ℕ)
variable (p : ℕ) [Fact p.Prime]

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "k" => PadicAlgCl p
local notation "I₁" => IntermediateTateEigencharacters M H S p k
local notation "I₂" => IntermediateTateEigencharacters N K S' p k
local notation "E₁" => fun a : I₁ => heckeEigenspace (intermediateGoodTateOperator M H S p k) a.val
local notation "E₂" => fun a : I₂ => heckeEigenspace (intermediateGoodTateOperator N K S' p k) a.val
local notation "ρ" => intermediateTateEigenrepresentation M H S p k
local notation "σ" => intermediateTateEigenrepresentation N K S' p k

local instance : Module.Finite ℤ_[p] (TateModule p (JH M H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH M p H).1

local instance : Module.Finite ℤ_[p] (TateModule p (JH N K)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH N p K).1

local instance (a : I₁) : AddCommGroup (E₁ a) := Submodule.addCommGroup _
local instance (a : I₂) : AddCommGroup (E₂ a) := Submodule.addCommGroup _
local instance (a : I₁) : Module.Free k (E₁ a) := Module.Free.of_divisionRing k (E₁ a)
local instance (a : I₂) : Module.Free k (E₂ a) := Module.Free.of_divisionRing k (E₂ a)
local instance (a : I₁) : Module.Finite k (E₁ a) :=
  Module.Finite.of_injective (E₁ a).subtype Subtype.val_injective
local instance (a : I₂) : Module.Finite k (E₂ a) :=
  Module.Finite.of_injective (E₂ a).subtype Subtype.val_injective

set_option maxHeartbeats 850000 in
/-- The good-prime coefficient twist and the squared-character nebentypus
twist imply an isomorphism of the two rank-two arithmetic blocks.
The Frobenius polynomials are in the classical normalization. The source
block is assumed irreducible, and the prescribed scalar character is continuous. -/
theorem nonempty_equiv_scalarTwist_intermediateTateEigenrepresentation_of_goodFrobenius
    (a : I₁) (a' : I₂) (hdim : Module.finrank k (E₁ a) = 2)
    (hdim' : Module.finrank k (E₂ a') = 2) (hIrr : (ρ a).IsIrreducible)
    (χ : Gal →* kˣ) (hχ : Continuous fun γ => (χ γ : k))
    (B : Finset ℕ)
    (t d t' d' : ℕ → k)
    (hfrob : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ∉ B →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
        ∀ γ : Gal, A.IsFrobeniusAt γ ℓ →
          LinearMap.charpoly (R := k) (M := E₁ a) (ρ a γ) =
            X ^ 2 - C (t ℓ) * X + C ((ℓ : k) * d ℓ) ∧
          LinearMap.charpoly (R := k) (M := E₂ a') (σ a' γ) =
            X ^ 2 - C (t' ℓ) * X + C ((ℓ : k) * d' ℓ))
    (htwist : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ∉ B →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
        ∀ γ : Gal, A.IsFrobeniusAt γ ℓ →
          t' ℓ = (χ γ : k) * t ℓ ∧ d' ℓ = (χ γ : k) ^ 2 * d ℓ) :
    Nonempty ((scalarTwist (ρ a) χ).Equiv (σ a')) := by
  let b := Module.finBasisOfFinrankEq k (E₁ a) hdim
  let c := Module.finBasisOfFinrankEq k (E₂ a') hdim'
  let : (ρ a).IsIrreducible := hIrr
  have hcont := continuous_padicInt_algebraMap_padicAlgCl p
  refine nonempty_equiv_scalarTwist_of_quadratic_on_dense (ρ a) (σ a') χ hdim' b c
    (continuous_intermediateTateEigenmatrix M H p k hcont S a b)
    (continuous_intermediateTateEigenmatrix N K p k hcont S' a' c)
    hχ (dense_goodFrobeniusConjugates B) ?_
  rintro γ ⟨ℓ, A, τ, β, hℓ, hB, hA, hτ, rfl⟩
  apply representation_quadratic_of_conjugate (scalarTwist (ρ a) χ) (σ a') τ β
  obtain ⟨hF, hF'⟩ := hfrob ℓ hℓ hB A hA τ hτ
  obtain ⟨ht, hd⟩ := htwist ℓ hℓ hB A hA τ hτ
  obtain ⟨htr, hdet⟩ := trace_det_of_rankTwo_charpoly (ρ a τ) (t ℓ) ((ℓ : k) * d ℓ) hdim hF
  have htrχ : LinearMap.trace k (E₁ a) (scalarTwist (ρ a) χ τ) = t' ℓ := by
    rw [scalarTwist_apply, map_smul, htr, ht, smul_eq_mul]
  have hdetχ : LinearMap.det (scalarTwist (ρ a) χ τ) = (ℓ : k) * d' ℓ := by
    rw [scalarTwist_apply, LinearMap.det_smul, hdim, hdet, hd]
    ring
  rw [htrχ, hdetχ]
  have h := LinearMap.aeval_self_charpoly (σ a' τ)
  rw [hF'] at h
  simpa only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul] using h

variable {ε : DirichletCharacter ℂ M} {g : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
variable {ε' : DirichletCharacter ℂ N} {g' : CuspForm (CongruenceSubgroup.Gamma1 N) 2}

local notation "ev₁" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S (dvd_refl M) ε g)
local notation "ev₂" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S' (dvd_refl N) ε' g')

set_option maxHeartbeats 1400000 in
/-- The prescribed good-prime coefficient twist of two primitive forms
induces an isomorphism between their classically normalized arithmetic
Tate representations. Frobenius compatibility is supplied by the actual
primitive realization. -/
theorem exists_equiv_scalarTwist_of_primitivePackets
    (hg : CuspForm.IsPrimitiveForm ε g) (hg' : CuspForm.IsPrimitiveForm ε' g')
    (hS : S.Finite) (hS' : S'.Finite)
    (htriv : ∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl M) ε (u : ZMod M) = 1)
    (htriv' : ∀ u : (ZMod N)ˣ, u ∈ K → DirichletCharacter.changeLevel (dvd_refl N) ε' (u : ZMod N) = 1)
    (f : (ev₁).range →+* k) (f' : (ev₂).range →+* k)
    (hIrr : ∀ a : I₁, (∀ j, a.val j = f ((ev₁).rangeRestrict (conjugatePrimitivePacketPolynomial M S j))) →
      (ρ a).IsIrreducible)
    (χ : Gal →* kˣ) (hχ : Continuous fun γ => (χ γ : k))
    (B : Finset ℕ)
    (hgood : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ∉ B → ¬ ℓ ∣ M ∧ ¬ ℓ ∣ N ∧ ℓ ∉ S ∧ ℓ ∉ S' ∧ ℓ ≠ p)
    (htwist : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hB : ℓ ∉ B),
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
        ∀ γ : Gal, A.IsFrobeniusAt γ ℓ →
          let q := specializedPrimitivePrimeValues M S k f hℓ (hgood ℓ hℓ hB).1 (hgood ℓ hℓ hB).2.2.1
          let q' := specializedPrimitivePrimeValues N S' k f' hℓ (hgood ℓ hℓ hB).2.1 (hgood ℓ hℓ hB).2.2.2.1
          q'.1 = (χ γ : k) * q.1 ∧ q'.2 = (χ γ : k) ^ 2 * q.2) :
    ∃ (a : I₁) (a' : I₂),
      Module.finrank k (E₁ a) = 2 ∧ Module.finrank k (E₂ a') = 2 ∧
      (∀ j, a.val j = f ((ev₁).rangeRestrict (conjugatePrimitivePacketPolynomial M S j))) ∧
      (∀ j, a'.val j = f' ((ev₂).rangeRestrict (conjugatePrimitivePacketPolynomial N S' j))) ∧
      Nonempty ((scalarTwist (ρ a) χ).Equiv (σ a')) := by
  classical
  obtain ⟨a, _, hdim, _, ha, _, hF₁, _, _⟩ :=
    exists_classicallyNormalized_primitiveTateQuotient M S H p k hg hS htriv f
  obtain ⟨a', _, hdim', _, ha', _, hF₂, _, _⟩ :=
    exists_classicallyNormalized_primitiveTateQuotient N S' K p k hg' hS' htriv' f'
  let q (ℓ : ℕ) : k × k :=
    if h : ℓ.Prime ∧ ℓ ∉ B then
      specializedPrimitivePrimeValues M S k f h.1 (hgood ℓ h.1 h.2).1 (hgood ℓ h.1 h.2).2.2.1
    else (0, 0)
  let q' (ℓ : ℕ) : k × k :=
    if h : ℓ.Prime ∧ ℓ ∉ B then
      specializedPrimitivePrimeValues N S' k f' h.1 (hgood ℓ h.1 h.2).2.1 (hgood ℓ h.1 h.2).2.2.2.1
    else (0, 0)
  refine ⟨a, a', hdim, hdim', ha, ha', ?_⟩
  refine nonempty_equiv_scalarTwist_intermediateTateEigenrepresentation_of_goodFrobenius
    M N H K S S' p a a' hdim hdim' (hIrr a ha) χ hχ B
    (fun ℓ => (q ℓ).1) (fun ℓ => (q ℓ).2) (fun ℓ => (q' ℓ).1) (fun ℓ => (q' ℓ).2) ?_ ?_
  · intro ℓ hℓ hB A hA γ hγ
    obtain ⟨hℓM, hℓN, hℓS, hℓS', hℓp⟩ := hgood ℓ hℓ hB
    have hu : ℓ.Prime ∧ ℓ ∉ B := ⟨hℓ, hB⟩
    constructor
    · simpa only [q, dite_eq_left hu, specializedPrimitivePrimeValues, Prod.fst, Prod.snd] using hF₁ ℓ hℓ hℓS hℓM hℓp A hA γ hγ
    · simpa only [q', dite_eq_left hu, specializedPrimitivePrimeValues, Prod.fst, Prod.snd] using hF₂ ℓ hℓ hℓS' hℓN hℓp A hA γ hγ
  · intro ℓ hℓ hB A hA γ hγ
    have hu : ℓ.Prime ∧ ℓ ∉ B := ⟨hℓ, hB⟩
    simpa only [q, q', dite_eq_left hu] using htwist ℓ hℓ hB A hA γ hγ

set_option maxHeartbeats 850000 in
/-- A nontrivial quadratic self-twist of the specialized good Hecke
coefficients splits the actual primitive Tate block into two character
lines on the kernel of the twisting character. -/
theorem exists_character_coordinates_of_primitivePacket_quadraticSelfTwist
    (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
    (htriv : ∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl M) ε (u : ZMod M) = 1)
    (f : (ev₁).range →+* k)
    (hIrr : ∀ a : I₁, (∀ j, a.val j = f ((ev₁).rangeRestrict (conjugatePrimitivePacketPolynomial M S j))) →
      (ρ a).IsIrreducible)
    (χ : Gal →* kˣ) (hχ : Continuous fun γ => (χ γ : k)) (hχ₀ : χ ≠ 1)
    (hχ₂ : ∀ γ, χ γ ^ 2 = 1)
    (B : Finset ℕ)
    (hgood : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ∉ B → ¬ ℓ ∣ M ∧ ℓ ∉ S ∧ ℓ ≠ p)
    (htwist : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hB : ℓ ∉ B),
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
        ∀ γ : Gal, A.IsFrobeniusAt γ ℓ →
          let q := specializedPrimitivePrimeValues M S k f hℓ (hgood ℓ hℓ hB).1 (hgood ℓ hℓ hB).2.1
          q.1 = (χ γ : k) * q.1) :
    ∃ a : I₁, Module.finrank k (E₁ a) = 2 ∧
      (∀ j, a.val j = f ((ev₁).rangeRestrict (conjugatePrimitivePacketPolynomial M S j))) ∧
      ∃ (e : E₁ a ≃ₗ[k] (Fin 2 → k)) (φ : Fin 2 → χ.ker →* kˣ),
        ∀ (γ : χ.ker) (x : E₁ a) (i : Fin 2), e (ρ a γ x) i = (φ i γ : k) * e x i := by
  have hgood' (ℓ : ℕ) (hℓ : ℓ.Prime) (hB : ℓ ∉ B) :
      ¬ ℓ ∣ M ∧ ¬ ℓ ∣ M ∧ ℓ ∉ S ∧ ℓ ∉ S ∧ ℓ ≠ p := by
    obtain ⟨hℓM, hℓS, hℓp⟩ := hgood ℓ hℓ hB
    exact ⟨hℓM, hℓM, hℓS, hℓS, hℓp⟩
  obtain ⟨a, a', hdim, _, ha, ha', ⟨e⟩⟩ :=
    exists_equiv_scalarTwist_of_primitivePackets M M H H S S p hg hg hS hS htriv htriv
      f f hIrr χ hχ B hgood' (fun ℓ hℓ hB A hA γ hγ => by
        refine ⟨htwist ℓ hℓ hB A hA γ hγ, ?_⟩
        have hsq : (χ γ : k) ^ 2 = 1 := by
          simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
            congrArg (fun u : kˣ => (u : k)) (hχ₂ γ)
        rw [hsq, one_mul])
  have haa' : a = a' := Subtype.ext (funext fun j => (ha j).trans (ha' j).symm)
  subst a'
  exact ⟨a, hdim, ha, exists_character_coordinates_of_quadratic_selfTwist (ρ a) hdim χ hχ₀ hχ₂ e.symm⟩

end Primitive

#print axioms specializedPrimitivePrimeValues
#print axioms scalarTwistSubrepresentationOrderIso
#print axioms nonempty_equiv_scalarTwist_of_quadratic_on_dense
#print axioms nonempty_equiv_scalarTwist_intermediateTateEigenrepresentation_of_goodFrobenius
#print axioms exists_equiv_scalarTwist_of_primitivePackets
#print axioms exists_character_coordinates_of_primitivePacket_quadraticSelfTwist

end

end Paper60.OggPort
