import CheckPrimitiveNewformRepresentationTauCetiReverse
import CheckPrimitiveNewformRepresentationCMCharacter
import TauCeti.NumberTheory.ModularForms.Newforms.Twist

/-! # Classical primitive twists and the arithmetic restriction comparison -/

set_option autoImplicit false

namespace Paper60.OggPort

open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Paper60.OggHecke
open scoped ModularForm TensorProduct

noncomputable section

private theorem toUnitHom_mul_sq {L : ℕ} (a b : DirichletCharacter ℂ L) :
    (a * b ^ 2).toUnitHom = a.toUnitHom * b.toUnitHom ^ 2 := by
  apply MonoidHom.ext
  intro u
  apply Units.ext
  simp only [pow_two, MulChar.coe_toUnitHom, MulChar.mul_apply, MonoidHom.mul_apply, Units.val_mul]

section Classical

variable {N M R : ℕ} [NeZero N] [NeZero M] [NeZero R] {k : ℤ}
variable {ε : DirichletCharacter ℂ N} {g : CuspForm (Gamma1 N) k}
variable {ε' : DirichletCharacter ℂ R} {g' : CuspForm (Gamma1 R) k}

/-- The primitive twist of a Tau Ceti newform has nebentypus `εψ²` as an
FLT Dirichlet character at every common multiple of the three levels. -/
theorem tauceti_primitiveTwist_dirichletLift_changeLevel (F : Newform N k)
    (ψ : DirichletCharacter ℂ M) {L : ℕ} [NeZero L]
    (hT : F.primitiveTwistLevel ψ ∣ L) (hN : N ∣ L) (hM : M ∣ L) :
    DirichletCharacter.changeLevel hT (F.primitiveTwist ψ).dirichletLift =
      DirichletCharacter.changeLevel hN F.dirichletLift *
        (DirichletCharacter.changeLevel hM ψ) ^ 2 := by
  apply MulChar.equivToUnitHom.injective
  change (DirichletCharacter.changeLevel hT (F.primitiveTwist ψ).dirichletLift).toUnitHom = _
  rw [← MulChar.toUnitHom_eq, toUnitHom_mul_sq, (F.primitiveTwist ψ).changeLevel_dirichletLift_toUnitHom,
    F.changeLevel_dirichletLift_toUnitHom, DirichletCharacter.changeLevel_toUnitHom]
  exact F.primitiveTwist_χ_comp_unitsMap ψ hT hN hM

/-- A primitive FLT form has a classical primitive twist, which is again an
FLT primitive form. Its level divides `N * M * M` and its Fourier
coefficients away from `N * M` are the Dirichlet-twisted coefficients. -/
theorem exists_tauceti_primitiveTwist_of_flt_primitiveForm
    (hg : CuspForm.IsPrimitiveForm ε g) (ψ : DirichletCharacter ℂ M) :
    ∃ F : Newform N k, F.toCuspForm = g ∧ F.dirichletLift = ε ∧
      let F' := F.primitiveTwist ψ
      CuspForm.IsPrimitiveForm F'.dirichletLift F'.toCuspForm ∧
        F.primitiveTwistLevel ψ ∣ N * M * M ∧
        (∀ (L : ℕ) [NeZero L] (hT : F.primitiveTwistLevel ψ ∣ L) (hN : N ∣ L) (hM : M ∣ L),
          DirichletCharacter.changeLevel hT F'.dirichletLift =
            DirichletCharacter.changeLevel hN ε * (DirichletCharacter.changeLevel hM ψ) ^ 2) ∧
        ∀ (ℓ : ℕ), ℓ.Prime → ℓ.Coprime N → ℓ.Coprime M →
          qCoeff F'.toCuspForm ℓ = ψ (ℓ : ZMod M) * qCoeff g ℓ := by
  obtain ⟨F, hF, hFχ⟩ := exists_tauceti_newform_eq_of_flt_isPrimitiveForm hg
  refine ⟨F, hF, hFχ, flt_isPrimitiveForm_of_tauceti_newform (F.primitiveTwist ψ),
    F.primitiveTwistLevel_dvd ψ (dvd_mul_right _ _) ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact dvd_mul_left _ _
  · intro L _ hT hN hM
    rw [← hFχ]
    exact tauceti_primitiveTwist_dirichletLift_changeLevel F ψ hT hN hM
  · intro ℓ hℓ hℓN hℓM
    rw [← hF]
    exact F.qExpansion_coeff_primitiveTwist ψ hℓ hℓN hℓM

/-- A prescribed FLT primitive packet with the twisted good coefficients
and the lifted character `εψ²` has the exact level and cusp form of the
classical primitive twist. The prime comparison allows any finite omission. -/
theorem tauceti_primitiveTwist_level_eq_of_flt_primitivePackets
    (hg : CuspForm.IsPrimitiveForm ε g) (hg' : CuspForm.IsPrimitiveForm ε' g')
    (ψ : DirichletCharacter ℂ M) {L : ℕ} [NeZero L] (hN : N ∣ L) (hM : M ∣ L) (hR : R ∣ L)
    (hχ : DirichletCharacter.changeLevel hR ε' = DirichletCharacter.changeLevel hN ε *
      (DirichletCharacter.changeLevel hM ψ) ^ 2)
    (S : Finset ℕ)
    (hcoeff : ∀ (ℓ : ℕ), ℓ.Prime → ℓ.Coprime L → ℓ ∉ S →
      qCoeff g' ℓ = ψ (ℓ : ZMod M) * qCoeff g ℓ) :
    ∃ F : Newform N k, F.toCuspForm = g ∧ F.dirichletLift = ε ∧
      R = F.primitiveTwistLevel ψ ∧
      (⇑g' : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm := by
  obtain ⟨F, hF, hFχ⟩ := exists_tauceti_newform_eq_of_flt_isPrimitiveForm hg
  obtain ⟨F', hF', hF'χ⟩ := exists_tauceti_newform_eq_of_flt_isPrimitiveForm hg'
  have hu := congrArg MulChar.toUnitHom hχ
  rw [← hF'χ, ← hFχ, toUnitHom_mul_sq, F'.changeLevel_dirichletLift_toUnitHom,
    F.changeLevel_dirichletLift_toUnitHom, DirichletCharacter.changeLevel_toUnitHom] at hu
  obtain ⟨hlevel, hform⟩ := F.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist
    ψ F' hR hN hM hu (S := S) (fun ℓ hℓ hℓL hS => by
      change qCoeff F'.toCuspForm ℓ = ψ (ℓ : ZMod M) * qCoeff F.toCuspForm ℓ
      rw [hF', hF]
      exact hcoeff ℓ hℓ hℓL hS)
  exact ⟨F, hF, hFχ, hlevel, hF' ▸ hform⟩

end Classical

section DirichletGalois

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M)
variable {E : Type} [Field E] (ι : ℂ →+* E)
variable (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

/-- The specialized Dirichlet character of the absolute Galois group. Its
finite label is read from the action on the chosen cyclotomic field. -/
def dirichletGaloisCharacter : Gal →* Eˣ :=
  ((Units.map ι.toMonoidHom).comp ψ.toUnitHom).comp (levelCyclotomicCharacter M κ)

/-- A finite Dirichlet Galois character is continuous in the Krull topology. -/
theorem continuous_dirichletGaloisCharacter [TopologicalSpace E] :
    Continuous (fun γ : Gal => (dirichletGaloisCharacter ψ ι κ γ : E)) :=
  continuous_comp_levelCyclotomicCharacter M κ (fun u => ι (ψ (u : ZMod M)))

/-- Arithmetic Frobenius acts on the specialized Dirichlet character by
the classical Dirichlet value away from its modulus. -/
theorem dirichletGaloisCharacter_frobenius
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)
    (γ : Gal) (hγ : A.IsFrobeniusAt γ ℓ) :
    (dirichletGaloisCharacter ψ ι κ γ : E) = ι (ψ (ℓ : ZMod M)) := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  change ι (ψ (↑(levelCyclotomicCharacter M κ γ) : ZMod M)) = _
  rw [levelCyclotomicCharacter_of_isFrobeniusAt M κ hℓM A hA γ hγ,
    primeDiamond, ZMod.coe_unitOfCoprime]

end DirichletGalois


section Restriction

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

private theorem changeLevel_apply_natCast_of_coprime
    {N L : ℕ} (ε : DirichletCharacter ℂ N) (hN : N ∣ L)
    {p : ℕ} (hpL : p.Coprime L) :
    DirichletCharacter.changeLevel hN ε (p : ZMod L) = ε (p : ZMod N) := by
  rw [← ZMod.coe_unitOfCoprime p hpL, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    ZMod.coe_unitOfCoprime, ZMod.cast_natCast hN]

private theorem specializedPrimitivePrimeValues_ringHom
    (N : ℕ) (S : Set ℕ) {E : Type} [Field E] (ι : ℂ →+* E)
    {ε : DirichletCharacter ℂ N} {g : CuspForm (Gamma1 N) 2}
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hℓS : ℓ ∉ S) :
    let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)
    specializedPrimitivePrimeValues N S E (ι.comp ev.range.subtype) hℓ hℓN hℓS =
      (ι (qCoeff g ℓ), ι (ε (ℓ : ZMod N))) := by
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)
  let u := ZMod.unitOfCoprime ℓ ((hℓ.coprime_iff_not_dvd).mpr hℓN)
  apply Prod.ext
  · change ι (ev (MvPolynomial.X (.inl ⟨ℓ, hℓ, hℓN, hℓS⟩))) = _
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  · change ι (ev (MvPolynomial.X (.inr u))) = _
    rw [MvPolynomial.eval₂Hom_X', primitivePacket, DirichletCharacter.changeLevel_self,
      ZMod.coe_unitOfCoprime]

variable (N M R : ℕ) [NeZero N] [NeZero M] [NeZero R]
variable (H : Subgroup (ZMod N)ˣ) (K : Subgroup (ZMod R)ˣ) (S S' : Set ℕ)
variable (p : ℕ) [Fact p.Prime]

local notation "E" => PadicAlgCl p
local notation "I₀" => IntermediateTateEigencharacters N H S p E
local notation "I₁" => IntermediateTateEigencharacters R K S' p E
local notation "V₀" => fun a : I₀ => heckeEigenspace (intermediateGoodTateOperator N H S p E) a.val
local notation "V₁" => fun a : I₁ => heckeEigenspace (intermediateGoodTateOperator R K S' p E) a.val
local notation "ρ" => intermediateTateEigenrepresentation N H S p E
local notation "σ" => intermediateTateEigenrepresentation R K S' p E

variable {ε : DirichletCharacter ℂ N} {g : CuspForm (Gamma1 N) 2}
variable {ε' : DirichletCharacter ℂ R} {g' : CuspForm (Gamma1 R) 2}

local notation "ev₀" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) ε g)
local notation "ev₁" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket R S' (dvd_refl R) ε' g')

set_option maxHeartbeats 1500000 in
/-- The Dirichlet-twist direction of Lemma 3.1(a) on the actual primitive Tate
blocks. Matching the classical coefficients outside a finite set and the
lifted nebentypus gives a scalar twist of the Galois representations. On any
subgroup killed by the specialized Dirichlet character, the restrictions
are isomorphic. -/
theorem exists_restrictEquiv_of_flt_primitiveDirichletTwist
    (hg : CuspForm.IsPrimitiveForm ε g) (hg' : CuspForm.IsPrimitiveForm ε' g')
    (hS : S.Finite) (hS' : S'.Finite)
    (htriv : ∀ u : (ZMod N)ˣ, u ∈ H → DirichletCharacter.changeLevel (dvd_refl N) ε (u : ZMod N) = 1)
    (htriv' : ∀ u : (ZMod R)ˣ, u ∈ K → DirichletCharacter.changeLevel (dvd_refl R) ε' (u : ZMod R) = 1)
    (ι : ℂ →+* E)
    (hIrr : ∀ a : I₀, (∀ j, a.val j = ι ((ev₀) (conjugatePrimitivePacketPolynomial N S j))) →
      (ρ a).IsIrreducible)
    (ψ : DirichletCharacter ℂ M) {L : ℕ} [NeZero L] (hN : N ∣ L) (hM : M ∣ L) (hR : R ∣ L)
    (hχ : DirichletCharacter.changeLevel hR ε' = DirichletCharacter.changeLevel hN ε *
      (DirichletCharacter.changeLevel hM ψ) ^ 2)
    (B₀ : Finset ℕ)
    (hcoeff : ∀ (ℓ : ℕ), ℓ.Prime → ℓ.Coprime L → ℓ ∉ B₀ →
      qCoeff g' ℓ = ψ (ℓ : ZMod M) * qCoeff g ℓ)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) (J : Subgroup Gal)
    (hJ : J ≤ (dirichletGaloisCharacter ψ ι κ).ker) :
    ∃ (a : I₀) (a' : I₁),
      Module.finrank E (V₀ a) = 2 ∧ Module.finrank E (V₁ a') = 2 ∧
      (∀ j, a.val j = ι ((ev₀) (conjugatePrimitivePacketPolynomial N S j))) ∧
      (∀ j, a'.val j = ι ((ev₁) (conjugatePrimitivePacketPolynomial R S' j))) ∧
      Nonempty (Representation.Equiv ((ρ a).comp J.subtype) ((σ a').comp J.subtype)) := by
  classical
  let χ := dirichletGaloisCharacter ψ ι κ
  let B := B₀ ∪ hS.toFinset ∪ hS'.toFinset ∪ L.primeFactors ∪ {p}
  have houtside (ℓ : ℕ) (hℓ : ℓ.Prime) (hB : ℓ ∉ B) :
      ℓ.Coprime L ∧ ℓ ∉ B₀ ∧ ℓ ∉ S ∧ ℓ ∉ S' ∧ ℓ ≠ p := by
    simp only [B, Finset.mem_union, Finset.mem_singleton] at hB
    refine ⟨hℓ.coprime_iff_not_dvd.mpr fun h =>
        hB (Or.inl (Or.inr (Nat.mem_primeFactors.mpr ⟨hℓ, h, NeZero.ne L⟩))),
      fun h => hB (Or.inl (Or.inl (Or.inl (Or.inl h)))),
      fun h => hB (Or.inl (Or.inl (Or.inl (Or.inr (hS.mem_toFinset.mpr h))))),
      fun h => hB (Or.inl (Or.inl (Or.inr (hS'.mem_toFinset.mpr h)))),
      fun h => hB (Or.inr h)⟩
  have hgood (ℓ : ℕ) (hℓ : ℓ.Prime) (hB : ℓ ∉ B) :
      ¬ ℓ ∣ N ∧ ¬ ℓ ∣ R ∧ ℓ ∉ S ∧ ℓ ∉ S' ∧ ℓ ≠ p := by
    obtain ⟨hcop, _, hℓS, hℓS', hℓp⟩ := houtside ℓ hℓ hB
    exact ⟨hℓ.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hN),
      hℓ.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hR), hℓS, hℓS', hℓp⟩
  obtain ⟨a, a', ha, ha', hval, hval', ⟨e⟩⟩ :=
    exists_equiv_scalarTwist_of_primitivePackets N R H K S S' p hg hg' hS hS' htriv htriv'
      (ι.comp (ev₀).range.subtype) (ι.comp (ev₁).range.subtype) hIrr χ
      (continuous_dirichletGaloisCharacter ψ ι κ) B hgood (by
        intro ℓ hℓ hB A hA γ hγ
        obtain ⟨hcop, hℓB₀, _, _, _⟩ := houtside ℓ hℓ hB
        have hψ := dirichletGaloisCharacter_frobenius ψ ι κ hℓ
          (hℓ.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hM)) A hA γ hγ
        have hneb := DFunLike.congr_fun hχ (ℓ : ZMod L)
        simp only [pow_two, MulChar.mul_apply, changeLevel_apply_natCast_of_coprime _ _ hcop] at hneb
        simp only [specializedPrimitivePrimeValues_ringHom, χ, hψ]
        constructor
        · rw [hcoeff ℓ hℓ hcop hℓB₀, map_mul]
        · rw [hneb, map_mul, map_mul, pow_two, mul_comm])
  refine ⟨a, a', ha, ha', hval, hval', ⟨Representation.Equiv.mk e.toLinearEquiv ?_⟩⟩
  intro γ
  apply LinearMap.ext
  intro x
  have he := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (γ : Gal) x
  have hγ : χ (γ : Gal) = 1 := hJ γ.property
  change e.toLinearEquiv (ρ a γ x) = σ a' γ (e.toLinearEquiv x)
  simpa only [scalarTwist_apply, LinearMap.smul_apply, hγ, Units.val_one, one_smul,
    Representation.Equiv.toLinearEquiv_apply] using he

end Restriction

#print axioms tauceti_primitiveTwist_dirichletLift_changeLevel
#print axioms exists_tauceti_primitiveTwist_of_flt_primitiveForm
#print axioms tauceti_primitiveTwist_level_eq_of_flt_primitivePackets
#print axioms dirichletGaloisCharacter
#print axioms continuous_dirichletGaloisCharacter
#print axioms dirichletGaloisCharacter_frobenius
#print axioms exists_restrictEquiv_of_flt_primitiveDirichletTwist

end

end Paper60.OggPort
