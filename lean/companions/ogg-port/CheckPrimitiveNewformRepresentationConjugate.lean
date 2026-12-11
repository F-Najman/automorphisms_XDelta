import CheckPrimitiveNewformRepresentation
import CheckPrimitiveNewformRepresentationQuotient
import Theorems.Thm_CuspForm_conj_heckeEigenvalue_eq_of_hasNebentypus
import Theorems.Thm_CuspForm_exists_gamma1_apply_eq_conj_and_qCoeff_eq_conj
import Theorems.Thm_CuspForm_isPrimitiveForm_inv_of_qCoeff_eq_conj

/-! # The classical newform normalization on the actual arithmetic Tate module -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Polynomial ModularFormClass
open scoped TensorProduct

noncomputable section

variable (M : ℕ) [NeZero M] (S : Set ℕ)
variable {ε : DirichletCharacter ℂ M} {g g' : CuspForm (CongruenceSubgroup.Gamma1 M) 2}

local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S (dvd_refl M) ε g)
local notation "ev'" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S (dvd_refl M) ε⁻¹ g')

omit [NeZero M] in
private theorem primitivePacket_diamond_sameLevel (d : (ZMod M)ˣ) :
    primitivePacket M S (dvd_refl M) ε g (.inr d) = ε (d : ZMod M) := by
  rw [primitivePacket, DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.cast_id]

omit [NeZero M] in
private theorem dirichlet_inv_apply_unit (d : (ZMod M)ˣ) :
    ε⁻¹ (d : ZMod M) = ε (↑(d⁻¹) : ZMod M) := by
  rw [MulChar.inv_apply (R := ZMod M) ε (d : ZMod M), Ring.inverse_unit]

omit [NeZero M] in
/-- Express the native generators of the conjugate packet through the original
Hecke and diamond generators. The native Hecke generator acquires the inverse
diamond of its prime. -/
def conjugatePrimitivePacketPolynomial :
    GoodHeckeGen M S → MvPolynomial (GoodHeckeGen M S) ℤ
  | .inl q =>
    let d := ZMod.unitOfCoprime q.val ((Nat.Prime.coprime_iff_not_dvd q.property.1).mpr q.property.2.1)
    MvPolynomial.X (.inl q) * MvPolynomial.X (.inr d⁻¹)
  | .inr d => MvPolynomial.X (.inr d⁻¹)

theorem eval_conjugatePrimitivePacketPolynomial (hg : CuspForm.IsPrimitiveForm ε g)
    (hq : ∀ n : ℕ, qCoeff g' n = starRingEnd ℂ (qCoeff g n))
    (j : GoodHeckeGen M S) :
    (ev) (conjugatePrimitivePacketPolynomial M S j) = (ev') (MvPolynomial.X j) := by
  rcases j with q | d
  · have hg₀ : g ≠ 0 := by
      intro hz
      have h := hg.isEigenformWith.qCoeff_one
      simp [hz, ModularFormClass.qCoeff, UpperHalfPlane.qExpansion_zero] at h
    let u := ZMod.unitOfCoprime q.val ((Nat.Prime.coprime_iff_not_dvd q.property.1).mpr q.property.2.1)
    have h := CuspForm.conj_heckeEigenvalue_eq_of_hasNebentypus M 2 ε g hg₀
      hg.isEigenformWith.hasNebentypus q.val q.property.1 q.property.2.1 (qCoeff g q.val)
      (hg.isEigenformWith.hecke_of_not_dvd q.property.1 q.property.2.1)
    simp only [conjugatePrimitivePacketPolynomial, map_mul, MvPolynomial.eval₂Hom_X']
    rw [primitivePacket_diamond_sameLevel M S (g := g)]
    change qCoeff g q.val * ε (↑(u⁻¹) : ZMod M) = qCoeff g' q.val
    rw [hq, h]
    change qCoeff g q.val * ε (↑(u⁻¹) : ZMod M) = ε⁻¹ (u : ZMod M) * qCoeff g q.val
    rw [dirichlet_inv_apply_unit, mul_comm]
  · rw [conjugatePrimitivePacketPolynomial, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
      primitivePacket_diamond_sameLevel M S (g := g), primitivePacket_diamond_sameLevel M S (g := g'),
      dirichlet_inv_apply_unit]

/-- The good-coefficient ring of the conjugate primitive form is contained in
the original coefficient ring as a subring of `ℂ`. -/
theorem conjugatePrimitivePacket_range_le (hg : CuspForm.IsPrimitiveForm ε g)
    (hq : ∀ n : ℕ, qCoeff g' n = starRingEnd ℂ (qCoeff g n)) :
    (ev').range ≤ (ev).range := by
  rintro x ⟨P, rfl⟩
  induction P using MvPolynomial.induction_on with
  | C n =>
      exact ⟨MvPolynomial.C n, by simp⟩
  | add P Q hP hQ =>
      rw [map_add]
      exact add_mem hP hQ
  | mul_X P j hP =>
      rw [map_mul]
      exact mul_mem hP ⟨conjugatePrimitivePacketPolynomial M S j,
        eval_conjugatePrimitivePacketPolynomial M S hg hq j⟩

variable (H : Subgroup (ZMod M)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
local notation "V" => TateModule p (JH M H)
local notation "T" => intermediateGoodTateOperator M H S p k
local notation "ρ" => intermediateTateRepresentation M H p k
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "E" => fun a : I => heckeEigenspace T a.val
local notation "σ" => intermediateTateEigenrepresentation M H S p k

local instance : Module.Finite ℤ_[p] V :=
  (moduleFinite_and_free_padicInt_tateModule_jH M p H).1

local instance (a : I) : AddCommGroup (E a) := Submodule.addCommGroup _
local instance (a : I) : Module.Free k (E a) := Module.Free.of_divisionRing k (E a)
local instance (a : I) : Module.Finite k (E a) :=
  Module.Finite.of_injective (E a).subtype Subtype.val_injective

set_option maxHeartbeats 800000 in
/-- Each specialized primitive form at level `M` has an actual rank-two
arithmetic Tate quotient with its classical Frobenius polynomial, using the
native block of the conjugate primitive packet. The displayed generator law
also gives the original nebentypus on the inverse-labeled geometric diamond. -/
theorem exists_classicallyNormalized_primitiveTateQuotient
    (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
    (htriv : ∀ d : (ZMod M)ˣ, d ∈ H → DirichletCharacter.changeLevel (dvd_refl M) ε (d : ZMod M) = 1)
    (f : (ev).range →+* k) :
    ∃ a : I, ∃ π : Representation.IntertwiningMap ρ (σ a),
      Module.finrank k (E a) = 2 ∧ Function.Surjective π ∧
      (∀ j, a.val j = f ((ev).rangeRestrict (conjugatePrimitivePacketPolynomial M S j))) ∧
      (∀ j v, π (T j v) =
        f ((ev).rangeRestrict (conjugatePrimitivePacketPolynomial M S j)) • π v) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) (hℓM : ¬ ℓ ∣ M), ℓ ≠ p →
        ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
          ∀ γ : Gal, A.IsFrobeniusAt γ ℓ →
            let u := ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)
            let t := f ((ev).rangeRestrict (MvPolynomial.X (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩)))
            let d := f ((ev).rangeRestrict (MvPolynomial.X (.inr u)))
            LinearMap.charpoly (R := k) (M := E a) (σ a γ) = X ^ 2 - C t * X + C ((ℓ : k) * d)) ∧
      (∀ (ℓ : ℕ) (_hℓ : ℓ.Prime) (_hℓM : ¬ ℓ ∣ M), ℓ ≠ p →
        ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
          ∀ γ ∈ A.inertiaSubgroupIn ℚ, σ a γ = 1) ∧
      (∀ (γ : Gal) (c : ℕ) (hc : c.Coprime M),
        (∀ ζ : AlgebraicClosure ℚ, ζ ^ M = 1 → γ ζ = ζ ^ c) →
          let u := ZMod.unitOfCoprime c hc
          let d := f ((ev).rangeRestrict (MvPolynomial.X (.inr u)))
          LinearMap.det (A := k) (M := E a) (σ a γ) =
            algebraMap ℤ_[p] k (↑(cyclotomicCharacter (AlgebraicClosure ℚ) p γ.toRingEquiv) : ℤ_[p]) *
              d) := by
  obtain ⟨g', _, hq⟩ := CuspForm.exists_gamma1_apply_eq_conj_and_qCoeff_eq_conj M 2 g
  have hg' := CuspForm.isPrimitiveForm_inv_of_qCoeff_eq_conj M 2 ε g hg g' hq
  have htriv' (d : (ZMod M)ˣ) (hd : d ∈ H) :
      DirichletCharacter.changeLevel (dvd_refl M) ε⁻¹ (d : ZMod M) = 1 := by
    have h := htriv d hd
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.cast_id] at h ⊢
    rw [MulChar.inv_apply_eq_inv', h, inv_one]
  let ev'₀ := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S (dvd_refl M) ε⁻¹ g')
  let inc : ev'₀.range →+* (ev).range :=
    Subring.inclusion (conjugatePrimitivePacket_range_le M S (g := g) (g' := g') hg hq)
  let f' := f.comp inc
  let a := intermediateTateEigencharacter_of_primitivePacket M H S p k hS (dvd_refl M) hg' htriv' f'
  have ha (j : GoodHeckeGen M S) :
      a.val j = f ((ev).rangeRestrict (conjugatePrimitivePacketPolynomial M S j)) := by
    change f (inc (ev'₀.rangeRestrict (MvPolynomial.X j))) = _
    apply congrArg f
    apply Subtype.ext
    exact (eval_conjugatePrimitivePacketPolynomial M S hg hq j).symm
  obtain ⟨hdim, π, hπ, hscalar⟩ :=
    exists_intermediateTateEigenrepresentation_primitiveQuotient M H S p k hS hg' htriv' f'
  refine ⟨a, π, hdim, hπ, ha, fun j v => by rw [← ha j]; exact hscalar j v, ?_, ?_, ?_⟩
  · intro ℓ hℓ hℓS hℓM hℓp A hA γ hγ
    let u := ZMod.unitOfCoprime ℓ ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓM)
    let t := f ((ev).rangeRestrict (MvPolynomial.X (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩)))
    let d := f ((ev).rangeRestrict (MvPolynomial.X (.inr u)))
    let χ := primitivePacketDiamondCharacter M S k (dvd_refl M) f
    have hd : a.val (.inr u⁻¹) = d := by
      simpa only [conjugatePrimitivePacketPolynomial, inv_inv, d] using ha (.inr u⁻¹)
    have ht : a.val (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩) * d = t := by
      rw [ha, conjugatePrimitivePacketPolynomial, map_mul, map_mul]
      change (t * χ u⁻¹) * χ u = t
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    have h := intermediateTateEigenrepresentation_charpoly_frobenius_inverseDiamond
      M H S p k (dvd_refl M) hg' hS htriv' f' hℓ hℓS hℓM hℓp A hA γ hγ
    change LinearMap.charpoly (R := k) (M := E a) (σ a γ) =
      (X ^ 2 - C (a.val (.inl ⟨ℓ, hℓ, hℓM, hℓS⟩) * a.val (.inr u⁻¹)) * X +
        C ((ℓ : k) * a.val (.inr u⁻¹))) ^ (M / M).divisors.card at h
    simpa [hd, ht, Nat.div_self (NeZero.pos M)] using h
  · intro ℓ hℓ hℓM hℓp A hA γ hγ
    exact intermediateTateEigenrepresentation_apply_eq_one_of_mem_inertia M H S p k a hℓ hℓM hℓp A hA γ hγ
  · intro γ c hc hγ
    let u := ZMod.unitOfCoprime c hc
    let χ := primitivePacketDiamondCharacter M S k (dvd_refl M) f
    have hu : a.val (.inr u) = χ u⁻¹ := ha (.inr u)
    have hχ : χ u⁻¹ = (χ u)⁻¹ :=
      primitivePacketDiamondCharacter_inv M S k (dvd_refl M) f u
    have h := intermediateTateEigenrepresentation_det_eq_cyclotomic_div_diamond
      M H S p k a hdim γ c hc hγ
    change LinearMap.det (A := k) (M := E a) (σ a γ) =
      algebraMap ℤ_[p] k (↑(cyclotomicCharacter (AlgebraicClosure ℚ) p γ.toRingEquiv) : ℤ_[p]) /
        a.val (.inr u) at h
    change LinearMap.det (A := k) (M := E a) (σ a γ) =
      algebraMap ℤ_[p] k (↑(cyclotomicCharacter (AlgebraicClosure ℚ) p γ.toRingEquiv) : ℤ_[p]) * χ u
    simpa only [hu, hχ, div_eq_mul_inv, inv_inv] using h

#print axioms eval_conjugatePrimitivePacketPolynomial
#print axioms conjugatePrimitivePacket_range_le
#print axioms exists_classicallyNormalized_primitiveTateQuotient

end

end Paper60.OggPort
