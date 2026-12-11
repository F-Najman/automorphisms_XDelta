import CheckPrimitiveIrreducibilityModel
import Mathlib.LinearAlgebra.Charpoly.BaseChange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

noncomputable section

open ModularCurve Paper60.OggHecke Polynomial IsLocalRing
open scoped TensorProduct

local notation "Gal" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

private theorem adic_charpoly_map_of_equivariant {O k : Type} [CommRing O] [IsLocalRing O]
    [Field k] [Algebra O k] {W : Type} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (π : GaloisRepAdic O) (R : Representation k Gal W)
    (e : k ⊗[O] π.V ≃ₗ[k] W) (he : ∀ s x, e ((π.ρ s).baseChange k x) = R s (e x)) (s : Gal) :
    (π.ρ s).charpoly.map (algebraMap O k) = (R s).charpoly := by
  have hc : e.conj ((π.ρ s).baseChange k) = R s := by
    ext x
    rw [LinearEquiv.conj_apply_apply, he, LinearEquiv.apply_symm_apply]
  rw [← LinearMap.charpoly_baseChange, ← hc, e.charpoly_conj]

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (S : Set ℕ) (p : ℕ) [Fact p.Prime]
variable (hS : S.Finite) {g : CuspForm (CongruenceSubgroup.Gamma1 N) 2}
  (hg : CuspForm.IsPrimitiveForm 1 g)

local notation "ev" => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket N S (dvd_refl N) 1 g)
local notation "k" => PadicAlgCl p
local notation "E₀" => heckeEigenspace (intermediateGoodTateOperator N H S p k)
local notation "σ₀" => intermediateTateEigenrepresentation N H S p k

omit [NeZero N] in
private theorem trivialPacket_on_subgroup (u : (ZMod N)ˣ) (_ : u ∈ H) :
    DirichletCharacter.changeLevel (dvd_refl N) (1 : DirichletCharacter ℂ N) (u : ZMod N) = 1 := by
  rw [DirichletCharacter.changeLevel_self]
  exact MulChar.one_apply u.isUnit

/-- Good-prime characteristic polynomials for a Γ₀ weight-two point. -/
def Gamma0HeckePointFrobenius (N : ℕ) [NeZero N] (E : Set ℕ) {O : Type} [CommRing O]
    [IsLocalRing O] (χ : CuspForm.heckeAlgebra N 2 E →+* O) (π : GaloisRepAdic O) : Prop :=
∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hℓE : ℓ ∉ E),
            ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
              ∀ s : Gal, A.IsFrobeniusAt s ℓ →
                LinearMap.charpoly (R := O) (M := π.V) (π.ρ s) = (X : Polynomial O) ^ 2 - C (χ (CuspForm.heckeAlgebra.T hℓ hℓN hℓE)) * X + C (ℓ : O)

/-- A trivial-nebentypus primitive Tate eigenspace descends to an adic
representation satisfying the good Frobenius formula over the same complete
DVR as its classical Γ₀ Hecke point. -/
theorem exists_completeDvr_adicModel_charpoly_of_trivialPrimitivePacket
    (E : Set ℕ) (hSE : S ⊆ E) (hpE : p ∈ E) (hNE : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ E)
    (ι : (ev).range →+* k) :
    let a := intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg
      (trivialPacket_on_subgroup N H) ι
    ∃ K : IntermediateField ℚ_[p] k, FiniteDimensional ℚ_[p] K ∧
      let O := integralClosure ℤ_[p] K
      let j : O →+* k := K.val.toRingHom.comp O.val.toRingHom
      letI : Algebra O k := j.toAlgebra
      ∃ (_ : IsDiscreteValuationRing O), IsAdicComplete (maximalIdeal O) O ∧
        Finite (ResidueField O) ∧ (p : O) ∈ maximalIdeal O ∧
        ∃ (χ : CuspForm.heckeAlgebra N 2 E →+* O) (π : GaloisRepAdic O)
          (e : k ⊗[O] π.V ≃ₗ[k] E₀ a.val),
          (∀ s x, e ((π.ρ s).baseChange k x) = σ₀ a s (e x)) ∧
          Gamma0HeckePointFrobenius N E χ π := by
  let htriv := trivialPacket_on_subgroup N H
  let a := intermediateTateEigencharacter_of_primitivePacket N H S p k hS (dvd_refl N) hg htriv ι
  obtain ⟨K, hK, hdvr, hcomplete, hres, hp, φ, π, e, hφ, he⟩ :=
    exists_completeDvr_adicModel_of_primitivePacket N H S p hS hg htriv ι
  let O := integralClosure ℤ_[p] K
  let j : O →+* k := K.val.toRingHom.comp O.val.toRingHom
  let : Algebra O k := j.toAlgebra
  obtain ⟨χ, hχ⟩ := exists_gamma0HeckePoint_of_trivialPrimitivePacket S hg.isEigenformWith E hSE hNE φ
  refine ⟨K, hK, hdvr, hcomplete, hres, hp, χ, π, e, he, ?_⟩
  intro ℓ hℓ hℓN hℓE A hA s hs
  have hℓS : ℓ ∉ S := fun h => hℓE (hSE h)
  have hℓp : ℓ ≠ p := fun h => hℓE (h ▸ hpE)
  have hd (u : (ZMod N)ˣ) : a.val (.inr u) = 1 := by
    change ι ((ev).rangeRestrict (MvPolynomial.X (.inr u))) = 1
    rw [← map_one ι]
    apply congrArg ι
    apply Subtype.ext
    change ev (MvPolynomial.X (.inr u)) = 1
    rw [MvPolynomial.eval₂Hom_X']
    change DirichletCharacter.changeLevel (dvd_refl N) (1 : DirichletCharacter ℂ N) (u : ZMod N) = 1
    rw [DirichletCharacter.changeLevel_self]
    exact MulChar.one_apply u.isUnit
  let : Module.Finite ℤ_[p] (_root_.TateModule p (JH N H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N p H).1
  let : AddCommGroup ↥(E₀ a.val) := Submodule.addCommGroup _
  have hmap := adic_charpoly_map_of_equivariant (O := O) («k» := k) (W := ↥(E₀ a.val)) π (σ₀ a) e he s
  have hpoly := intermediateTateEigenrepresentation_charpoly_frobenius_of_primitivePacket N H S p k
    (dvd_refl N) hg hS htriv ι hℓ hℓS hℓN hℓp A hA s hs
  change (σ₀ a s).charpoly = (X ^ 2 - C (a.val (.inl ⟨ℓ, hℓ, hℓN, hℓS⟩) /
      a.val (.inr (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)))) * X + C ((ℓ : k) /
      a.val (.inr (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN))))) ^ (N / N).divisors.card at hpoly
  simp only [hd, div_one, Nat.div_self (NeZero.pos N), Nat.divisors_one, Finset.card_singleton,
    pow_one] at hpoly
  apply Polynomial.map_injective j (K.val.injective.comp Subtype.val_injective)
  rw [show j = algebraMap O k from rfl, hmap, hpoly]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, map_natCast, hχ]
  rw [show algebraMap O k = j from rfl, hφ]
  congr 1
  simp

#print axioms exists_completeDvr_adicModel_charpoly_of_trivialPrimitivePacket

end
end Paper60.OggPort
