import S3TwistTransfer

/-! Paper 60, Lemma 3.1(a), with any auxiliary prime, including divisors of either level.
The representations are the unique semisimple attached representations. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Paper60.Twist
noncomputable section

open Paper60.OggPort HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti Paper60.CMBridgeWork.DimensionBridge ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

local notation "Qb" => AlgebraicClosure ℚ
local notation "Gal" => (Qb ≃ₐ[ℚ] Qb)
variable {N R : ℕ} [NeZero N] [NeZero R] (F : Newform N 2) (G : Newform R 2)
  (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p)
local notation "k" => PadicAlgCl p

/-- The unique isomorphism class of semisimple representations with the prescribed
weight-two Frobenius polynomials. -/
structure Realization where
  V : Type
  [add : AddCommGroup V]
  [mod : Module k V]
  [fin : FiniteDimensional k V]
  ρ : Representation k Gal V
  attached : Attached F p ι.toRingHom ρ

attribute [instance] Realization.add Realization.mod Realization.fin

/-- Choose a representative. Its existence uses the classical Tate block at Γ₁(N). -/
def realization : Realization F p ι := Classical.choice (show Nonempty (Realization F p ι) by
  obtain ⟨V,hV,hm,hf,τ,hτ⟩ := exists_attached F p ι.toRingHom
  exact ⟨⟨V,τ,hτ⟩⟩)

theorem realization_unique (A B : Realization F p ι) : Nonempty (A.ρ.Equiv B.ρ) := by
  have hh : SplitCoefficients F F (⊤ : Subgroup Gal) :=
    ⟨∅, fun _ _ _ _ _ _ _ _ => rfl⟩
  have he := character_of_split F F ι.toRingHom A.ρ B.ρ ⊤ (by simp)
    A.attached.goodTrace B.attached.goodTrace A.attached.continuous_character
    B.attached.continuous_character hh
  exact equiv_of_character_eq A.ρ B.ρ A.attached.rank B.attached.rank
    A.attached.semisimple B.attached.semisimple (funext fun s => he s trivial)

/-- Lemma 3.1(a), for any representatives and any open normal subgroup. -/
theorem realization_restriction (A : Realization F p ι) (B : Realization G p ι)
    (hn : ¬ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d)
    (D : Subgroup Gal) [D.Normal] (hd : IsOpen (D : Set Gal)) :
    Nonempty (Representation.Equiv (A.ρ.comp D.subtype) (B.ρ.comp D.subtype)) ↔
      IsTwist F G ι.toRingHom D :=
  restriction_equiv_iff F G D ι.toRingHom A.ρ B.ρ hd hn A.attached.rank B.attached.rank
    A.attached.goodTrace B.attached.goodTrace A.attached.continuous_character
    B.attached.continuous_character A.attached.semisimple B.attached.semisimple

/-- Lemma 3.1(a) for an embedded Galois number field L. There is no condition on p.
The character on the right is primitive and the equality includes the exact new level. -/
theorem lemma31a
    (hn : ¬ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d)
    (L : IntermediateField ℚ Qb) [FiniteDimensional ℚ L] [IsGalois ℚ L] :
    Nonempty (Representation.Equiv
        ((realization F p ι).ρ.comp L.fixingSubgroup.subtype)
        ((realization G p ι).ρ.comp L.fixingSubgroup.subtype)) ↔
      ∃ (m : ℕ) (hm : 0 < m),
        letI : NeZero m := ⟨hm.ne'⟩
        ∃ (κ : CyclotomicField m ℚ →ₐ[ℚ] Qb) (ψ : DirichletCharacter ℂ m),
          ψ.IsPrimitive ∧ R = F.primitiveTwistLevel ψ ∧
          (⇑G.toCuspForm : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm ∧
          L.fixingSubgroup ≤ (dirichletGaloisCharacter ψ ι.toRingHom κ).ker :=
  realization_restriction F G p ι (realization F p ι) (realization G p ι) hn
    L.fixingSubgroup L.fixingSubgroup_isOpen

/-- The Frobenius normalization of the representatives used in Lemma 3.1(a). -/
theorem realization_spec :
    let A := realization F p ι
    Module.finrank k A.V = 2 ∧ A.ρ.IsSemisimpleRepresentation ∧
      (∃ b : Module.Basis (Fin 2) k A.V,
        Continuous fun s => LinearMap.toMatrix b b (A.ρ s)) ∧
      ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p →
      ∀ A₀ : ValuationSubring Qb, A₀.LiesOverPrime ℓ →
      (∀ s ∈ A₀.inertiaSubgroupIn ℚ, A.ρ s = 1) ∧
      ∀ s : Gal, A₀.IsFrobeniusAt s ℓ →
        (A.ρ s).charpoly = X ^ 2 - C (ι (qCoeff F.toCuspForm ℓ)) * X +
          C ((ℓ : k) * ι (F.dirichletLift (ℓ : ZMod N))) := by
  let A := realization F p ι
  refine ⟨A.attached.rank, A.attached.semisimple, A.attached.continuous, ?_⟩
  intro ℓ hℓ hN hp A₀ hA
  exact ⟨A.attached.unramified ℓ hℓ hN hp A₀ hA,
    A.attached.frobenius ℓ hℓ hN (by simpa using hp) A₀ hA⟩

#print axioms realization_unique
#print axioms realization_spec
#print axioms realization_restriction
#print axioms lemma31a

end
end Paper60.Twist

