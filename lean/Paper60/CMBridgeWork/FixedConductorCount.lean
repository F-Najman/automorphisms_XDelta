import Paper60.CMBridgeWork.FiniteNebentypus

/-! # Lemma 6.2 with a fixed global conductor

The finite part is a character of the actual residue ring. This module removes
the class-group and unit hypotheses from the count. The remaining finite problem
is to decompose the residue group and the conductor under CRT. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

variable {N D : ℕ}

abbrev AtConductor (σ : K →+* ℂ) (f : Ideal (𝓞 K)) (D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) :=
  {ξ : HeckeChar K σ f // ξ.IsPrimitive ∧ ThetaInduces ξ D N χ}

/-- A finite collection of residue characters. In particular there is no reference
to Hecke characters or newforms in this definition. -/
abbrev Allowed (h : absNorm f ∣ N) (D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) :=
  {ρ : FinPart f // Exact ρ ∧ ρ.comp (integers h) = (DimensionBridge.epsChar N D).toUnitHom / χ}

theorem finite_allowed (hf : f ≠ ⊥) (h : absNorm f ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) :
    Finite (Allowed h D χ) := by
  have := Ring.HasFiniteQuotients.finiteQuotient hf
  infer_instance

theorem fiber_count {X Y : Type} [Finite Y] (q : X → Y) {k : ℕ} (hk : 0 < k)
    (h : ∀ y, Nat.card {x // q x = y} = k) : Nat.card X = k * Nat.card Y := by
  classical
  have := Fintype.ofFinite Y
  have : ∀ y, Finite {x // q x = y} := fun y ↦
    (Nat.card_pos_iff.mp ((h y).symm ▸ hk : 0 < Nat.card {x // q x = y})).2
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv q),Nat.card_sigma,
    Finset.sum_congr rfl (fun y _ ↦ h y), Finset.sum_const,Finset.card_univ,
    smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

/-- Sum the primitive fibres under any condition depending only on the finite part. -/
theorem count_via_parts (hf : f ≠ ⊥) (V : FinPart f → Prop) (Q : HeckeChar K σ f → Prop)
    (hQ : ∀ ξ, Q ξ ↔ V (part ξ)) :
    Nat.card {ξ : HeckeChar K σ f // ξ.IsPrimitive ∧ Q ξ} = classNumber K *
      Nat.card {ρ : FinPart f // Exact ρ ∧ V ρ ∧ Compatible σ ρ} := by
  have := Ring.HasFiniteQuotients.finiteQuotient hf
  let q : {ξ : HeckeChar K σ f // ξ.IsPrimitive ∧ Q ξ} →
      {ρ : FinPart f // Exact ρ ∧ V ρ ∧ Compatible σ ρ} :=
    fun ξ ↦ ⟨part ξ.val,(primitive_iff hf _).mp ξ.property.1,
      (hQ _).mp ξ.property.2,part_compatible _⟩
  apply fiber_count q (by unfold classNumber; exact Fintype.card_pos)
  intro ρ
  rw [← card_primitive_fiber hf ρ.property.2.2 ρ.property.1]
  apply Nat.card_congr
  exact {
    toFun := fun ξ ↦ ⟨ξ.val.val,ξ.val.property.1,congrArg Subtype.val ξ.property⟩
    invFun := fun ξ ↦ ⟨⟨ξ.val,ξ.property.1,(hQ ξ.val).mpr
      (by rw [ξ.property.2]; exact ρ.property.2.1)⟩,Subtype.ext ξ.property.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- Every admissible residue character contributes exactly h(K), including for
the exceptional fields when their extra unit conditions are imposed. -/
theorem count_with_units [NeZero N] (hf : f ≠ ⊥) (h : absNorm f ∣ N)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hd : D ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) :
    Nat.card (AtConductor σ f D χ) = classNumber K *
      Nat.card {ρ : Allowed h D χ // Compatible σ ρ.val} := by
  rw [AtConductor, count_via_parts hf
    (fun ρ ↦ ρ.comp (integers h) = (DimensionBridge.epsChar N D).toUnitHom / χ)
    (fun ξ ↦ ThetaInduces ξ D N χ) (fun ξ ↦ theta_iff ξ h hD hd χ)]
  congr 1
  apply Nat.card_congr
  exact {
    toFun := fun ρ ↦ ⟨⟨ρ.val,ρ.property.1,ρ.property.2.1⟩,ρ.property.2.2⟩
    invFun := fun ρ ↦ ⟨ρ.val.val,ρ.val.property.1,ρ.val.property.2,ρ.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- **Lemma 6.2 at f, before CRT.** An unconditional inequality on the primitive
characters of Proposition 6.1 and equality for D > 4. -/
theorem fixed_count [NeZero N] (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hdN : D ∣ N)
    (hf : f ≠ ⊥) (h : absNorm f ∣ N) {χ : (ZMod N)ˣ →* ℂˣ} (he : DimensionBridge.IsEvenChar χ) :
    Nat.card (AtConductor σ f D χ) ≤ DimensionBridge.classNum D * Nat.card (Allowed h D χ) ∧
    (4 < D → Nat.card (AtConductor σ f D χ) =
      DimensionBridge.classNum D * Nat.card (Allowed h D χ)) := by
  have := finite_allowed (D := D) hf h χ
  have hnum : classNumber K = DimensionBridge.classNum D :=
    TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hd
  rw [count_with_units hf h hD hdN χ,hnum]
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  · intro h4
    congr 1
    exact Nat.card_eq_of_bijective Subtype.val ⟨Subtype.val_injective,
      fun ρ ↦ ⟨⟨ρ,automatic hK hd hD h4 hdN he h ρ.property.2⟩,rfl⟩⟩

end
end Paper60.CMBridgeWork.IdealCharacters
