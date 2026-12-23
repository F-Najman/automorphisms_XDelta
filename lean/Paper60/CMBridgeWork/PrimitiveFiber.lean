import Paper60.CMBridgeWork.ClassGroupFiber

/-! # Exact conductors in Lemma 6.2

The original definition of primitivity tests equality of Hecke characters on
*all* integral ideals prime to the larger modulus. To descend one of them
we first lift the smaller finite character. We then correct that lift by
a class character, so that equality holds away from the original modulus. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

variable {g : Ideal (𝓞 K)}

def reduce (h : f ≤ g) := Units.map (Ideal.Quotient.factor h).toMonoidHom

/-- A finite character is primitive if it does not come from a proper divisor of f. -/
def Exact (ρ : FinPart f) : Prop :=
  ∀ (g : Ideal (𝓞 K)) (h : f ≤ g) (τ : FinPart g), ρ = τ.comp (reduce h) → g = f

omit [NumberField K] in
theorem compatible_reduce (h : f ≤ g) {τ : FinPart g} (hc : Compatible σ (τ.comp (reduce h))) :
    Compatible σ τ := by
  intro u
  have e : reduce h (red f u) = red g u := Units.ext (Ideal.Quotient.factor_mk h _)
  rw [← e]
  exact hc u

def changeMod (h : f ≤ g) : good f →* good g where
  toFun I := ⟨I.val,mem_good.mpr ⟨(mem_good.mp I.property).1,top_unique
    ((mem_good.mp I.property).2.ge.trans (sup_le_sup_left h _))⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def changeElement (h : f ≤ g) (a : elements f) : elements g :=
  ⟨a.val,(changeMod h (principal f a)).property⟩

omit [NumberField K] in
theorem prescription_reduce (h : f ≤ g) (τ : FinPart g) (a : elements f) :
    prescription σ (τ.comp (reduce h)) a = prescription σ τ (changeElement h a) := by
  have e : reduce h (residue f a) = residue g (changeElement h a) :=
    Units.ext (Ideal.Quotient.factor_mk h _)
  have e' : infinity σ f a = infinity σ g (changeElement h a) := Units.ext rfl
  simp only [prescription,MonoidHom.div_apply,MonoidHom.comp_apply,e,e']

def Agrees (ξ : HeckeChar K σ f) (ψ : HeckeChar K σ g) : Prop :=
  ∀ I : Ideal (𝓞 K), I ⊔ f = ⊤ → ψ.toFun I = ξ.toFun I

theorem agrees_iff (ξ : HeckeChar K σ f) (ψ : HeckeChar K σ g) (h : f ≤ g) :
    Agrees ξ ψ ↔ ∀ I, onIdeals ξ I = onIdeals ψ (changeMod h I) := by
  constructor
  · intro he I
    exact Units.ext (he I.val (mem_good.mp I.property).2).symm
  · intro he I hi
    by_cases hz : I = ⊥
    · rw [hz, ξ.map_bot, ψ.map_bot]
    exact congrArg Units.val (he ⟨I,mem_good.mpr ⟨hz,hi⟩⟩).symm

theorem descends_iff (hf : f ≠ ⊥) (ξ : HeckeChar K σ f) (h : f ≤ g) :
    (∃ ψ : HeckeChar K σ g, Agrees ξ ψ) ↔ ∃ τ : FinPart g, part ξ = τ.comp (reduce h) := by
  constructor
  · rintro ⟨ψ,hψ⟩
    refine ⟨part ψ,part_unique ξ _ (fun a ↦ ?_)⟩
    rw [(agrees_iff ξ ψ h).mp hψ, prescription_reduce]
    exact part_spec ψ (changeElement h a)
  · rintro ⟨τ,hτ⟩
    have hc := part_compatible ξ
    rw [hτ] at hc
    obtain ⟨η,hη⟩ := exists_lift (compatible_reduce h hc)
    have e (a : elements f) : onIdeals ξ (principal f a) =
        ((onIdeals η).comp (changeMod h)) (principal f a) := by
      rw [part_spec, hτ, prescription_reduce, ← hη]
      exact (part_spec η (changeElement h a)).symm
    obtain ⟨χ,hχ⟩ := ratio hf _ _ e
    let F := χ.comp (idealClass g) * onIdeals η
    have ep (a : elements g) : F (principal g a) = prescription σ τ a := by
      simp only [F,MonoidHom.mul_apply,MonoidHom.comp_apply,
        (class_one _).mpr ⟨a,rfl⟩, map_one,one_mul,part_spec,hη]
    obtain ⟨ψ,hψ,_⟩ := realize F ep
    refine ⟨ψ,(agrees_iff ξ ψ h).mpr (fun I ↦ ?_)⟩
    rw [hψ]
    exact hχ I

/-- The conductor of the ideal character equals that of its finite part. -/
theorem primitive_iff (hf : f ≠ ⊥) (ξ : HeckeChar K σ f) :
    ξ.IsPrimitive ↔ Exact (part ξ) := by
  constructor
  · intro hp g h τ hτ
    obtain ⟨ψ,hψ⟩ := (descends_iff hf ξ h).mpr ⟨τ,hτ⟩
    exact hp g ψ h hψ
  · intro hp g ψ h hψ
    obtain ⟨τ,hτ⟩ := (descends_iff hf ξ h).mp ⟨ψ,hψ⟩
    exact hp g h τ hτ

/-- **Lemma 6.2, primitive fibre** on the characters used in Proposition 6.1. -/
theorem card_primitive_fiber (hf : f ≠ ⊥) {ρ : FinPart f}
    (hc : Compatible σ ρ) (he : Exact ρ) :
    Nat.card {ξ : HeckeChar K σ f // ξ.IsPrimitive ∧ part ξ = ρ} = classNumber K := by
  rw [← card_fiber hf hc]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro ξ
  rw [primitive_iff hf]
  exact and_iff_right_of_imp fun h ↦ h.symm ▸ he

end
end Paper60.CMBridgeWork.IdealCharacters
