import Paper60.CMBridgeWork.IdealCharacters

/-! # The class-number factor in Lemma 6.2

An admissible finite part prescribes a multiplicative function on the principal
ideals coprime to f. Existence of an extension follows from complex divisibility.
Every other extension is its product with a unique character of the class group. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

open Classical in
def zeroExtend (F : good f →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I ∈ good f then F ⟨I,h⟩ else 0

omit [NumberField K] in
theorem on_good (F : good f →* ℂˣ) (I : good f) : zeroExtend F I.val = F I :=
  dite_eq_left I.property

omit [NumberField K] in
theorem map_good_mul (F : good f →* ℂˣ) (I J : Ideal (𝓞 K)) :
    zeroExtend F (I*J) = zeroExtend F I * zeroExtend F J := by
  have hm : I*J ∈ good f ↔ I ∈ good f ∧ J ∈ good f := by
    change (I*J ≠ 0 ∧ IsCoprime (I*J) f) ↔ (I ≠ 0 ∧ IsCoprime I f) ∧ (J ≠ 0 ∧ IsCoprime J f)
    rw [mul_ne_zero_iff, IsCoprime.mul_left_iff]
    tauto
  by_cases hi : I ∈ good f
  · by_cases hj : J ∈ good f
    · rw [on_good F ⟨I,hi⟩, on_good F ⟨J,hj⟩]
      change zeroExtend F ((⟨I,hi⟩ : good f) * ⟨J,hj⟩).val = _
      rw [on_good, map_mul, Units.val_mul]
    · simp [zeroExtend,hm,hj]
  · simp [zeroExtend,hm,hi]

theorem realize {ρ : FinPart f} (F : good f →* ℂˣ)
    (hF : ∀ a, F (principal f a) = prescription σ ρ a) :
    ∃ ξ : HeckeChar K σ f, onIdeals ξ = F ∧ part ξ = ρ := by
  let ξ : HeckeChar K σ f := {
    toFun := zeroExtend F
    map_top := by
      rw [← Ideal.one_eq_top]
      exact (on_good F 1).trans (congrArg Units.val (map_one F))
    map_mul := map_good_mul F
    map_bot := by simp [zeroExtend,mem_good]
    ne_zero_iff := fun I hI ↦ by
      by_cases h : I ∈ good f
      · exact iff_of_true (by rw [on_good F ⟨I,h⟩]; exact Units.ne_zero _) (mem_good.mp h).2
      · simp [zeroExtend,h,show I ⊔ f ≠ ⊤ from fun e ↦ h (mem_good.mpr ⟨hI,e⟩)]
    map_span := fun a ha h ↦ by
      have e : Ideal.Quotient.mk f a = 1 := (Ideal.Quotient.eq.mpr h).trans (map_one _)
      let x : elements f := ⟨a,mem_elements.mpr ⟨ha,by rw [e]; exact isUnit_one⟩⟩
      have hx : residue f x = 1 := Units.ext e
      change zeroExtend F (principal f x).val = _
      rw [on_good, hF]
      change (↑(infinity σ f x / ρ (residue f x)) : ℂ) = _
      rw [hx,map_one,div_one]
      rfl }
  have e : onIdeals ξ = F := MonoidHom.ext fun I ↦ Units.ext (on_good F I)
  exact ⟨ξ, e, part_unique ξ ρ (by rw [e]; exact hF)⟩

def nonzeroIdeals (f : Ideal (𝓞 K)) : good f →* (Ideal (𝓞 K))⁰ where
  toFun I := ⟨I.val,mem_nonZeroDivisors_of_ne_zero (mem_good.mp I.property).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def idealClass (f : Ideal (𝓞 K)) := ClassGroup.mk0.comp (nonzeroIdeals f)

theorem class_surjective (hf : f ≠ ⊥) : Function.Surjective (idealClass f) := by
  intro c
  obtain ⟨I,hI,hcop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime c hf
  exact ⟨⟨I.val,nonZeroDivisors.coe_ne_zero I,hcop⟩,hI⟩

theorem class_one (I : good f) : idealClass f I = 1 ↔ ∃ a, principal f a = I := by
  rw [show idealClass f I = ClassGroup.mk0 (nonzeroIdeals f I) from rfl,
    ClassGroup.mk0_eq_one_iff (nonzeroIdeals f I).property]
  constructor
  · rintro ⟨a,h⟩
    change I.val = span {a} at h
    exact ⟨⟨a,show span {a} ∈ good f by rw [← h]; exact I.property⟩,Subtype.ext h.symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩

omit [NumberField K] in
theorem well_defined {ρ : FinPart f} (hρ : Compatible σ ρ) (a b : elements f)
    (he : principal f a = principal f b) : prescription σ ρ a = prescription σ ρ b := by
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (show span {a.val} = span {b.val} from congrArg Subtype.val he)
  have e : prescription σ ρ (unitElement f u) = 1 := by
    have hr : residue f (unitElement f u) = red f u := Units.ext rfl
    have ha : infinity σ f (unitElement f u) = arch σ u := Units.ext rfl
    change infinity σ f (unitElement f u) / ρ (residue f (unitElement f u)) = 1
    rw [hr,ha,hρ u, div_self']
  rw [← show a * unitElement f u = b from Subtype.ext hu, map_mul, e, mul_one]

/-- Every compatible finite part occurs, over any number field. -/
theorem exists_lift {ρ : FinPart f} (hρ : Compatible σ ρ) :
    ∃ ξ : HeckeChar K σ f, part ξ = ρ := by
  let ι := (FractionalIdeal.mk0 K).comp (nonzeroIdeals f)
  have hi : Function.Injective ι := by
    intro I J he
    exact Subtype.ext (FractionalIdeal.coeIdeal_inj (K := K) |>.mp (congrArg Units.val he))
  obtain ⟨F,hF⟩ := CharacterExtension.extend (ι.comp (principal f)) (prescription σ ρ)
    (fun a b e ↦ well_defined hρ a b (hi e))
  obtain ⟨ξ,_,hξ⟩ := realize (F.comp ι) hF
  exact ⟨ξ,hξ⟩

/-- Two characters of the same modulus with equal prescriptions differ by a class character. -/
theorem ratio (hf : f ≠ ⊥) (F G : good f →* ℂˣ)
    (h : ∀ a, F (principal f a) = G (principal f a)) :
    ∃ χ : ClassGroup (𝓞 K) →* ℂˣ, ∀ I, F I = χ (idealClass f I) * G I := by
  obtain ⟨χ,hχ⟩ := CharacterExtension.descendClass _ (class_surjective hf) (F / G)
    (fun I e ↦ by
      obtain ⟨a,rfl⟩ := (class_one I).mp e
      exact div_eq_one.mpr (h a))
  exact ⟨χ,fun I ↦ (div_eq_iff_eq_mul.mp (hχ I).symm)⟩

/-- **Lemma 6.2, extension count.** Each finite character compatible with global units
admits exactly the class number of extensions, with no primitivity assumption. -/
theorem card_fiber (hf : f ≠ ⊥) {ρ : FinPart f} (hρ : Compatible σ ρ) :
    Nat.card {ξ : HeckeChar K σ f // part ξ = ρ} = classNumber K := by
  obtain ⟨ξ,hξ⟩ := exists_lift hρ
  have ht (χ : ClassGroup (𝓞 K) →* ℂˣ) :
      ∃ ψ : {ψ : HeckeChar K σ f // part ψ = ρ},
        onIdeals ψ.val = χ.comp (idealClass f) * onIdeals ξ := by
    have hp (a : elements f) : (χ.comp (idealClass f) * onIdeals ξ) (principal f a) =
        prescription σ ρ a := by
      rw [MonoidHom.mul_apply, MonoidHom.comp_apply,(class_one _).mpr ⟨a,rfl⟩,
        map_one,one_mul,part_spec,hξ]
    obtain ⟨ψ,hψ,hpψ⟩ := realize _ hp
    exact ⟨⟨ψ,hpψ⟩,hψ⟩
  choose T hT using ht
  have bij : Function.Bijective T := by
    constructor
    · intro χ χ' e
      apply MonoidHom.ext
      intro c
      obtain ⟨I,rfl⟩ := class_surjective hf c
      have eq := hT χ
      rw [e, hT χ'] at eq
      exact mul_right_cancel (DFunLike.congr_fun eq.symm I)
    · intro ψ
      obtain ⟨χ,hχ⟩ := ratio hf (onIdeals ψ.val) (onIdeals ξ)
        (fun a ↦ by rw [part_spec,part_spec,ψ.property,hξ])
      refine ⟨χ,Subtype.ext (onIdeals_injective ?_)⟩
      rw [hT]
      exact MonoidHom.ext fun I ↦ (hχ I).symm
  rw [← Nat.card_eq_of_bijective T bij,CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card]
  rfl

end
end Paper60.CMBridgeWork.IdealCharacters
