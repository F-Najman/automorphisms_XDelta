import Paper60.CMBridgeWork.CharacterExtension
import Paper60.CMBridgeWork.CMThetaForms.Result

/-! # Finite parts of Hecke characters on integral ideals

We use the idelic convention of Lemma 6.2. The finite character at a residue class
of α is σ(α)/ξ((α)). Thus on the global units its value must be σ(u). -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

def good (f : Ideal (𝓞 K)) : Submonoid (Ideal (𝓞 K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I f}
  one_mem' := ⟨one_ne_zero, isCoprime_one_left⟩
  mul_mem' := fun ha hb ↦ ⟨mul_ne_zero ha.1 hb.1, ha.2.mul_left hb.2⟩

omit [NumberField K] in
theorem mem_good {I : Ideal (𝓞 K)} : I ∈ good f ↔ I ≠ ⊥ ∧ I ⊔ f = ⊤ :=
  and_congr_right' Ideal.isCoprime_iff_sup_eq

omit [NumberField K] in
theorem unit_iff {a : 𝓞 K} : IsUnit (Ideal.Quotient.mk f a) ↔ span {a} ⊔ f = ⊤ := by
  rw [isUnit_iff_exists_inv', Ideal.eq_top_iff_one]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, ← map_one (Ideal.Quotient.mk f), Ideal.Quotient.eq] at hx
    exact Submodule.mem_sup.mpr ⟨b*a,Ideal.mem_span_singleton'.mpr ⟨b,rfl⟩,
      -(b*a-1), f.neg_mem hx, by ring⟩
  · intro h
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp h
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton'.mp hx
    refine ⟨Ideal.Quotient.mk f b, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk f), Ideal.Quotient.eq,
      show b*a-1 = -y by rw [← hxy]; ring]
    exact f.neg_mem hy

def elements (f : Ideal (𝓞 K)) : Submonoid (𝓞 K) where
  carrier := {a | span {a} ∈ good f}
  one_mem' := by change span {(1 : 𝓞 K)} ∈ good f; rw [span_singleton_one, ← Ideal.one_eq_top]; exact (good f).one_mem
  mul_mem' := fun {a b} ha hb ↦ by
    change span {a*b} ∈ good f
    rw [← span_singleton_mul_span_singleton]
    exact (good f).mul_mem ha hb

omit [NumberField K] in
theorem mem_elements {a : 𝓞 K} : a ∈ elements f ↔ a ≠ 0 ∧ IsUnit (Ideal.Quotient.mk f a) := by
  change span {a} ∈ good f ↔ _
  rw [mem_good, unit_iff, ne_eq, span_singleton_eq_bot]

def principal (f : Ideal (𝓞 K)) : elements f →* good f where
  toFun a := ⟨span {a.val},a.property⟩
  map_one' := Subtype.ext (Ideal.span_singleton_one.trans Ideal.one_eq_top.symm)
  map_mul' a b := Subtype.ext (Ideal.span_singleton_mul_span_singleton a.val b.val).symm

def residue (f : Ideal (𝓞 K)) : elements f →* (𝓞 K ⧸ f)ˣ where
  toFun a := (mem_elements.mp a.property).2.unit
  map_one' := Units.ext (map_one (Ideal.Quotient.mk f))
  map_mul' a b := Units.ext (map_mul (Ideal.Quotient.mk f) a.val b.val)

omit [NumberField K] in
theorem residue_surjective (hf : f ≠ ⊤) : Function.Surjective (residue f) := by
  intro u
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective u.val
  have ha' : IsUnit (Ideal.Quotient.mk f a) := ha.symm ▸ u.isUnit
  have h : a ≠ 0 := by
    rintro rfl
    exact hf (by simpa using unit_iff.mp ha')
  exact ⟨⟨a,mem_elements.mpr ⟨h,ha'⟩⟩,Units.ext ha⟩

def infinity (σ : K →+* ℂ) (f : Ideal (𝓞 K)) : elements f →* ℂˣ where
  toFun a := Units.mk0 (σ (a.val : K)) (by
    rw [map_ne_zero]; exact_mod_cast (mem_elements.mp a.property).1)
  map_one' := Units.ext (map_one (σ.comp (algebraMap (𝓞 K) K)))
  map_mul' a b := Units.ext (map_mul (σ.comp (algebraMap (𝓞 K) K)) a.val b.val)

abbrev FinPart (f : Ideal (𝓞 K)) := (𝓞 K ⧸ f)ˣ →* ℂˣ

def red (f : Ideal (𝓞 K)) := Units.map (Ideal.Quotient.mk f).toMonoidHom
def arch (σ : K →+* ℂ) := Units.map (σ.comp (algebraMap (𝓞 K) K)).toMonoidHom

def Compatible (σ : K →+* ℂ) (ρ : FinPart f) : Prop :=
  ∀ u : (𝓞 K)ˣ, ρ (red f u) = arch σ u

/-- The prescribed value on principal ideals. -/
def prescription (σ : K →+* ℂ) (ρ : FinPart f) : elements f →* ℂˣ :=
  infinity σ f / ρ.comp (residue f)

def onIdeals (ξ : HeckeChar K σ f) : good f →* ℂˣ where
  toFun I := Units.mk0 (ξ.toFun I.val)
    ((ξ.ne_zero_iff _ (mem_good.mp I.property).1).mpr (mem_good.mp I.property).2)
  map_one' := Units.ext (show ξ.toFun 1 = 1 by rw [Ideal.one_eq_top, ξ.map_top])
  map_mul' I J := Units.ext (ξ.map_mul I.val J.val)

theorem onIdeals_injective : Function.Injective (onIdeals (σ := σ) (f := f)) := by
  intro ξ ψ he
  suffices ξ.toFun = ψ.toFun by cases ξ; cases ψ; congr
  funext I
  by_cases h : I ∈ good f
  · exact congrArg Units.val (DFunLike.congr_fun he ⟨I,h⟩)
  by_cases hI : I = ⊥
  · simp [hI,ξ.map_bot,ψ.map_bot]
  have hbad : I ⊔ f ≠ ⊤ := fun e ↦ h (mem_good.mpr ⟨hI,e⟩)
  exact (not_ne_iff.mp (mt (ξ.ne_zero_iff _ hI).mp hbad)).trans
    (not_ne_iff.mp (mt (ψ.ne_zero_iff _ hI).mp hbad)).symm

theorem exists_part (ξ : HeckeChar K σ f) :
    ∃ ρ : FinPart f, ∀ a, onIdeals ξ (principal f a) = prescription σ ρ a := by
  let ψ := infinity σ f / (onIdeals ξ).comp (principal f)
  have he (a b : elements f) (h : residue f a = residue f b) : ψ a = ψ b := by
    have hab : a.val - b.val ∈ f := Ideal.Quotient.eq.mp (congrArg Units.val h)
    change infinity σ f a / onIdeals ξ (principal f a) =
      infinity σ f b / onIdeals ξ (principal f b)
    rw [div_eq_div_iff_mul_eq_mul]
    apply Units.ext
    have e := HeckeChar.map_span_mul_eq ξ (mem_elements.mp a.property).1
      (mem_elements.mp b.property).1 hab (unit_iff.mp (mem_elements.mp a.property).2)
    rw [mul_comm, mul_comm (ξ.toFun (span {b.val}))] at e
    exact e.symm
  obtain ⟨ρ,hρ⟩ := CharacterExtension.descend _ (residue_surjective ξ.ne_top) ψ he
  refine ⟨ρ,fun a ↦ ?_⟩
  change _ = infinity σ f a / ρ (residue f a)
  rw [hρ]
  exact (div_div_cancel _ _).symm

def part (ξ : HeckeChar K σ f) : FinPart f := (exists_part ξ).choose

theorem part_spec (ξ : HeckeChar K σ f) (a : elements f) :
    onIdeals ξ (principal f a) = prescription σ (part ξ) a :=
  (exists_part ξ).choose_spec a

theorem part_unique (ξ : HeckeChar K σ f) (ρ : FinPart f)
    (h : ∀ a, onIdeals ξ (principal f a) = prescription σ ρ a) : part ξ = ρ := by
  apply MonoidHom.ext
  intro u
  obtain ⟨a,rfl⟩ := residue_surjective ξ.ne_top u
  have e := (part_spec ξ a).symm.trans (h a)
  exact div_right_injective (b := infinity σ f a) e

def unitElement (f : Ideal (𝓞 K)) (u : (𝓞 K)ˣ) : elements f :=
  ⟨u.val,mem_elements.mpr ⟨u.ne_zero,u.isUnit.map (Ideal.Quotient.mk f)⟩⟩

theorem part_compatible (ξ : HeckeChar K σ f) : Compatible σ (part ξ) := by
  intro u
  have e := part_spec ξ (unitElement f u)
  have hu : principal f (unitElement f u) = 1 :=
    Subtype.ext ((Ideal.span_singleton_eq_top.mpr u.isUnit).trans Ideal.one_eq_top.symm)
  rw [hu,map_one] at e
  have hr : residue f (unitElement f u) = red f u := Units.ext rfl
  have ha : infinity σ f (unitElement f u) = arch σ u := Units.ext rfl
  change 1 = infinity σ f (unitElement f u) / part ξ (residue f (unitElement f u)) at e
  rw [hr, ha] at e
  exact (div_eq_one.mp e.symm).symm

end
end Paper60.CMBridgeWork.IdealCharacters
