import Paper60.CMBridgeWork.IdealFiltration
import Paper60.CMBridgeWork.PrimitiveUniqueness
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain

/-! # A primitive ideal character is determined away from a finite modulus

The intersection of the two conductor conditions on a common residue group
gives the gcd conductor. The remaining ambiguity is a character of the class
group, detected on ideals prime to the common modulus. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
variable {f g b : Ideal (𝓞 K)}

theorem exact_of_common_pullback (hb : b ≠ ⊥) (hf : b ≤ f) (hg : b ≤ g)
    {ρ : FinPart f} {τ : FinPart g} (hρ : Exact ρ)
    (he : ρ.comp (reduce hf) = τ.comp (reduce hg)) : g ≤ f := by
  have hker : (reduce (hf.trans (le_sup_left (b := g)))).ker ≤
      (ρ.comp (reduce hf)).ker := by
    rw [← ker_sup hf hg (TauCeti.units_map_quotient_factor_surjective _ hb)]
    refine sup_le ?_ ?_
    · intro u hu
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hu, map_one]
    · rw [he]
      intro u hu
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hu, map_one]
  apply sup_eq_left.mp
  apply (exact_iff_kernel ρ).mp hρ (f ⊔ g) le_sup_left
  intro u hu
  obtain ⟨v,rfl⟩ := TauCeti.units_map_quotient_factor_surjective hf hb u
  apply hker
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective v.val
  have hav : Ideal.Quotient.mk f a = (reduce hf v).val := by
    change Ideal.Quotient.mk f a = Ideal.Quotient.factor hf v.val
    rw [← ha,Ideal.Quotient.factor_mk]
  exact (reduce_one _ v ha).mpr ((reduce_one le_sup_left (reduce hf v) hav).mp hu)

theorem primitive_ext_away (x y : PrimChar K σ) (hb : b ≠ ⊥) (hf : b ≤ x.1) (hg : b ≤ y.1)
    (he : ∀ I : Ideal (𝓞 K), I ⊔ b = ⊤ → x.2.val.toFun I = y.2.val.toFun I) : x = y := by
  obtain ⟨f,ξ,hξ⟩ := x
  obtain ⟨g,η,hη⟩ := y
  change b ≤ f at hf
  change b ≤ g at hg
  have hf0 := ne_bot_of_le_ne_bot hb hf
  have hg0 := ne_bot_of_le_ne_bot hb hg
  have ha (I : good b) : onIdeals ξ (changeMod hf I) = onIdeals η (changeMod hg I) :=
    Units.ext (he I.val (mem_good.mp I.property).2)
  have hc : (part ξ).comp (reduce hf) = (part η).comp (reduce hg) := by
    apply MonoidHom.ext
    intro u
    obtain ⟨a,rfl⟩ := residue_surjective (show b ≠ ⊤ from
      fun e ↦ ξ.ne_top (top_unique (e.ge.trans hf))) u
    have ep : prescription σ ((part ξ).comp (reduce hf)) a =
        prescription σ ((part η).comp (reduce hg)) a := by
      rw [prescription_reduce, prescription_reduce, ← part_spec, ← part_spec]
      exact ha (principal b a)
    exact div_right_injective (b := infinity σ b a) ep
  have e : f = g := le_antisymm
    (exact_of_common_pullback hb hg hf ((primitive_iff hg0 _).mp hη) hc.symm)
    (exact_of_common_pullback hb hf hg ((primitive_iff hf0 _).mp hξ) hc)
  subst g
  have hp : part ξ = part η :=
    (MonoidHom.cancel_right (TauCeti.units_map_quotient_factor_surjective hf hb)).mp hc
  obtain ⟨χ,hχ⟩ := ratio hf0 (onIdeals ξ) (onIdeals η) (by
    intro a
    rw [part_spec,part_spec,hp])
  have eχ (c : ClassGroup (𝓞 K)) : χ c = 1 := by
    obtain ⟨I,rfl⟩ := class_surjective hb c
    exact mul_right_cancel ((hχ (changeMod hf I)).symm.trans ((ha I).trans (one_mul _).symm))
  have e : ξ = η := onIdeals_injective (MonoidHom.ext fun I ↦ by
    rw [hχ,eχ,one_mul])
  subst η
  rfl

end Paper60.CMBridgeWork.IdealCharacters
