import Paper60.CMBridgeWork.ThetaNebentypus
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Basic

/-! # Strong multiplicity one for the Ribet comparison

Equality of Euler factors outside a finite set determines both the newform
and its level. The nebentypus compatibility needed by strong multiplicity one
is deduced here from the prime-square coefficient. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2 UpperHalfPlane
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}
    {ξ : HeckeChar K σ f} {M L : ℕ} [NeZero M] [NeZero L]

theorem MatchesAway.level_and_form {g : Newform M 2} {h : Newform L 2}
    (hg : MatchesAway g ξ) (hh : MatchesAway h ξ) :
    M = L ∧ ⇑g.toCuspForm = ⇑h.toCuspForm := by
  obtain ⟨S,hS⟩ := hg
  obtain ⟨T,hT⟩ := hh
  have he (p : ℕ) (hp : p.Prime) (hpM : p.Coprime M) (hpL : p.Coprime L)
      (hst : p ∉ S ∪ T) :
      (qExpansion 1 g.toCuspForm).coeff p = (qExpansion 1 h.toCuspForm).coeff p ∧
      (qExpansion 1 g.toCuspForm).coeff (p ^ 2) = (qExpansion 1 h.toCuspForm).coeff (p ^ 2) := by
    obtain ⟨h1,h2⟩ := hS p hp hpM fun h ↦ hst (Finset.mem_union_left _ h)
    obtain ⟨h3,h4⟩ := hT p hp hpL fun h ↦ hst (Finset.mem_union_right _ h)
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  apply Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq g h (S := S ∪ T)
  · have : NeZero (Nat.lcm M L) := ⟨Nat.lcm_ne_zero (NeZero.ne M) (NeZero.ne L)⟩
    ext u
    obtain ⟨p, ⟨hp,hpu⟩,hpS⟩ :=
      (Nat.infinite_setOfPred_prime_and_eq_mod u.isUnit).exists_notMem_finset (S ∪ T)
    have hpl := (ZMod.isUnit_iff_coprime p (Nat.lcm M L)).mp (hpu ▸ u.isUnit)
    have hu : ZMod.unitOfCoprime p hpl = u := Units.ext (by simpa using hpu)
    have hpM := hpl.coprime_dvd_right (Nat.dvd_lcm_left M L)
    have hpL := hpl.coprime_dvd_right (Nat.dvd_lcm_right M L)
    obtain ⟨e,e'⟩ := he p hp hpM hpL hpS
    rw [← hu, MonoidHom.comp_apply, MonoidHom.comp_apply,
      ZMod.unitsMap_unitOfCoprime, ZMod.unitsMap_unitOfCoprime,
      char_prime_eq_coeff g hp hpM, char_prime_eq_coeff h hp hpL, e, e']
  · intro p hp hpM hpL hpS
    exact (g.qExpansion_coeff_eq_eigenvalue ⟨p,hp.pos⟩ hpM).symm.trans <|
      (he p hp hpM hpL hpS).1.trans (h.qExpansion_coeff_eq_eigenvalue ⟨p,hp.pos⟩ hpL)

theorem MatchesAway.eq {g h : Newform M 2} (hg : MatchesAway g ξ) (hh : MatchesAway h ξ) :
    g = h := by
  apply Newform.ext
  exact DFunLike.coe_injective (hg.level_and_form hh).2

end Paper60.CMBridgeWork.IdealCharacters
