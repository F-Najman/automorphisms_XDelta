import Paper60.CMBridgeWork.PrimitiveFiber
import Paper60.CMBridgeWork.BridgeAssembly.Result
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

/-! # The finite nebentypus condition of Lemma 6.2

The finite part is the inverse of ω on rational integers. The unit test is
automatic for even χ outside discriminants −3 and −4. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

open TauCeti GlobalNumberFields

variable {N D : ℕ}

theorem char_dvd (h : absNorm f ∣ N) : ringChar (𝓞 K ⧸ f) ∣ N := by
  apply dvd_trans _ h
  apply ringChar.dvd
  rw [← map_natCast (Ideal.Quotient.mk f), Ideal.Quotient.eq_zero_iff_mem]
  exact absNorm_mem f

def integers (h : absNorm f ∣ N) :=
  Units.map (ZMod.castHom (char_dvd h) (𝓞 K ⧸ f)).toMonoidHom

theorem integers_apply (h : absNorm f ∣ N) (u : (ZMod N)ˣ) (n : ℤ)
    (hn : (n : ZMod N) = u.val) : (integers h u).val = Ideal.Quotient.mk f (n : 𝓞 K) := by
  change ZMod.castHom (char_dvd h) (𝓞 K ⧸ f) u.val = _
  rw [← hn, map_intCast, map_intCast]

theorem eps_apply (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hd : D ∣ N)
    (u : (ZMod N)ˣ) (n : ℤ) (hn : (n : ZMod N) = u.val) :
    ((DimensionBridge.epsChar N D).toUnitHom u : ℂ) = (kroneckerSym (-(D : ℤ)) n : ℂ) := by
  rw [MulChar.coe_toUnitHom, DimensionBridge.epsChar, dite_eq_left ⟨hD,hd⟩,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, ← hn, ZMod.cast_intCast (show (-(D : ℤ)).natAbs ∣ N by simpa using hd)]
  exact kroneckerChar_intCast _ _ _

/-- At integers prime to N the product of the finite part and the principal-ideal
value is exactly the integer, including its sign. -/
theorem part_mul_span (ξ : HeckeChar K σ f) (h : absNorm f ∣ N)
    (u : (ZMod N)ˣ) (n : ℤ) (hn : (n : ZMod N) = u.val) :
    (part ξ (integers h u) : ℂ) * ξ.toFun (span {(n : 𝓞 K)}) = n := by
  by_cases hn0 : n = 0
  · simp [hn0, ξ.map_bot]
  let a : elements f := ⟨(n : 𝓞 K),mem_elements.mpr ⟨by exact_mod_cast hn0,by
    rw [← integers_apply h u n hn]; exact (integers h u).isUnit⟩⟩
  have ha : residue f a = integers h u := Units.ext (integers_apply h u n hn).symm
  have he := part_spec ξ a
  change onIdeals ξ (principal f a) = infinity σ f a / part ξ (residue f a) at he
  rw [ha,eq_div_iff_mul_eq',mul_comm] at he
  have he' := congrArg Units.val he
  rw [Units.val_mul] at he'
  change _ * ξ.toFun (span {(n : 𝓞 K)}) = σ ((n : 𝓞 K) : K) at he'
  simpa using he'

/-- The precise inverse-restriction convention used in the paper. -/
theorem theta_iff [NeZero N] (ξ : HeckeChar K σ f) (h : absNorm f ∣ N)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hd : D ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) :
    ThetaInduces ξ D N χ ↔ (part ξ).comp (integers h) =
      (DimensionBridge.epsChar N D).toUnitHom / χ := by
  constructor
  · intro ht
    apply MonoidHom.ext
    intro u
    rw [MonoidHom.div_apply, eq_div_iff_mul_eq',MonoidHom.comp_apply]
    apply Units.ext
    let n : ℤ := ((u : ZMod N).val : ℤ) + N
    have hn : (n : ZMod N) = u.val := by simp [n]
    have hn0 : (n : ℂ) ≠ 0 := by
      have hp : 0 < n := by unfold n; have := NeZero.pos N; omega
      exact_mod_cast hp.ne'
    have hp := part_mul_span ξ h u n hn
    rw [Units.val_mul, eps_apply hD hd u n hn]
    apply mul_right_cancel₀ hn0
    rw [mul_assoc,ht u n hn,mul_left_comm, hp]
  · intro he u n hn
    have hu := DFunLike.congr_fun he u
    rw [MonoidHom.div_apply,eq_div_iff_mul_eq',MonoidHom.comp_apply] at hu
    rw [← eps_apply hD hd u n hn, ← hu, Units.val_mul, mul_comm _ (χ u : ℂ), mul_assoc,
      part_mul_span ξ h u n hn]

/-- Transport the two-unit theorem from the quadratic order to this field's
actual ring of integers. -/
theorem units_pm (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (h4 : 4 < D) (u : (𝓞 K)ˣ) : u = 1 ∨ u = -1 := by
  have hm : -(D : ℤ) % 4 = 0 ∨ -(D : ℤ) % 4 = 1 := by
    rw [← hd]; exact TauCeti.NumberField.discr_emod_four_eq_zero_or_one K
  have : Fact (¬ IsSquare (-(D : ℤ))) := ⟨by
    rintro ⟨a,ha⟩; have := mul_self_nonneg a; omega⟩
  obtain ⟨δ,hδ⟩ := Multiquadratic.exists_sq_eq_discr hK
  rw [hd] at hδ
  have he := QuadraticOrder.numberFieldOrderOfSqrt_eq_intAddMulOrder hK (f := 1)
    hm (by simp [hd]) δ hδ
  rw [NumberFieldOrder.intAddMulOrder_one] at he
  let e := ((QuadraticOrder.equivNumberFieldOrderOfSqrt _ hm δ hδ hK).trans
    (Subalgebra.equivOfEq _ _ (congrArg NumberFieldOrder.toSubalgebra he))).toRingEquiv.trans
    (maximalOrderRingEquiv K)
  let E := Units.mapEquiv e.symm.toMulEquiv
  rcases QuadraticOrder.units_eq_one_or_neg_one_of_neg _ hm (by omega) (by omega)
      (by omega) (E u) with h | h
  · exact Or.inl (E.injective (h.trans (map_one E).symm))
  · exact Or.inr (E.injective (h.trans (Units.ext (by change (-1 : _) = e.symm (-1); rw [map_neg,map_one]))))

theorem automatic (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (h4 : 4 < D) (hdN : D ∣ N)
    {χ : (ZMod N)ˣ →* ℂˣ} (he : DimensionBridge.IsEvenChar χ)
    (h : absNorm f ∣ N) {ρ : FinPart f}
    (hr : ρ.comp (integers h) = (DimensionBridge.epsChar N D).toUnitHom / χ) :
    Compatible σ ρ := by
  intro u
  rcases units_pm hK hd h4 u with rfl | rfl
  · simp
  have e := DFunLike.congr_fun hr (-1)
  have e' : integers h (-1) = red f (-1) := Units.ext (by
    change ZMod.castHom _ (𝓞 K ⧸ f) (-1) = Ideal.Quotient.mk f (-1)
    rw [map_neg,map_one,map_neg,map_one])
  rw [MonoidHom.comp_apply, e', MonoidHom.div_apply, show χ (-1) = 1 from he, div_one] at e
  rw [e]
  apply Units.ext
  rw [eps_apply hD hdN _ (-1) (by simp), kroneckerSym_neg_one hK hd]
  change ((-1 : ℤ) : ℂ) = (σ.comp (algebraMap (𝓞 K) K)) (-1)
  simp

end
end Paper60.CMBridgeWork.IdealCharacters
