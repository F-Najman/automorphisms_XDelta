import CheckRealTwistSetup
import Theorems.Thm_ModularCurve_periodMapOf_apply_eq_periodOf

/-! The plus periods are the invariant part of parabolic cohomology under
reflection. Coefficient automorphisms preserve this part and the kernels of
the good Hecke operators. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Paper60.OggPort.RealTwist

open CongruenceSubgroup ModularCurve HeckeRing.GL2
open IndependentWork.HeckeInclusion OggHecke
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

variable {N : ℕ} [NeZero N]

private abbrev Bot (N : ℕ) := CohCarrier.GammaH N ⊥

local instance botFiniteIndex : (Bot N).FiniteIndex := by
  rw [show Bot N = Gamma1 N from GammaH_bot N]
  infer_instance

private def toGammaOne : CuspForm (Bot N) 2 →ₗ[ℂ] CuspForm (Gamma1 N) 2 :=
  resH (Gamma1_le_GammaH N ⊥)

private def toBot (f : CuspForm (Gamma1 N) 2) : CuspForm (Bot N) 2 :=
  CuspForm.restrict (Subgroup.map_mono (GammaH_bot N).le) f

omit [NeZero N] in
private theorem toGammaOne_toBot (f : CuspForm (Gamma1 N) 2) :
    toGammaOne (toBot f) = f := by
  apply DFunLike.coe_injective
  rfl

private def botElt (γ : Gamma1 N) : Bot N := ⟨γ.val, Gamma1_le_GammaH N ⊥ γ.property⟩

omit [NeZero N] in
private theorem botElt_surjective : Function.Surjective (botElt (N := N)) := by
  intro γ
  exact ⟨⟨γ.val, (GammaH_bot N).le γ.property⟩, Subtype.ext rfl⟩

private theorem period_restrict {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ'.FiniteIndex]
    (h : Γ' ≤ Γ) (f : CuspForm Γ 2) (γ : Γ') :
    periodMapOf Γ' (CuspForm.restrict (Subgroup.map_mono h) f) (Additive.ofMul γ) =
      periodMapOf Γ f (Additive.ofMul (⟨γ.val, h γ.property⟩ : Γ)) := by
  rw [periodMapOf_apply_eq_periodOf, periodMapOf_apply_eq_periodOf]
  rfl

private theorem plus_toGammaOne (f : CuspForm (Bot N) 2) (γ : Gamma1 N) :
    plus (toGammaOne f) γ = periodMapOf (Bot N) f (Additive.ofMul (botElt γ)) +
      periodMapOf (Bot N) f (Additive.ofMul (CohCarrier.jConjGammaH N ⊥ (botElt γ))) := by
  unfold plus toGammaOne
  let h := Gamma1_le_GammaH N (⊥ : Subgroup (ZMod N)ˣ)
  change periodMapOf (Gamma1 N) (CuspForm.restrict (Subgroup.map_mono h) f) (Additive.ofMul γ) +
    periodMapOf (Gamma1 N) (CuspForm.restrict (Subgroup.map_mono h) f) (Additive.ofMul (reflect γ)) = _
  rw [period_restrict h, period_restrict h]
  rfl

private theorem toGammaOne_hecke {q : ℕ} [NeZero q] (hq : q.Prime) (hqN : ¬ q ∣ N)
    (f : CuspForm (Bot N) 2) :
    toGammaOne (CuspForm.heckeTLinH 2 hq hqN f) = heckeTCuspNat 2 q (toGammaOne f) := by
  let e := DiamondCompare.identify N (⊥ : Subgroup (ZMod N)ˣ)
  let h₁ := gamma1_le_gammaDelta N (⊥ : Subgroup (ZMod N)ˣ)
  let h₀ := gammaDelta_le_gamma0 N (⊥ : Subgroup (ZMod N)ˣ)
  let j : GoodHeckeGen N ∅ := .inl ⟨q, hq, hqN, Set.notMem_empty _⟩
  have he : e.conjRingEquiv (cuspHeckeGenerator N ⊥ ∅ j) = heckeH h₁ h₀ q := by
    rw [← cuspHeckeEval_X]
    exact DiamondCompare.eval_hecke N ⊥ hq hqN
  have h : e (CuspForm.heckeTLinH 2 hq hqN f) = heckeH h₁ h₀ q (e f) := by
    rw [← he]
    change e (CuspForm.heckeTLinH 2 hq hqN f) =
      e (CuspForm.heckeTLinH 2 hq hqN (e.symm (e f)))
    rw [e.symm_apply_apply]
  have hr := congrArg (resH h₁) h
  rw [resH_heckeH] at hr
  exact hr

private theorem transfer_comp {G C C' : Type} [Group G] {K : Subgroup G} [K.FiniteIndex]
    [CommGroup C] [CommGroup C'] (g : C →* C') (θ : K →* C) :
    MonoidHom.transfer (g.comp θ) = g.comp (MonoidHom.transfer θ) := by
  ext x
  rw [MonoidHom.comp_apply, MonoidHom.transfer_def _ default, MonoidHom.transfer_def _ default]
  simp only [Subgroup.leftTransversals.diff, MonoidHom.coe_comp, Function.comp_apply, map_prod]

omit [NeZero N] in
private theorem heckeT_comp_coeff (q : ℕ) [NeZero q] (σ : ℂ →+ ℂ)
    (φ : CohCarrier.H1 N ⊥ ℂ) :
    CohCarrier.heckeT N ⊥ q ℂ (σ.comp φ) = σ.comp (CohCarrier.heckeT N ⊥ q ℂ φ) := by
  have h : (AddMonoidHom.toMultiplicativeRight (σ.comp φ)).comp (CohCarrier.conjL N ⊥ q) =
      (AddMonoidHom.toMultiplicative σ).comp
        ((AddMonoidHom.toMultiplicativeRight φ).comp (CohCarrier.conjL N ⊥ q)) := by
    ext
    rfl
  change MonoidHom.toAdditiveLeft (MonoidHom.transfer
    ((AddMonoidHom.toMultiplicativeRight (σ.comp φ)).comp (CohCarrier.conjL N ⊥ q))) =
    σ.comp (MonoidHom.toAdditiveLeft (MonoidHom.transfer
      ((AddMonoidHom.toMultiplicativeRight φ).comp (CohCarrier.conjL N ⊥ q))))
  rw [h, transfer_comp]
  ext
  rfl

/-- The linear map with value the sum of the two reflected periods. -/
def plusLinear : CuspForm (Gamma1 N) 2 →ₗ[ℂ] (Gamma1 N → ℂ) where
  toFun := plus
  map_add' f g := by
    funext γ
    change plus (f + g) γ = plus f γ + plus g γ
    simp only [plus, periodMapOf_apply_eq_periodOf, map_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c f := by
    funext γ
    change plus (c • f) γ = c • plus f γ
    simp only [plus, periodMapOf_apply_eq_periodOf, map_smul, smul_add]

/-- The plus periods commute with complex linear combinations. -/
theorem plus_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → CuspForm (Gamma1 N) 2)
    (γ : Gamma1 N) : plus (∑ i, c i • f i) γ = ∑ i, c i * plus (f i) γ := by
  change plusLinear (∑ i, c i • f i) γ = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, plusLinear,
    LinearMap.coe_mk, AddHom.coe_mk]

private theorem es_apply {J : Bot N →* Bot N}
    {ES : (CuspForm (Bot N) 2 × CuspForm (Bot N) 2) →ₗ[ℂ] CohCarrier.H1 N ⊥ ℂ}
    (hJ : ∀ γ : Bot N, (J γ).val = Period.jConjSL γ.val)
    (hES : ∀ (f g : CuspForm (Bot N) 2) (γ : Bot N),
      ES (f, g) (Additive.ofMul γ) = periodMapOf (Bot N) f (Additive.ofMul γ) +
        periodMapOf (Bot N) f (Additive.ofMul (J γ)) +
        periodMapOf (Bot N) g (Additive.ofMul γ) -
        periodMapOf (Bot N) g (Additive.ofMul (J γ)))
    (f : CuspForm (Bot N) 2) (γ : Gamma1 N) :
    ES (f, 0) (Additive.ofMul (botElt γ)) = plus (toGammaOne f) γ := by
  have hj : J (botElt γ) = CohCarrier.jConjGammaH N ⊥ (botElt γ) := Subtype.ext (hJ _)
  simp only [hES, plus_toGammaOne, hj, periodMapOf_apply_eq_periodOf, map_zero, add_zero, sub_zero]

/-- A weight-two cusp form on Γ₁ is determined by its plus periods. -/
theorem plus_injective : Function.Injective (plus (N := N)) := by
  obtain ⟨J, ES, hJ, hES, hinj, _⟩ := CohCarrier.exists_eichlerShimura_H1_gammaH N ⊥
  intro f g h
  have h' : ES (toBot f, 0) = ES (toBot g, 0) := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨γ, hγ⟩ := botElt_surjective (Additive.toMul x)
    change ES (toBot f, 0) (Additive.ofMul (Additive.toMul x)) =
      ES (toBot g, 0) (Additive.ofMul (Additive.toMul x))
    rw [← hγ, es_apply hJ hES, es_apply hJ hES, toGammaOne_toBot, toGammaOne_toBot, h]
  have ht := congrArg (fun fg : CuspForm (Bot N) 2 × CuspForm (Bot N) 2 => toGammaOne fg.1) (hinj h')
  simpa only [toGammaOne_toBot] using ht

/-- Coefficient conjugation on the plus periods preserves all the good Hecke
vanishing conditions in the inert kernel. -/
theorem exists_conjugate {d : ℤ} {B : Finset ℕ} {f : CuspForm (Gamma1 N) 2}
    (hf : InertKernel d B f) (σ : ℂ ≃+* ℂ) :
    ∃ g : CuspForm (Gamma1 N) 2, InertKernel d B g ∧
      ∀ γ : Gamma1 N, plus g γ = σ (plus f γ) := by
  obtain ⟨J, ES, hJ, hES, hinj, hrange, hhecke, _⟩ :=
    CohCarrier.exists_eichlerShimura_H1_gammaH N ⊥
  let P := periodMapOf (Bot N)
  let f₀ := toBot f
  let φ : CohCarrier.H1 N ⊥ ℂ := σ.toAddMonoidHom.comp (ES (f₀, 0))
  have hfpar : ES (f₀, 0) ∈ Period.parabolicHoms ℂ (Bot N) ℂ :=
    hrange ▸ LinearMap.mem_range_self ES (f₀, 0)
  have hφ : φ ∈ Period.parabolicHoms ℂ (Bot N) ℂ := by
    intro γ hγ
    change σ (ES (f₀, 0) (Additive.ofMul γ)) = 0
    rw [hfpar γ hγ, map_zero]
  rw [← hrange] at hφ
  obtain ⟨⟨g, h⟩, hgh⟩ := hφ
  have hJJ (γ : Bot N) : J (J γ) = γ :=
    Subtype.ext (by rw [hJ, hJ, Period.jConjSL_jConjSL])
  have hfixed (γ : Bot N) : φ (Additive.ofMul (J γ)) = φ (Additive.ofMul γ) := by
    change σ (ES (f₀, 0) (Additive.ofMul (J γ))) = σ (ES (f₀, 0) (Additive.ofMul γ))
    congr 1
    rw [hES, hES, hJJ]
    simp only [periodMapOf_apply_eq_periodOf, map_zero, sub_zero, add_comm]
  have hanti (γ : Bot N) : P h (Additive.ofMul γ) = P h (Additive.ofMul (J γ)) := by
    have hsymm := hfixed γ
    rw [← hgh, hES, hES, hJJ] at hsymm
    change P g (Additive.ofMul (J γ)) + P g (Additive.ofMul γ) +
      P h (Additive.ofMul (J γ)) - P h (Additive.ofMul γ) =
      P g (Additive.ofMul γ) + P g (Additive.ofMul (J γ)) +
      P h (Additive.ofMul γ) - P h (Additive.ofMul (J γ)) at hsymm
    linear_combination - (1 / 2 : ℂ) * hsymm
  have hg : ES (g, 0) = φ := by
    rw [← hgh]
    apply AddMonoidHom.ext
    intro x
    change ES (g, 0) (Additive.ofMul (Additive.toMul x)) =
      ES (g, h) (Additive.ofMul (Additive.toMul x))
    rw [hES, hES, hanti, periodMapOf_apply_eq_periodOf (Bot N) 0,
      periodMapOf_apply_eq_periodOf (Bot N) 0, map_zero, map_zero, add_zero, sub_zero]
    ring
  refine ⟨toGammaOne g, ?_, ?_⟩
  · intro q hq hqN hqB hdq
    let : NeZero q := ⟨hq.ne_zero⟩
    let hgood := hq.coprime_iff_not_dvd.mp hqN
    have hfT : CuspForm.heckeTLinH 2 hq hgood f₀ = 0 := by
      apply resH_injective (Gamma1_le_GammaH N ⊥)
      change toGammaOne (CuspForm.heckeTLinH 2 hq hgood f₀) = toGammaOne 0
      rw [toGammaOne_hecke, map_zero, show toGammaOne f₀ = f from toGammaOne_toBot f]
      exact hf q hq hqN hqB hdq
    have hfcoh := hhecke q hq hgood f₀ 0
    rw [hfT, map_zero] at hfcoh
    change ES 0 = _ at hfcoh
    rw [map_zero] at hfcoh
    have hgcoh := hhecke q hq hgood g 0
    rw [map_zero, hg, heckeT_comp_coeff, ← hfcoh, AddMonoidHom.comp_zero] at hgcoh
    have hgT : CuspForm.heckeTLinH 2 hq hgood g = 0 :=
      congrArg Prod.fst (hinj (hgcoh.trans (map_zero ES).symm))
    rw [← toGammaOne_hecke hq hgood, hgT, map_zero]
  · intro γ
    rw [← es_apply hJ hES, hg]
    change σ (ES (f₀, 0) (Additive.ofMul (botElt γ))) = _
    rw [es_apply hJ hES, show toGammaOne f₀ = f from toGammaOne_toBot f]

#print axioms plus_injective
#print axioms plus_sum
#print axioms exists_conjugate

end
end Paper60.OggPort.RealTwist
