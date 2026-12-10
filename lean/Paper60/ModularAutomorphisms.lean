import Paper60.CompactCurve
import Paper60.NormalizerAction

namespace Paper60.Analytic

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups UpperHalfPlane

variable (H : Subgroup SL(2, ℤ))

abbrev ModularQuotient :=
  Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ)) ⧸
    (projectiveGroup H).subgroupOf (Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ)))

private theorem open_faithful :
    Function.Injective (NormalizerAction.quotientPerm (X := ℍ) (projectiveGroup H)) := by
  let : Uncountable ℍ := NormalizerAction.uncountable_upperHalfPlane
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x
  induction x using QuotientGroup.induction_on with
  | _ g =>
    intro h
    apply (QuotientGroup.eq_one_iff g).2
    apply NormalizerAction.mem_of_countable_fixed_sets (projectiveGroup H) _ g h
    intro a ha
    apply Set.Subsingleton.countable
    intro z hz w hw
    by_contra hn
    exact ha ((ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self
      hz hw (Ne.symm hn)).symm ▸ (projectiveGroup H).one_mem)

theorem normalizerAut_eq_iff {g k : Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ))} :
    normalizerAut (H := H) g = normalizerAut k ↔
      (QuotientGroup.mk g : ModularQuotient H) = QuotientGroup.mk k := by
  constructor
  · intro h
    apply open_faithful
    apply Equiv.ext
    intro q
    induction q using Quotient.inductionOn with
    | _ z =>
      exact Subgroup.CompactifiedQuotient.ofQuotient_injective
        (DFunLike.congr_fun h (.ofQuotient (Quotient.mk'' z)))
  · intro h
    apply Diffeomorph.ext
    apply congrFun
    apply (normalizerAut g).continuous.ext_on Subgroup.CompactifiedQuotient.dense_range_ofQuotient
      (normalizerAut k).continuous
    rintro _ ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | _ z =>
      exact congrArg Subgroup.CompactifiedQuotient.ofQuotient (Equiv.congr_fun
        (congrArg (NormalizerAction.quotientPerm (X := ℍ) (projectiveGroup H)) h) (Quotient.mk'' z))

/-- The projective real normalizer quotient parametrizes precisely the modular
biholomorphisms of the compactified modular curve, with no repetitions. -/
noncomputable def modularAutEquiv : ModularQuotient H ≃ {u : Aut H // IsModular u} := by
  let f (q : ModularQuotient H) : {u : Aut H // IsModular u} :=
    ⟨normalizerAut q.out, q.out, rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have e := (normalizerAut_eq_iff H).mp (congrArg Subtype.val h)
    simpa only [Quotient.out_eq] using e
  · rintro ⟨_, g, rfl⟩
    refine ⟨QuotientGroup.mk g, Subtype.ext ?_⟩
    apply (normalizerAut_eq_iff H).mpr
    exact Quotient.out_eq _

theorem card_modularAut : Nat.card {u : Aut H // IsModular u} = Nat.card (ModularQuotient H) :=
  Nat.card_congr (modularAutEquiv H).symm

end Paper60.Analytic
