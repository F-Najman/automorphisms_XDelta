import MF82Order

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.Descent Paper60.OggPort Paper60.OggHecke Paper60.SectionSeven
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped MatrixGroups Classical

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "K" d:max => ↥(twistedInvariants N d κ)

open Paper60.CMComparison GoodReductionJacobian
local notation "compPt" => NeronModelInfra.schemeHomOverComp
local notation "Pic" => PicModel (B Δ)
local notation "EndJ" => AddMonoid.End (JH N Δ)
local notation "H" => Deck.group N Δ Δ'
local notation "Ga" => ((B Δ) ≃ₐ[Qbar] (B Δ))

open scoped TensorProduct
namespace Blocks
variable {I : PicModel ↥(xHFunctionFieldBar N Δ)}
namespace Cut
variable (P Q : Cut I)

omit [NeZero N] in
theorem other_apply (x : JH N Δ) : P.other.op x = P.scale • x - P.op x := rfl

omit [NeZero N] in
theorem kills_self (x : JH N Δ) : P.other.op (P.op x) = 0 := by
  exact sub_eq_zero.mpr (P.scale_on ⟨x,rfl⟩).symm

theorem le_other (h : ∀ x, Q.op (P.op x) = 0) : P.op.range ≤ Q.other.op.range := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := CMOperator.divisible Q.scale Q.nz x
  exact ⟨P.op y, by erw [Q.other_apply, h, sub_zero, map_zsmul]; rfl⟩

omit [NeZero N] in
theorem comm (x : JH N Δ) : P.op (Q.op x) = Q.op (P.op x) :=
  DFunLike.congr_fun (P.central _ Q.alg) x

theorem join_range :
    (P.other.meet Q.other).other.op.range = P.op.range ⊔ Q.op.range := by
  refine le_antisymm ?_ (sup_le (P.le_other _ ?_) (Q.le_other _ ?_))
  · rintro _ ⟨x,rfl⟩
    have e : (P.other.meet Q.other).other.op x =
        P.op (Q.scale • x) + Q.op (P.other.op x) := by
      rw [other_apply]
      change (P.scale * Q.scale) • x - P.other.op (Q.other.op x) = _
      rw [Q.other_apply, map_sub, P.other.comm Q, P.other_apply (Q.scale • x), mul_smul]
      abel
    erw [e]
    exact AddSubgroup.add_mem_sup ⟨_,rfl⟩ ⟨_,rfl⟩
  · intro x
    change P.other.op (Q.other.op (P.op x)) = _
    rw [P.other.comm Q.other, P.kills_self, map_zero]
  · intro x
    change P.other.op (Q.other.op (Q.op x)) = _
    rw [Q.kills_self, map_zero]

theorem sup_exists (I : PicModel ↥(xHFunctionFieldBar N Δ)) (f : Cut I → Prop) :
    ∃ Q : Cut I, Q.op.range = ⨆ P : Cut I, ⨆ (_ : f P), P.op.range := by
  let U := ⨆ P : Cut I, ⨆ (_ : f P), P.op.range
  let good := fun n => ∃ Q : Cut I, Q.op.range ≤ U ∧ Q.size = n
  let k := (whole I).other
  have hk : good k.size := by
    refine ⟨k, ?_, rfl⟩
    rintro _ ⟨x,rfl⟩
    change (1 : ℤ) • x - x ∈ U
    rw [one_smul,sub_self]
    exact U.zero_mem
  obtain ⟨Q, hQ, eQ⟩ := Nat.findGreatest_spec k.size_le hk
  refine ⟨Q, le_antisymm hQ (iSup_le fun P => iSup_le fun h => ?_)⟩
  let R := (Q.other.meet P.other).other
  have eR : R.op.range = _ := Q.join_range P
  have hu : R.op.range ≤ U := by
    rw [eR]
    exact sup_le hQ (le_iSup_of_le P (le_iSup_of_le h le_rfl))
  have hr : R.size ≤ Q.size := by
    rw [eQ]
    exact Nat.le_findGreatest R.size_le ⟨R,hu,rfl⟩
  have hqr : Q.op.range ≤ R.op.range := eR.symm ▸ le_sup_left
  have hrq : R.op.range ≤ Q.op.range := by
    by_contra nh
    exact hr.not_gt (size_lt _ _ (lt_of_le_not_ge hqr nh))
  exact le_trans (show P.op.range ≤ R.op.range by rw [eR]; exact le_sup_right) hrq
end Cut

/-- The sum defining S is itself the image of a geometric central projector.
In particular its existence and its relative dimension are not extra assumptions. -/
theorem shared_exists (I : PicModel ↥(xHFunctionFieldBar N Δ)) (Δ' : Subgroup (ZMod N)ˣ) :
    ∃ (P : Cut I) (S : Factor I.fourier P.op) (d : ℕ),
      P.op.range = sharedPart I Δ' ∧ SmoothOfRelativeDimension d S.b := by
  obtain ⟨P,hP⟩ := Cut.sup_exists I (fun Q => Q.Primitive ∧ Q.Shared Δ')
  obtain ⟨S⟩ := P.alg.factor
  let : Smooth S.b := S.abelian.smooth
  obtain ⟨d,hd⟩ := S.law.exists_smoothOfRelativeDimension_of_smooth
  exact ⟨P,S,d,hP,hd⟩

#print axioms Cut.exhaust
#print axioms shared_exists
end Blocks

end Paper60.Forget
