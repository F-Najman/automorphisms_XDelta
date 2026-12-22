import CMField
import CMFactors
import CMCross
import Theorems.Thm_TateModule_nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_eq_of_forall_isTorsionPoint_pow_schemeHomOverComp_eq

/-! Faithfulness on the ambient Jacobian and centrality of the integral CM action. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false
namespace Paper60.CMComparison

open Paper60.OggPort Paper60.SectionSeven AlgebraicCurve ModularCurve
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)
local notation "compPt" => NeronModelInfra.schemeHomOverComp

variable {X : Scheme.{0}} {f : X ⟶ base} {L : RelativeGroupLaw Qbar f}
    {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {u v : AddMonoid.End (JH N Δ)}

namespace JacobianPoints
variable (E : JacobianPoints Δ L)

omit [NeZero N] in
theorem nsmul (n : ℕ) (x : JH N Δ) :
    E.pts (n • x) = L.nsmul (𝟙 base) n (E.pts x) := by
  induction n with
  | zero => rw [L.nsmul_zero, zero_nsmul, E.one]
  | succ n ih => rw [succ_nsmul, E.add, ih, L.nsmul_succ]

omit [NeZero N] in
theorem is_torsion (n : ℕ) (x : JH N Δ) :
    L.IsTorsionPoint (𝟙 base) n (E.pts x) ↔ (n : ℤ) • x = 0 := by
  change L.nsmul _ _ _ = L.one _ ↔ _
  rw [← E.nsmul, ← E.one, E.pts.injective.eq_iff, natCast_zsmul]

include E in
omit [NeZero N] in
theorem card (d : ℕ) [SmoothOfRelativeDimension d f] (n : ℕ) (hn : n ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (JH N Δ) (n : ℤ)) = n ^ (2*d) := by
  rw [← RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero
    Qbar f L E.comm E.abelian d n (by exact_mod_cast hn)]
  apply Nat.card_congr
  exact Equiv.subtypeEquiv E.pts fun x => (E.is_torsion n x).symm

omit [NeZero N] in
theorem tate_faithful (p : ℕ) [Fact p.Prime] (hu : E.Algebraic u) (hv : E.Algebraic v)
    (he : tateAction Δ p u = tateAction Δ p v) : u = v := by
  obtain ⟨a, _, ha⟩ := hu
  obtain ⟨b, _, hb⟩ := hv
  let : Smooth f := E.abelian.smooth
  obtain ⟨d, hd⟩ := L.exists_smoothOfRelativeDimension_of_smooth
  have hp := (Fact.out : p.Prime)
  obtain ⟨_, lift⟩ := TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow
    p (JH N Δ) (2*d) (fun n => E.card d _ (pow_ne_zero _ hp.ne_zero))
  have eq : a = b := by
    refine RelativeGroupLaw.eq_of_forall_isTorsionPoint_pow_schemeHomOverComp_eq
      Qbar f L E.comm E.abelian p hp (by exact_mod_cast hp.ne_zero) a b ?_
    intro j z hz
    obtain ⟨x, rfl⟩ := E.pts.surjective z
    obtain ⟨w, hw⟩ := lift j x ((E.is_torsion _ _).mp hz)
    have hx : u ((w : ℕ → JH N Δ) j) = v ((w : ℕ → JH N Δ) j) :=
      congrArg (fun y : TateModule p (JH N Δ) => (y : ℕ → JH N Δ) j) (LinearMap.congr_fun he w)
    rw [hw] at hx
    rw [ha, hb, hx]
  ext x
  exact E.pts.injective ((ha x).symm.trans (eq ▸ hb x))

/-- The arithmetic CM operator commutes with every geometric group endomorphism
on this model, given its algebraic realization and the descent of the model. -/
theorem central (hE : OpenAction E) (A : CMOperator Δ) (hA : E.Algebraic A.op)
    (hv : E.Algebraic v) : Commute A.op v := by
  obtain ⟨p, hp, hn, h⟩ := A.selection
  obtain ⟨D, hd, he⟩ := hE v hv
  apply E.tate_faithful p (hA.mul hv) (hv.mul hA)
  rw [map_mul, map_mul]
  exact (h.central_integral hn A.evaluation D hd v he).eq

end JacobianPoints

variable {ℓ : ℕ} [Fact ℓ.Prime] (M : GoodReduction.Models N Δ ℓ)

/-- Without assuming algebraicity of the CM operator, every algebraic Jacobian
endomorphism commutes with its action on the integral Tate module at the
chosen good prime. -/
theorem fourier_tate_central (A : CMOperator Δ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ p ∣ N ∧
      ∀ v, (fourierPoints M).Algebraic v → Commute (tateAction Δ p A.op) (tateAction Δ p v) := by
  obtain ⟨p, hp, hn, h⟩ := A.selection
  refine ⟨p, hp, hn, fun v hv => ?_⟩
  obtain ⟨D, hd, he⟩ := fourier_open M v hv
  exact h.central_integral hn A.evaluation D hd v he

#print axioms JacobianPoints.tate_faithful
#print axioms JacobianPoints.central
#print axioms fourier_tate_central

end
end Paper60.CMComparison
