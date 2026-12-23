import MF82Cross
import S3FixedPoints
import CheckArithmeticTateGenusRank

/-! A curve automorphism with sufficiently small displacement image on its Jacobian is trivial. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.OggHecke Paper60.OggPort
open Paper60.Specialization Paper60.CMComparison Paper60.SectionThree
open AlgebraicGeometry
open scoped TensorProduct

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

local notation "B" => ↥(xHFunctionFieldBar N Δ)
local notation "J" => JH N Δ
local notation "G" => B ≃ₐ[Qbar] B
local notation "V" => RationalTateModule 2 J

/-- If every displacement lies in an abelian subvariety of dimension (d) with
(2d < g-1), the automorphism is the identity. -/
theorem eq_one_of_small_image {I : PicModel B} {u : AddMonoid.End J}
    (C : Factor I.fourier u) (d : ℕ) [SmoothOfRelativeDimension d C.b]
    (hg : 2 ≤ genusFF Qbar B) (hd : 2 * d < genusFF Qbar B - 1)
    (a : G) (ha : ∀ x : J, move a x - x ∈ u.range) : a = 1 := by
  by_contra hne
  have hF : TauCeti.IsFunctionField Qbar B := (intermediateFourierFieldGenerators N Δ).1
  have hga := hg
  rw [genusFF_eq_analyticGenus] at hga
  have : Finite G := finite_fourierAut N Δ hga
  have hne' : a⁻¹ ≠ 1 := fun he => hne (inv_eq_one.mp he)
  have hk := finrank_fixed_tate_le 2 (by norm_num : (2 : Qbar) ≠ 0) hF a⁻¹ hne'
  let ρ := rationalGaloisRep 2 J G
  let T : Module.End ℚ_[2] V := ρ a⁻¹ - 1
  have hk' : Module.finrank ℚ_[2] T.ker ≤ genusFF Qbar B + 1 := hk
  let v : J →+ u.range := (move a - 1).codRestrict u.range ha
  let i := PeriodTate.tateMap 2 u.range.subtype
  let r := PeriodTate.tateMap 2 v
  let q := i.baseChange ℚ_[2]
  let s := r.baseChange ℚ_[2]
  have hi : Function.Injective i := PeriodTate.tateMap_injective _ Subtype.val_injective
  have hq : Function.Injective q := Module.Flat.lTensor_preserves_injective_linearMap i hi
  have he (z : TateModule 2 J) : i (r z) = TateModule.rep 2 J G a⁻¹ z - z := by
    refine Subtype.ext (funext fun n => ?_)
    change move a ((z : ℕ → J) n) - (z : ℕ → J) n =
      a⁻¹ • (z : ℕ → J) n - (z : ℕ → J) n
    rfl
  have hs (x : V) : q (s x) = T x := by
    induction x using TensorProduct.inductionOn with
    | tmul c z =>
      simp only [q, s, LinearMap.baseChange_tmul, T, ρ, LinearMap.sub_apply,
        one_apply_eq_self, rationalGaloisRep_tmul, he, TensorProduct.tmul_sub]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hle : LinearMap.range T ≤ LinearMap.range q := by
    rintro _ ⟨x,rfl⟩
    exact ⟨s x,hs x⟩
  have hr := Fixed.rank_of_points C.law C.comm C.abelian d C.points C.points_add 2
  have : IsCurveOver Qbar B := by
    obtain ⟨x,ht,_⟩ := hF
    exact isCurveOver_of_isAlgClosed_of_transcendental x ht
  have : Algebra.EssFiniteType Qbar B := hF.essFiniteType
  have hdim : Module.finrank ℚ_[2] V = 2 * genusFF Qbar B :=
    Pic0.finrank_rationalTateModule_eq_two_mul_genusFF_of_charZero Qbar B 2
  have : Module.Finite ℚ_[2] V := Module.finite_of_finrank_pos (by rw [hdim]; omega)
  have hbound : Module.finrank ℚ_[2] (LinearMap.range T) ≤ 2 * d :=
    (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_of_inj hq |>.trans hr).le
  have hrank := T.finrank_range_add_finrank_ker
  rw [hdim] at hrank
  omega

#print axioms eq_one_of_small_image

end
end Paper60.Forget
