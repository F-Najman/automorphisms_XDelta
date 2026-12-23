import CMImage
import CheckArithmeticTateGenusRank
import Theorems.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq
import Theorems.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison
open Paper60.OggPort Paper60.OggHecke AlgebraicCurve ModularCurve
open scoped TensorProduct Classical
noncomputable section

/-! Compare the Tate module of the arithmetic image subgroup with the image of
the operator on the ambient Tate module. The two integral lattices need not be equal
when the prime divides the denominator of the projector. -/

variable {M : Type} [AddCommGroup M] {m : ℤ}

theorem image_rank (p : ℕ) [Fact p.Prime] [Module.Free ℤ_[p] (TateModule p M)]
    [Module.Finite ℤ_[p] (TateModule p M)] (u : AddMonoid.End M)
    (hm : m ≠ 0) (hu : u * u = m • u) :
    Module.finrank ℤ_[p] (TateModule p u.range) =
      Module.finrank ℤ_[p] (LinearMap.range (TateModule.rep p M (AddMonoid.End M) u)) := by
  let i := PeriodTate.tateMap p u.range.subtype
  let r := PeriodTate.tateMap p u.rangeRestrict
  let T := TateModule.rep p M (AddMonoid.End M) u
  have hi : Function.Injective i := PeriodTate.tateMap_injective _ Subtype.val_injective
  have hc (z : TateModule p M) : i (r z) = T z := Subtype.ext (funext fun _ => rfl)
  have he (z : u.range) : u z.val = m • z.val := by
    obtain ⟨y, hy⟩ := z.property
    rw [← hy]
    exact DFunLike.congr_fun hu y
  have hx (x : TateModule p u.range) : T (i x) = m • i x := by
    refine Subtype.ext (funext fun n => ?_)
    change _ = TateModule.proj p M n (m • i x)
    rw [map_zsmul]
    exact he ((x : ℕ → u.range) n)
  have hsub : LinearMap.range T ≤ LinearMap.range i := by
    rintro _ ⟨z, rfl⟩
    exact ⟨r z, hc z⟩
  let f := (T.comp i).codRestrict (LinearMap.range T) (fun x => LinearMap.mem_range_self T (i x))
  have hf : Function.Injective f := by
    intro x y heq
    have eq : T (i x) = T (i y) := congrArg Subtype.val heq
    rw [hx, hx, ← Int.cast_smul_eq_zsmul ℤ_[p], ← Int.cast_smul_eq_zsmul ℤ_[p]] at eq
    have hm' : (m : ℤ_[p]) ≠ 0 := by exact_mod_cast hm
    exact hi (smul_right_injective _ hm' eq)
  have hr := LinearMap.finrank_range_of_inj hi
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
    ((Submodule.finrank_mono hsub).trans_eq hr)

section Application
variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {Q : PolynomialAt N} {u : AddMonoid.End (JH N Δ)} {p : ℕ} [Fact p.Prime]

/-- Every prime gives the same rank for the actual subgroup of arithmetic divisor
classes. Only the auxiliary prime used to choose the polynomial has to avoid the level. -/
theorem SelectsCM.arithmetic_image_rank (hs : SelectsCM Δ p m Q) (hp : ¬ p ∣ N)
    (hm : m ≠ 0) (hu : Evaluates Δ Q u) (r : ℕ) [Fact r.Prime] :
    Module.finrank ℤ_[r] (TateModule r u.range) =
      2 * Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ) := by
  let : Module.Finite ℤ_[r] (TateModule r (JH N Δ)) := (moduleFinite_and_free_padicInt_tateModule_jH N r Δ).1
  let : Module.Free ℤ_[r] (TateModule r (JH N Δ)) := (moduleFinite_and_free_padicInt_tateModule_jH N r Δ).2
  exact (image_rank r u hm (hs.identities hp hu).2).trans
    ((hu.period_rank r).trans (congrArg (2 * ·) (hs.cover_rank hp hu)))

#print axioms SelectsCM.arithmetic_image_rank
end Application

/-- The complementary operator to the integral CM operator. -/
def complement (m : ℤ) (u : AddMonoid.End M) : AddMonoid.End M := m • (1 : AddMonoid.End M) - u

theorem complement_apply (u : AddMonoid.End M) (x : M) :
    complement m u x = m • x - u x := rfl

def addImages (m : ℤ) (u : AddMonoid.End M) :
    u.range × (complement m u).range →+ M where
  toFun x := x.1.val + x.2.val
  map_zero' := by simp
  map_add' x y := by
    change x.1.val + y.1.val + (x.2.val + y.2.val) =
      x.1.val + x.2.val + (y.1.val + y.2.val)
    abel

theorem addImages_surjective (u : AddMonoid.End M)
    (hdiv : ∀ x : M, ∃ y : M, m • y = x) : Function.Surjective (addImages m u) := by
  intro x
  obtain ⟨y, rfl⟩ := hdiv x
  refine ⟨(⟨u y, y, rfl⟩, ⟨complement m u y, y, rfl⟩), ?_⟩
  change u y + (m • y - u y) = m • y
  abel

theorem kernel_in_torsion (u : AddMonoid.End M) (hu : u * u = m • u)
    (z : (addImages m u).ker) : m • z.val.1.val = 0 := by
  have he : z.val.1.val + z.val.2.val = 0 := z.property
  obtain ⟨x, hx⟩ := z.val.1.property
  obtain ⟨y, hy⟩ := z.val.2.property
  rw [← hx, ← hy] at he
  change u x + (m • y - u y) = 0 at he
  have eq := congrArg u he
  have ha (a : M) : u (u a) = m • u a := DFunLike.congr_fun hu a
  rw [map_add, map_sub, map_zsmul, ha, ha, map_zero, sub_self, add_zero] at eq
  rwa [← hx]

theorem finite_kernel (u : AddMonoid.End M) (hu : u * u = m • u)
    (hfin : Finite {x : M // m.natAbs • x = 0}) : Finite (addImages m u).ker := by
  let f (z : (addImages m u).ker) : {x : M // m.natAbs • x = 0} :=
    ⟨z.val.1.val, by
      have h := kernel_in_torsion u hu z
      rw [← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs]
      rcases le_total 0 m with hm | hm
      · rwa [abs_of_nonneg hm]
      · rw [abs_of_nonpos hm, neg_smul, h, neg_zero]⟩
  apply Finite.of_injective f
  intro x y he
  have he' : x.val.1.val = y.val.1.val := congrArg (fun z : {x : M // m.natAbs • x = 0} => z.val) he
  have hx : x.val.1.val + x.val.2.val = 0 := x.property
  have hy : y.val.1.val + y.val.2.val = 0 := y.property
  rw [he'] at hx
  exact Subtype.ext (Prod.ext (Subtype.ext he') (Subtype.ext (add_left_cancel (hx.trans hy.symm))))

theorem picard_sum {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (u : AddMonoid.End (Pic0 K F)) (hm : m ≠ 0) (hu : u * u = m • u) :
    Function.Surjective (addImages m u) ∧ Finite (addImages m u).ker := by
  have : IsCurveOver K F := by
    obtain ⟨x, hx, hfin⟩ := hfg
    exact isCurveOver_of_isAlgClosed_of_transcendental x hx
  have hn := Int.natAbs_ne_zero.mpr hm
  constructor
  · apply addImages_surjective
    intro x
    obtain ⟨y, hy⟩ := Pic0.exists_nsmul_eq K F hfg m.natAbs hn x
    rw [← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs] at hy
    rcases le_total 0 m with hm' | hm'
    · exact ⟨y, by rwa [abs_of_nonneg hm'] at hy⟩
    · exact ⟨-y, by rw [abs_of_nonpos hm', neg_zsmul] at hy; exact (zsmul_neg y m).trans hy⟩
  · exact finite_kernel u hu (Pic0.finite_and_card_torsion_le_of_natCast_ne_zero K F hfg
      m.natAbs hn (by exact_mod_cast hn)).1

theorem jacobian_sum {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    (u : AddMonoid.End (JH N Δ)) (hm : m ≠ 0) (hu : u * u = m • u) :
    Function.Surjective (addImages m u) ∧ Finite (addImages m u).ker :=
  picard_sum (K := AlgebraicClosure ℚ) (F := ↥(xHFunctionFieldBar N Δ))
    (intermediateFourierFieldGenerators N Δ).1 u hm hu

#print axioms jacobian_sum

end
end Paper60.CMComparison
