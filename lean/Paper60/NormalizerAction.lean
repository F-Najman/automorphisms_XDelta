import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Real.Cardinality

/-! The normalizer action on the points of the open analytic quotient in §2. -/

namespace Paper60
namespace NormalizerAction

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)

abbrev OrbitSpace (H : Subgroup G) (X : Type*) [MulAction G X] :=
  MulAction.orbitRel.Quotient H X

private def onOrbits (g : Subgroup.normalizer (H : Set G)) :
    OrbitSpace H X → OrbitSpace H X :=
  Quotient.map (fun x => (g : G) • x) (by
    rintro x y ⟨h, rfl⟩
    refine ⟨⟨g * (h : G) * (g : G)⁻¹, (g.property (h : G)).mp h.property⟩, ?_⟩
    change ((g : G) * (h : G) * (g : G)⁻¹) • ((g : G) • y) =
      (g : G) • ((h : G) • y)
    simp [mul_smul])

/-- Action on the orbit space, before taking the quotient of the normalizer. -/
def normalizerPerm : Subgroup.normalizer (H : Set G) →* Equiv.Perm (OrbitSpace H X) where
  toFun g :=
    { toFun := onOrbits H g
      invFun := onOrbits H g⁻¹
      left_inv := fun z => Quotient.inductionOn z fun x => by
        change Quotient.mk _ ((g : G)⁻¹ • ((g : G) • x)) = _
        rw [inv_smul_smul]
      right_inv := fun z => Quotient.inductionOn z fun x => by
        change Quotient.mk _ ((g : G) • ((g : G)⁻¹ • x)) = _
        rw [smul_inv_smul] }
  map_one' := Equiv.ext fun z => Quotient.inductionOn z fun x => by
    change Quotient.mk _ ((1 : G) • x) = _
    rw [one_smul]
    rfl
  map_mul' g k := Equiv.ext fun z => Quotient.inductionOn z fun x => by
    change Quotient.mk _ (((g : G) * k) • x) = _
    rw [mul_smul]
    rfl

theorem subgroup_le_ker :
    H.subgroupOf (Subgroup.normalizer (H : Set G)) ≤ (normalizerPerm (X := X) H).ker := by
  intro g hg
  apply Equiv.ext
  intro z
  induction z using Quotient.inductionOn with
  | _ x => exact Quotient.sound ⟨⟨g, hg⟩, rfl⟩

/-- The action of Nor(H)/H on H-orbits. -/
def quotientPerm : (Subgroup.normalizer (H : Set G) ⧸
    H.subgroupOf (Subgroup.normalizer (H : Set G))) →* Equiv.Perm (OrbitSpace H X) :=
  QuotientGroup.lift _ (normalizerPerm H) (subgroup_le_ker H)

theorem quotientPerm_mk (g : Subgroup.normalizer (H : Set G)) (x : X) :
    quotientPerm H (QuotientGroup.mk g) (Quotient.mk _ x) =
      Quotient.mk _ ((g : G) • x) := rfl


open Matrix
open scoped MatrixGroups UpperHalfPlane

private theorem eq_sign_of_mapGL_central (g : SL(2, ℝ))
    (hc : SpecialLinearGroup.mapGL ℝ g ∈ Subgroup.center _) :
    g = 1 ∨ g = -1 := by
  obtain ⟨r, hr⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hc
  have he : Matrix.scalar (Fin 2) r = g.val := by simpa using hr
  have hd := g.property
  rw [← he] at hd
  simp [Matrix.scalar_apply] at hd
  rcases hd with rfl | rfl
  · left
    exact Subtype.ext (by simpa using he.symm)
  · right
    apply Subtype.ext
    rw [← he]
    ext i j
    simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
    split <;> simp_all

private theorem fixed_subsingleton {g : SL(2, ℝ)} (h1 : g ≠ 1) (hm : g ≠ -1) :
    {z : ℍ | g • z = z}.Subsingleton := by
  let a := SpecialLinearGroup.mapGL ℝ g
  have ha : a ∉ Subgroup.center _ :=
    fun hc => (eq_sign_of_mapGL_central g hc).elim h1 hm
  have hpos : 0 < a.val.det := by simp [a]
  intro z hz w hw
  change a • z = z at hz
  change a • w = w at hw
  have he := UpperHalfPlane.isElliptic_of_exists_smul_eq_self hpos ha ⟨z, hz⟩
  exact ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos he).mp hz).trans
    ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos he).mp hw).symm

/-- A nontrivial coset cannot act trivially on every orbit if its members
each have only countably many fixed points on an uncountable space. -/
theorem mem_of_countable_fixed_sets [Countable H] [Uncountable X]
    (hfix : ∀ a : G, a ∉ H → {z : X | a • z = z}.Countable)
    (g : Subgroup.normalizer (H : Set G)) (hg : normalizerPerm (X := X) H g = 1) :
    (g : G) ∈ H := by
  classical
  by_contra hn
  let F (h : H) := {z : X | ((h : G)⁻¹ * g) • z = z}
  have small (h : H) : (F h).Countable := by
    apply hfix
    intro he
    exact hn (by simpa using H.mul_mem h.property he)
  apply Set.not_countable_univ (α := X)
  apply (Set.countable_iUnion small).mono
  intro z _
  have hz := Equiv.congr_fun hg (Quotient.mk _ z)
  change Quotient.mk (MulAction.orbitRel H X) ((g : G) • z) = Quotient.mk _ z at hz
  obtain ⟨h, hh⟩ := Quotient.exact hz
  apply Set.mem_iUnion.mpr
  refine ⟨h, ?_⟩
  change ((h : G)⁻¹ * g) • z = z
  change (h : G) • z = (g : G) • z at hh
  rw [mul_smul, ← hh, inv_smul_smul]

theorem uncountable_upperHalfPlane : Uncountable ℍ := by
  let f (t : ℝ) : ℍ := ⟨⟨t, 1⟩, zero_lt_one⟩
  exact (show Function.Injective f from fun _ _ ht => congrArg UpperHalfPlane.re ht).uncountable

/-- For a countable subgroup containing −I, the kernel of the normalizer action
on the upper-half-plane orbits consists exactly of the subgroup itself. -/
theorem mem_of_trivial_action (Γ : Subgroup SL(2, ℝ)) [Countable Γ]
    (hsign : (-1 : SL(2, ℝ)) ∈ Γ) (g : Subgroup.normalizer (Γ : Set SL(2, ℝ)))
    (hg : normalizerPerm (X := ℍ) Γ g = 1) : (g : SL(2, ℝ)) ∈ Γ := by
  let : Uncountable ℍ := uncountable_upperHalfPlane
  apply mem_of_countable_fixed_sets Γ _ g hg
  intro a ha
  exact (fixed_subsingleton (g := a) (fun he => ha (he.symm ▸ Γ.one_mem))
    (fun he => ha (he.symm ▸ hsign))).countable

theorem quotientPerm_injective (Γ : Subgroup SL(2, ℝ)) [Countable Γ]
    (hsign : (-1 : SL(2, ℝ)) ∈ Γ) :
    Function.Injective (quotientPerm (X := ℍ) Γ) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x
  induction x using QuotientGroup.induction_on with
  | _ g =>
    intro h
    exact (QuotientGroup.eq_one_iff g).2 (mem_of_trivial_action Γ hsign g h)

end NormalizerAction
end Paper60
