import Paper60.X20ModelWork.QuarticIdentity
import Paper60.IndependentWork.SinglePole

/-! The plane quartic of X₁(20) in the normalization of the paper's Magma computation. -/

namespace Paper60.X20ModelWork.PlaneQuartic

open TauCeti.RiemannSurface CongruenceSubgroup
open Coordinates CuspArithmetic QuarticIdentity
open scoped IntermediateField MatrixGroups

noncomputable section

/-- The homogeneous quartic in the level-20 row of `logs/models/t_small.log`. -/
def quartic {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 3 * c - a ^ 2 * b ^ 2 - 3 * a ^ 2 * c ^ 2 + a * b ^ 3 + 4 * a * c ^ 3 - 2 * c ^ 4

/-- The quadrics through the three singular points of Yang's plane quintic give coordinates
`x² + y, x(y-1), y(y-1)`. The Magma coordinates are `W-V, U+W, -V`. -/
theorem quartic_substitution {R : Type*} [CommRing R] (x y : R) :
    quartic ((y - x) * (y - 1)) (x ^ 2 + y ^ 2) (x * (1 - y)) =
      (y - 1) * (x ^ 2 + y ^ 2) * FourierCertificate.residual x y := by
  unfold quartic FourierCertificate.residual
  ring

variable {K : Type*} [Field K]

/-- The first coordinate in the affine chart with third coordinate one. -/
def aCoord (x y : K) : K := (x - y) / x

/-- The second coordinate in the same affine chart. -/
def bCoord (x y : K) : K := (x ^ 2 + y ^ 2) / (x * (1 - y))

theorem affine_quartic {x y : K} (hx : x ≠ 0) (hy : y ≠ 1)
    (h : FourierCertificate.residual x y = 0) :
    quartic (aCoord x y) (bCoord x y) 1 = 0 := by
  have hc : x * (1 - y) ≠ 0 := mul_ne_zero hx (sub_ne_zero.mpr hy.symm)
  apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 4 hc)
  calc
    (x * (1 - y)) ^ 4 * quartic (aCoord x y) (bCoord x y) 1 =
        quartic ((y - x) * (y - 1)) (x ^ 2 + y ^ 2) (x * (1 - y)) := by
      unfold quartic aCoord bCoord
      field_simp [hx, sub_ne_zero.mpr hy.symm]
      ring
    _ = 0 := by rw [quartic_substitution, h, mul_zero]

/-- The inverse change recovers Yang's coordinates from the affine coordinates. -/
theorem recover_Yang_coordinates {x y : K} (hx : x ≠ 0) (hy : y ≠ 1)
    (hs : x ^ 2 + y ^ 2 ≠ 0) :
    let t := 1 - aCoord x y
    x = bCoord x y / (bCoord x y * t + 1 + t ^ 2) ∧ y = t * x := by
  dsimp only
  let t := 1 - aCoord x y
  have ht : t * x = y := by
    unfold t aCoord
    rw [sub_mul, div_mul_cancel₀ _ hx]
    ring
  have hb : bCoord x y * (x * (1 - y)) = x ^ 2 + y ^ 2 := by
    unfold bCoord
    exact div_mul_cancel₀ _ (mul_ne_zero hx (sub_ne_zero.mpr hy.symm))
  have he : x * (bCoord x y * t + 1 + t ^ 2) = bCoord x y := by
    apply mul_right_cancel₀ hx
    linear_combination -hb + (bCoord x y * x + t * x + y) * ht
  have hne : bCoord x y * t + 1 + t ^ 2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact (div_ne_zero hs (mul_ne_zero hx (sub_ne_zero.mpr hy.symm))) he.symm
  exact ⟨(eq_div_iff hne).mpr he, ht.symm⟩

/-- The unique poles of orders four and five make the degrees coprime, so Yang's coordinates
generate the meromorphic function field. -/
theorem coordinates_generate_field {f g : F20curve} (hf : Extends f xCoord) (hg : Extends g yCoord) :
    ℂ⟮f, g⟯ = ⊤ := by
  let : CompactSpace X20 := (Gamma1 20).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have hs {P : X20} (hp : P ≠ infinityCusp) :=
    orders_nonnegative_away_from_infinity (fun τ ↦ ⟨hf τ, hg τ⟩) hp
  have hx : Module.finrank ℂ⟮f⟯ F20curve = 4 :=
    IndependentWork.SinglePole.finrank_of_single_pole (by decide : 0 < 4) (x_order_infty hf)
      (fun _ hp ↦ (hs hp).1)
  have hy : Module.finrank ℂ⟮g⟯ F20curve = 5 :=
    IndependentWork.SinglePole.finrank_of_single_pole (by decide : 0 < 5) (y_order_infty hg)
      (fun _ hp ↦ (hs hp).2)
  let E := ℂ⟮f, g⟯
  have hfE : ℂ⟮f⟯ ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (by simpa using IntermediateField.mem_adjoin_pair_left ℂ f g)
  have hgE : ℂ⟮g⟯ ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (by simpa using IntermediateField.mem_adjoin_pair_right ℂ f g)
  have h₄ := IntermediateField.finrank_dvd_of_le_left hfE
  have h₅ := IntermediateField.finrank_dvd_of_le_left hgE
  rw [hx] at h₄
  rw [hy] at h₅
  have h₁ := Nat.dvd_gcd h₄ h₅
  rw [show Nat.gcd 4 5 = 1 by decide] at h₁
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (Nat.dvd_one.mp h₁)

/-- The affine coordinates of the published plane quartic generate the actual meromorphic
function field of compact analytic X₁(20). -/
theorem exists_plane_quartic_generators :
    ∃ a b : F20curve, quartic a b 1 = 0 ∧ b ≠ 0 ∧ ℂ⟮a, b⟯ = ⊤ := by
  obtain ⟨f, g, hf, hg, h⟩ := exists_quartic_coordinates
  have hf₀ : f ≠ 0 := by
    intro h₀
    have ho := x_order_infty hf
    rw [h₀, AddValuation.map_zero] at ho
    exact (by decide : (⊤ : WithTop ℤ) ≠ -4) ho
  have hg₁ : g ≠ 1 := by
    intro h₁
    have ho := y_order_infty hg
    rw [h₁, AddValuation.map_one] at ho
    norm_num at ho
  have hs : f ^ 2 + g ^ 2 ≠ 0 := by
    intro h₀
    have he : f ^ 2 = -(g ^ 2) := eq_neg_iff_add_eq_zero.mpr h₀
    have ho := congrArg (MeromorphicFunction.order infinityCusp) he
    rw [AddValuation.map_pow, AddValuation.map_neg, AddValuation.map_pow, x_order_infty hf,
      y_order_infty hg] at ho
    exact (by decide : 2 • (-4 : WithTop ℤ) ≠ 2 • (-5 : WithTop ℤ)) ho
  let a := aCoord f g
  let b := bCoord f g
  let t := 1 - a
  let E := ℂ⟮a, b⟯
  have hb₀ : b ≠ 0 := div_ne_zero hs (mul_ne_zero hf₀ (sub_ne_zero.mpr hg₁.symm))
  refine ⟨a, b, affine_quartic hf₀ hg₁ h, hb₀, ?_⟩
  have ha : a ∈ E := IntermediateField.mem_adjoin_pair_left ℂ a b
  have hb : b ∈ E := IntermediateField.mem_adjoin_pair_right ℂ a b
  have ht : t ∈ E := sub_mem E.one_mem ha
  obtain ⟨hex, hey⟩ := recover_Yang_coordinates hf₀ hg₁ hs
  have hfm : f ∈ E := by
    rw [hex]
    exact div_mem hb (add_mem (add_mem (mul_mem hb ht) E.one_mem) (pow_mem ht 2))
  have hgm : g ∈ E := by
    rw [hey]
    exact mul_mem ht hfm
  have hle : ℂ⟮f, g⟯ ≤ E := IntermediateField.adjoin_le_iff.mpr (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hfm
    · exact hgm)
  rw [coordinates_generate_field hf hg] at hle
  exact top_unique hle

end

end Paper60.X20ModelWork.PlaneQuartic
