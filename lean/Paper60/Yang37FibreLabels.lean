import Paper60.Yang37
import Paper60.ExceptionalLevels
import Paper60.Exceptional37Work.Cover
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import NormalizerDelta.SanityD

/-! # The two signed families of cusps at level 37

For the representative `x = i + 1` we use `x/37` over infinity and `-1/x` over zero.
In the bottom-row convention of `gamma1CuspLabel`, the respective unit labels are
`x⁻¹` and `x` modulo 37. Thus a matrix in Γ₀ with lower-right entry `w` scales
the Fourier numerator by `w⁻¹`, and the denominator over zero by `w`.
-/

namespace Paper60.Yang37

open TauCeti Subgroup.CompactifiedQuotient
open Matrix.SpecialLinearGroup
open scoped MatrixGroups

set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem pmOne_le_delta37 : NormalizerLean.pmOne 37 ≤ delta37 :=
  Subgroup.zpowers_le.mpr neg_one_mem_delta37

/-- The basis on the two sides of the Fricke involution. -/
inductive Side
  | infinity
  | zero
  deriving DecidableEq

/-- Lift the signed numerator to a unit, with the representative in `1,...,18`. -/
def signedUnit (i : I) : (ZMod 37)ˣ :=
  ⟨g i, (g i : ZMod 37)⁻¹, by revert i; decide +kernel, by revert i; decide +kernel⟩

private def d (i : I) : ℤ := ((signedUnit i)⁻¹ : (ZMod 37)ˣ).val.val

/-- These matrices have first columns `(x,37)` and `(-1,x)`, respectively. -/
def cuspMatrix : Side → I → SL(2, ℤ)
  | .infinity, i =>
    ⟨!![g i, (g i * d i - 1) / 37; 37, d i], by
      rw [Matrix.det_fin_two]
      change g i * d i - (g i * d i - 1) / 37 * 37 = 1
      revert i
      decide +kernel⟩
  | .zero, i => ⟨!![-1, 0; g i, -1], by simp [Matrix.det_fin_two]⟩

/-- The same markings on each intermediate compact curve. -/
noncomputable def marked (D : Subgroup (ZMod 37)ˣ) (side : Side) (i : I) :
    Analytic.Curve (gammaDelta 37 D) :=
  ofCusp ((gammaDelta 37 D).cuspOrbitOfSL2Z (cuspMatrix side i))

noncomputable abbrev upstairs := marked (NormalizerLean.pmOne 37)
noncomputable abbrev downstairs := marked delta37

abbrev Label := Σ g : (37 : ℕ).divisors, (ZMod (37 / g))ˣ × (ZMod g)ˣ

def label : Side → (ZMod 37)ˣ → Label
  | .infinity, u => ⟨⟨37, by decide⟩, 1, u⁻¹⟩
  | .zero, u => ⟨⟨1, by decide⟩, ZMod.unitsMap (by decide : 37 / 1 ∣ 37) u, 1⟩

theorem cusp_label (s : Side) (i : I) :
    gamma1CuspLabel 37 (cuspMatrix s i) = label s (signedUnit i) := by
  cases s with
  | infinity =>
    refine gamma1CuspLabel_eq_mk (g := 37) (by decide) ?_ ?_ ?_
    · change Int.gcd 37 37 = 37; decide
    · revert i; decide +kernel
    · change (d i : ZMod 37) = _
      simp [d]
  | zero =>
    refine gamma1CuspLabel_eq_mk (g := 1) (by decide) ?_ ?_ ?_
    · change Int.gcd (g i) 37 = 1
      revert i
      decide +kernel
    · revert i; decide +kernel
    · exact Subsingleton.elim _ _

open Matrix

private theorem residue_eq_pm {A B : SL(2, ℤ)}
    (h : (gammaDelta 37 (NormalizerLean.pmOne 37)).cuspOrbitOfSL2Z A =
      (gammaDelta 37 (NormalizerLean.pmOne 37)).cuspOrbitOfSL2Z B) :
    let a : ZMod 37 := A 0 0
    let c : ZMod 37 := A 1 0
    let a' : ZMod 37 := B 0 0
    let c' : ZMod 37 := B 1 0
    (c' = c ∨ c' = -c) ∧ (c = 0 → a' = a ∨ a' = -a) := by
  obtain ⟨γ, hγ, M, hc, rfl⟩ :=
    Subgroup.exists_eq_mul_mul_of_cuspOrbitOfSL2Z_eq _ h
  obtain ⟨h0, w, hw, hw'⟩ := mem_gammaDelta_entries_iff.mp hγ
  have hm := M.det_coe
  rw [det_fin_two, hc, mul_zero, sub_zero] at hm
  have hd := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 37) γ
  rw [h0, mul_zero, sub_zero, ← hw'] at hd
  dsimp only
  constructor
  · simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc, Int.cast_add, Int.cast_mul,
       Int.cast_zero, h0, ← hw']
    rcases NormalizerLean.mem_pmOne.mp hw with rfl | rfl <;>
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hm with ⟨he,_⟩ | ⟨he,_⟩ <;> simp [he]
  · intro h
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc, Int.cast_add, Int.cast_mul,
      Int.cast_zero, h]
    rcases NormalizerLean.mem_pmOne.mp hw with rfl | rfl <;> simp [neg_eq_iff_eq_neg] at hd <;>
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hm with ⟨he,_⟩ | ⟨he,_⟩ <;> simp [he, hd]

theorem upstairs_injective (s : Side) : Function.Injective (upstairs s) := by
  intro i j h
  have key := residue_eq_pm (ofCusp.inj h)
  have check : ∀ i j : I, (g j : ZMod 37) = g i ∨ (g j : ZMod 37) = -g i → i = j := by
    decide +kernel
  apply check i j
  cases s with
  | infinity => exact key.2 (by change ((37 : ℤ) : ZMod 37) = 0; decide)
  | zero => exact key.1

def Side.other : Side → Side
  | .infinity => .zero
  | .zero => .infinity

/-- A cusp above zero cannot coincide with one above infinity. -/
theorem upstairs_disjoint (s : Side) (i j : I) : upstairs s i ≠ upstairs s.other j := by
  intro h
  have hc := (residue_eq_pm (ofCusp.inj h)).1
  cases s with
  | infinity =>
    change (g j : ZMod 37) = ((37 : ℤ) : ZMod 37) ∨
      (g j : ZMod 37) = -((37 : ℤ) : ZMod 37) at hc
    exact (by decide +kernel : ∀ j : I, ¬ ((g j : ZMod 37) = ((37 : ℤ) : ZMod 37) ∨
      (g j : ZMod 37) = -((37 : ℤ) : ZMod 37))) j hc
  | zero =>
    exact (by decide +kernel : ∀ i : I, ¬ (((37 : ℤ) : ZMod 37) = g i ∨
      ((37 : ℤ) : ZMod 37) = -g i)) i hc

private def shift (i j : I) : SL(2, ℤ) :=
  ⟨!![1, d j - d i; 0, 1], by simp [det_fin_two]⟩

private def transition (s : Side) (i j : I) : SL(2, ℤ) :=
  cuspMatrix s j * shift i j * (cuspMatrix s i)⁻¹

private theorem transition_entries (s : Side) (i j : I) :
    ((transition s i j) 1 0 : ZMod 37) = 0 ∧
    ((transition s i j) 1 1 : ZMod 37) =
      (if s = .zero then (signedUnit j / signedUnit i : (ZMod 37)ˣ)
       else (signedUnit i / signedUnit j : (ZMod 37)ˣ)) := by
  cases s <;> simp [transition, shift, cuspMatrix, coe_mul] <;>
    revert i j <;> decide +kernel

theorem downstairs_eq_of_orbit (s : Side) (i j : I) (h : orbit (g i) (g j)) :
    downstairs s i = downstairs s j := by
  have check : ∀ i j : I, orbit (g i) (g j) →
      ∃ r : Fin 12, signedUnit j / signedUnit i = unitEight37 ^ r.val := by
    decide +kernel
  obtain ⟨r, hr⟩ := check i j h
  have hmem : signedUnit j / signedUnit i ∈ delta37 :=
    hr.symm ▸ delta37.pow_mem (Subgroup.mem_zpowers unitEight37) r.val
  obtain ⟨h0, hd⟩ := transition_entries s i j
  have hγ : transition s i j ∈ gammaDelta 37 delta37 := by
    refine mem_gammaDelta_entries_iff.mpr ⟨h0, _, ?_, hd.symm⟩
    split
    · exact hmem
    · simpa only [inv_div] using delta37.inv_mem hmem
  apply congrArg ofCusp
  symm
  refine (Subgroup.cuspOrbitOfSL2Z_eq_iff _ _ _).mpr ⟨_, hγ, ?_⟩
  rw [show (cuspMatrix s j)⁻¹ * transition s i j * cuspMatrix s i = shift i j from by
    unfold transition
    group]
  rfl

end Paper60.Yang37
