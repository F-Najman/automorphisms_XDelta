import Paper60.Yang37FibreFricke
import Paper60.Yang37Descent

/-! # The three markings above zero and infinity

The two nontrivial differences use all the possibilities for the second
point above the standard cusp of X₀(37). We use the lower-right entry for
the diamond index.
-/

namespace Paper60.Yang37

open TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open ClaudeWork.DescentModular
open scoped MatrixGroups OnePoint

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Representatives of infinity and zero. -/
def baseMatrix : Side → SL(2, ℤ)
  | .infinity => 1
  | .zero => ModularGroup.S

theorem baseMatrix_boundary (s : Side) :
    sl2zToPSL2R (baseMatrix s) • (∞ : OnePoint ℝ) =
      match s with
      | .infinity => ∞
      | .zero => ((0 : ℝ) : OnePoint ℝ) := by
  cases s with
  | infinity => simp [baseMatrix]
  | zero =>
    rw [baseMatrix, sl2zToPSL2R_apply, Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]
    simp [ModularGroup.coe_S]

def baseCusp (D : Subgroup (ZMod 37)ˣ) (s : Side) : Analytic.Curve (gammaDelta 37 D) :=
  ofCusp ((gammaDelta 37 D).cuspOrbitOfSL2Z (baseMatrix s))

theorem baseCusp_distinct : baseCusp ⊤ .infinity ≠ baseCusp ⊤ .zero := by
  intro h
  obtain ⟨γ, hγ, he⟩ := (Subgroup.cuspOrbitOfSL2Z_eq_iff _ _ _).mp (ofCusp.inj h)
  have h0 := (mem_gammaDelta_entries_iff.mp hγ).1
  have h11 : γ 1 1 = 0 := by
    simpa [baseMatrix, coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S] using he
  have hz : (γ 1 1 : ZMod 37) = 0 := by rw [h11, Int.cast_zero]
  have hd := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 37) γ
  rw [h0, hz, mul_zero, mul_zero, sub_zero] at hd
  exact (by decide : (0 : ZMod 37) ≠ 1) hd

private def liftInfinity (i : I) : Gamma0 37 :=
  ⟨cuspMatrix .infinity i, Gamma0_mem.mpr (by change ((37 : ℤ) : ZMod 37) = 0; decide)⟩

/-- The matrices carrying the standard cusps to the marked representatives. -/
def diamondLift : Side → I → Gamma0 37
  | .infinity, i => liftInfinity i
  | .zero, i => frickeConjGamma0 (liftInfinity i)

theorem diamond_index (s : Side) (i : I) :
    gamma0UnitMap 37 (diamondLift s i) =
      if s = .zero then signedUnit i else (signedUnit i)⁻¹ := by
  cases s <;> apply Units.ext <;> revert i <;> decide +kernel

theorem marked_as_diamond (D : Subgroup (ZMod 37)ˣ) (s : Side) (i : I) :
    marked D s i = ofCusp ((gammaDelta 37 D).cuspOrbitOfSL2Z
      ((diamondLift s i : SL(2, ℤ)) * baseMatrix s)) := by
  apply congrArg ofCusp
  refine (Subgroup.cuspOrbitOfSL2Z_eq_iff _ _ _).mpr ⟨1, Subgroup.one_mem _, ?_⟩
  cases s <;> revert i <;> decide +kernel

/-- The projective matrix inducing the deck action of `diamondLift`. -/
def projectiveDiamondLift (s : Side) (i : I) : Descent.Γ (⊤ : Subgroup (ZMod 37)ˣ) := by
  refine ⟨sl2zToPSL2R (diamondLift s i), Subgroup.mem_map_of_mem _ ?_⟩
  exact mem_gammaDelta_iff.mpr ⟨(diamondLift s i).property, gamma0UnitMap 37 (diamondLift s i),
    Subgroup.mem_top _, rfl⟩

/-- The diamond indexed by `diamond_index` takes the base cusp to the marked point. -/
theorem deck_baseCusp (D : Subgroup (ZMod 37)ˣ) (s : Side) (i : I) :
    Descent.deck D (projectiveDiamondLift s i) (baseCusp D s) = marked D s i := by
  rw [marked_as_diamond, baseCusp]
  change Subgroup.compactifiedQuotientConj _ (ofCusp _) = ofCusp _
  rw [Subgroup.compactifiedQuotientConj_ofCusp]
  unfold Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  rw [map_mul, mul_smul]
  rfl

private theorem marked_eq_baseCusp {D : Subgroup (ZMod 37)ˣ} (s : Side) (i : I)
    (h : gamma0UnitMap 37 (diamondLift s i) ∈ D) :
    marked D s i = baseCusp D s := by
  rw [marked_as_diamond]
  apply congrArg ofCusp
  have hm : (diamondLift s i : SL(2, ℤ)) ∈ gammaDelta 37 D :=
    mem_gammaDelta_iff.mpr ⟨(diamondLift s i).property, _, h, rfl⟩
  refine (Subgroup.cuspOrbitOfSL2Z_eq_iff _ _ _).mpr ⟨_, hm, ?_⟩
  rw [mul_assoc, inv_mul_cancel]
  rfl

theorem marked_first (D : Subgroup (ZMod 37)ˣ) (s : Side) :
    marked D s 0 = baseCusp D s := by
  apply marked_eq_baseCusp
  rw [diamond_index, show signedUnit 0 = 1 by decide, inv_one, ite_self]
  exact D.one_mem

theorem forgetful_downstairs (s : Side) (i : I) :
    Level37.forgetful (downstairs s i) = baseCusp ⊤ s :=
  marked_eq_baseCusp s i (Subgroup.mem_top _)

theorem downstairs_eq_iff_orbit (s : Side) (i j : I) :
    downstairs s i = downstairs s j ↔ orbit (g i) (g j) = true := by
  refine ⟨fun h ↦ ?_, downstairs_eq_of_orbit s i j⟩
  have hm : upstairs s j ∈ ((forget pmOne_le_delta37).finite_fiber (downstairs s i)).toFinset :=
    ((forget pmOne_le_delta37).finite_fiber _).mem_toFinset.mpr ((forget_upstairs s j).trans h.symm)
  rw [marked_fibre, orbitPoints, Finset.mem_map_mk, orbitIndices, Finset.mem_filter] at hm
  exact hm.2

/-- The entire fibre over the standard cusp of X₀(37), at either end. -/
theorem downstairs_fibre (s : Side) (x : Analytic.Curve (gammaDelta 37 delta37)) :
    Level37.forgetful x = baseCusp ⊤ s ↔
      x = downstairs s 0 ∨ x = downstairs s 1 ∨ x = downstairs s 3 := by
  classical
  let F := (Level37.forgetful.finite_fiber (baseCusp ⊤ s)).toFinset
  have hf : F.card = 3 := by
    rw [← Level37.forgetful_card_fiber (baseCusp ⊤ s)]
    change _ = Nat.card ↥(Level37.forgetful ⁻¹' ({baseCusp ⊤ s} : Set (Analytic.Curve Level37.G)))
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (Level37.forgetful.finite_fiber _)]
  have he : ({downstairs s 0, downstairs s 1, downstairs s 3} : Finset _) = F := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
      rw [show F = _ from rfl, Set.Finite.mem_toFinset]
      rcases hy with rfl | rfl | rfl <;> exact forgetful_downstairs s _
    · rw [hf, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, downstairs_eq_iff_orbit]; decide
      · simp only [Finset.mem_insert, Finset.mem_singleton, downstairs_eq_iff_orbit]; decide
  change x ∈ Level37.forgetful ⁻¹' ({baseCusp ⊤ s} : Set (Analytic.Curve Level37.G)) ↔ _
  rw [← (Level37.forgetful.finite_fiber (baseCusp ⊤ s)).mem_toFinset]
  change x ∈ F ↔ _
  rw [← he, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

/-- The three representatives in the fibre are pairwise distinct. -/
theorem downstairs_distinct (s : Side) :
    downstairs s 0 ≠ downstairs s 1 ∧ downstairs s 0 ≠ downstairs s 3 ∧
      downstairs s 1 ≠ downstairs s 3 := by
  simp only [ne_eq, downstairs_eq_iff_orbit]
  decide

open TauCeti.AlgebraicGeometry

/-- Both choices of the second cusp give exactly the two computed marked differences. -/
theorem downstairs_difference (s : Side) (x : Analytic.Curve (gammaDelta 37 delta37))
    (hx : Level37.forgetful x = baseCusp ⊤ s) (h : x ≠ baseCusp delta37 s) :
    ∃ b : Bool, WeilDivisor.ofPoint x - WeilDivisor.ofPoint (baseCusp delta37 s) =
      markedDifference s b := by
  have hbase : downstairs s 0 = baseCusp delta37 s := marked_first delta37 s
  rw [← hbase] at h ⊢
  rcases (downstairs_fibre s x).mp hx with hx | rfl | rfl
  · exact (h hx).elim
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

end
end Paper60.Yang37
