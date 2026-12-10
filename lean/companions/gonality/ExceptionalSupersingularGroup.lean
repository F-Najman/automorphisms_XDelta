import ExceptionalCusps
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The finite general-linear level group for the conductor-five quotient. -/

open Matrix
open scoped MatrixGroups

namespace Paper60.ExceptionalSupersingular

noncomputable section

open ExceptionalCusps

abbrev R := ZMod 630
abbrev Mat (S : Type*) := Matrix (Fin 2) (Fin 2) S
abbrev GL2 := GL (Fin 2) R

private def LevelCondition (A : Mat R) : Prop :=
  A 1 0 = 0 ∧ reductionFive (A 1 1) ^ 2 = 1

/-- Upper triangular matrices with lower-right diagonal in the squares mod 5. -/
def levelGroup : Subgroup GL2 where
  carrier := {A | LevelCondition A.val}
  one_mem' := by
    change LevelCondition (1 : Mat R)
    simp [LevelCondition]
  mul_mem' {A B} hA hB := by
    change LevelCondition A.val at hA
    change LevelCondition B.val at hB
    change LevelCondition (A.val * B.val)
    simp only [LevelCondition, Matrix.mul_apply, Fin.sum_univ_two] at *
    simp [hA.1, hB.1, map_mul, mul_pow, hA.2, hB.2]
  inv_mem' {A} hA := by
    change LevelCondition A.val at hA
    change LevelCondition A.inv
    have hu : IsUnit (A.val 0 0) := by
      have h := (GeneralLinearGroup.det A).isUnit
      change IsUnit A.val.det at h
      rw [Matrix.det_fin_two, hA.1, mul_zero, sub_zero] at h
      exact isUnit_of_mul_isUnit_left h
    have e10 := congrArg (fun M : Mat R => M 1 0) A.inv_mul
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue] at e10
    have hi : A.inv 1 0 = 0 := by
      apply hu.mul_right_cancel
      simpa [hA.1] using e10
    have e11 := congrArg (fun M : Mat R => M 1 1) A.inv_mul
    have hj : A.inv 1 1 * A.val 1 1 = 1 := by
      change (A.inv * A.val) 1 1 = _ at e11
      rw [Matrix.mul_apply, Fin.sum_univ_two, hi, zero_mul, zero_add] at e11
      simpa using e11
    have hk := congrArg (fun x => reductionFive x ^ 2) hj
    rw [map_mul, mul_pow, hA.2, mul_one, map_one, one_pow] at hk
    exact ⟨hi, hk⟩

theorem neg_one_mem : (-1 : GL2) ∈ levelGroup := by
  change LevelCondition (-(1 : Mat R))
  simp [LevelCondition]

theorem scalar_mem (u : Rˣ) (hu : reductionFive (u : R) ^ 2 = 1) :
    GeneralLinearGroup.scalar (Fin 2) u ∈ levelGroup := by
  change LevelCondition (Matrix.scalar (Fin 2) (u : R))
  simpa [LevelCondition, Matrix.scalar, Matrix.diagonal_apply] using hu

theorem full_determinant : levelGroup.map GeneralLinearGroup.det = ⊤ := by
  apply eq_top_iff.mpr
  intro u _
  let M : Mat R := Matrix.diagonal ![(u : R), 1]
  have hM : M.det = (u : R) := by
    simp [M, Matrix.det_diagonal, Fin.prod_univ_two]
  let A : GL2 := GeneralLinearGroup.mk'' M (hM.symm ▸ u.isUnit)
  have hA : A.val = M := rfl
  refine ⟨A, ?_, ?_⟩
  · change LevelCondition A.val
    rw [hA]
    simp [LevelCondition, M]
  · apply Units.ext
    change A.val.det = _
    rw [hA, hM]

private abbrev AllMatrices (S : Type*) [CommRing S] :=
  {A : Mat S // IsUnit A.det}

private abbrev LocalMatrices (S : Type*) [CommRing S] (P : Mat S → Prop) :=
  {A : Mat S // IsUnit A.det ∧ P A}

private def matrixCRT (A : Mat R) : Mat (ZMod 2) × Mat (ZMod 9) × Mat (ZMod 5) × Mat (ZMod 7) :=
  (fun i j => (crt (A i j)).1, fun i j => (crt (A i j)).2.1,
    fun i j => (crt (A i j)).2.2.1, fun i j => (crt (A i j)).2.2.2)

private def matrixUnCRT
    (A : Mat (ZMod 2) × Mat (ZMod 9) × Mat (ZMod 5) × Mat (ZMod 7)) : Mat R :=
  fun i j => crt.symm (A.1 i j, A.2.1 i j, A.2.2.1 i j, A.2.2.2 i j)

private def matrixCRTEquiv : Mat R ≃ Mat (ZMod 2) × Mat (ZMod 9) × Mat (ZMod 5) × Mat (ZMod 7) where
  toFun := matrixCRT
  invFun := matrixUnCRT
  left_inv A := by
    ext i j
    exact crt.symm_apply_apply _
  right_inv A := by
    apply Prod.ext _ (Prod.ext _ (Prod.ext _ _)) <;> ext i j
    · exact congrArg Prod.fst (crt.apply_symm_apply _)
    · exact congrArg (fun x => x.2.1) (crt.apply_symm_apply _)
    · exact congrArg (fun x => x.2.2.1) (crt.apply_symm_apply _)
    · exact congrArg (fun x => x.2.2.2) (crt.apply_symm_apply _)

private theorem det_crt (A : Mat R) :
    crt A.det = ((matrixCRT A).1.det, (matrixCRT A).2.1.det,
      (matrixCRT A).2.2.1.det, (matrixCRT A).2.2.2.det) := by
  simp only [Matrix.det_fin_two, map_sub, map_mul]
  rfl

private theorem unit_det_crt (A : Mat R) :
    IsUnit A.det ↔ IsUnit (matrixCRT A).1.det ∧ IsUnit (matrixCRT A).2.1.det ∧
      IsUnit (matrixCRT A).2.2.1.det ∧ IsUnit (matrixCRT A).2.2.2.det := by
  have h : IsUnit A.det ↔ IsUnit (crt A.det) := by
    constructor
    · exact fun hz => hz.map crt.toMonoidHom
    · intro hz
      have hw := hz.map crt.symm.toMonoidHom
      change IsUnit (crt.symm (crt A.det)) at hw
      rwa [RingEquiv.symm_apply_apply] at hw
  rw [h, det_crt]
  simp only [Prod.isUnit_iff]

private theorem level_crt (A : Mat R) :
    LevelCondition A ↔ (matrixCRT A).1 1 0 = 0 ∧ (matrixCRT A).2.1 1 0 = 0 ∧
        ((matrixCRT A).2.2.1 1 0 = 0 ∧ (matrixCRT A).2.2.1 1 1 ^ 2 = 1) ∧
        (matrixCRT A).2.2.2 1 0 = 0 := by
  have h : A 1 0 = 0 ↔ crt (A 1 0) = 0 := by rw [← map_zero crt, crt.injective.eq_iff]
  unfold LevelCondition
  rw [h]
  simp only [Prod.ext_iff]
  change ((crt (A 1 0)).1 = 0 ∧ (crt (A 1 0)).2.1 = 0 ∧
      (crt (A 1 0)).2.2.1 = 0 ∧ (crt (A 1 0)).2.2.2 = 0) ∧ _ ↔ _
  tauto

private def glEquiv [CommRing S] : GL (Fin 2) S ≃ AllMatrices S where
  toFun A := ⟨A.val, (GeneralLinearGroup.det A).isUnit⟩
  invFun A := GeneralLinearGroup.mk'' A.val A.property
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

private def multiSubtypeEquiv {A B C D : Type*}
    (P : A → Prop) (Q : B → Prop) (U : C → Prop) (V : D → Prop) :
    {x : A × B × C × D // P x.1 ∧ Q x.2.1 ∧ U x.2.2.1 ∧ V x.2.2.2} ≃
      Subtype P × Subtype Q × Subtype U × Subtype V where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2.1, x.property.2.1⟩,
    ⟨x.val.2.2.1, x.property.2.2.1⟩, ⟨x.val.2.2.2, x.property.2.2.2⟩)
  invFun x := ⟨(x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val),
    x.1.property,x.2.1.property,x.2.2.1.property,x.2.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def glCRTEq :
    GL2 ≃ AllMatrices (ZMod 2) × AllMatrices (ZMod 9) × AllMatrices (ZMod 5) × AllMatrices (ZMod 7) :=
  glEquiv.trans <| (matrixCRTEquiv.subtypeEquiv unit_det_crt).trans <| multiSubtypeEquiv _ _ _ _

private def upper {S : Type*} [Zero S] (A : Mat S) : Prop := A 1 0 = 0
private def upperFive (A : Mat (ZMod 5)) : Prop := upper A ∧ A 1 1 ^ 2 = 1

private def levelEquiv : levelGroup ≃ {A : Mat R // IsUnit A.det ∧ LevelCondition A} where
  toFun A := ⟨A.val.val, (GeneralLinearGroup.det A.val).isUnit, A.property⟩
  invFun A := ⟨GeneralLinearGroup.mk'' A.val A.property.1, by
    change LevelCondition (GeneralLinearGroup.mk'' A.val A.property.1).val
    exact A.property.2⟩
  left_inv A := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext rfl

private def levelCRTEq :
    levelGroup ≃ LocalMatrices (ZMod 2) upper × LocalMatrices (ZMod 9) upper ×
      LocalMatrices (ZMod 5) upperFive × LocalMatrices (ZMod 7) upper :=
  levelEquiv.trans <| (matrixCRTEquiv.subtypeEquiv (fun A => by
    simp only [matrixCRTEquiv, Equiv.coe_fn_mk, unit_det_crt, level_crt, upper, upperFive]
    tauto)).trans <| multiSubtypeEquiv _ _ _ _

private instance decUnit {n : ℕ} [NeZero n] (a : ZMod n) : Decidable (IsUnit a) :=
  decidable_of_iff (∃ b : ZMod n, a * b = 1) isUnit_iff_exists_inv.symm

private instance {n : ℕ} [NeZero n] (A : Mat (ZMod n)) : Decidable (upper A) :=
  inferInstanceAs (Decidable (A 1 0 = 0))

private instance (A : Mat (ZMod 5)) : Decidable (upperFive A) :=
  inferInstanceAs (Decidable (upper A ∧ A 1 1 ^ 2 = 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem local_counts :
    (Fintype.card (AllMatrices (ZMod 2)), Fintype.card (AllMatrices (ZMod 9)),
    Fintype.card (AllMatrices (ZMod 5)), Fintype.card (AllMatrices (ZMod 7))) =
    (6, 3888, 480, 2016) ∧
    (Fintype.card (LocalMatrices (ZMod 2) upper), Fintype.card (LocalMatrices (ZMod 9) upper),
    Fintype.card (LocalMatrices (ZMod 5) upperFive), Fintype.card (LocalMatrices (ZMod 7) upper)) =
    (2, 324, 40, 252) := by
  decide +kernel

theorem index_levelGroup : levelGroup.index = 3456 := by
  have hg := Nat.card_congr glCRTEq
  have hh := Nat.card_congr levelCRTEq
  have hgLocal := local_counts.1
  have hhLocal := local_counts.2
  simp only [Prod.mk.injEq] at hgLocal hhLocal
  obtain ⟨hg1,hg2,hg3,hg4⟩ := hgLocal
  obtain ⟨hh1,hh2,hh3,hh4⟩ := hhLocal
  simp only [Nat.card_prod] at hg hh
  simp only [Nat.card_eq_fintype_card, hg1, hg2, hg3, hg4] at hg
  simp only [Nat.card_eq_fintype_card, hh1, hh2, hh3, hh4] at hh
  have h := levelGroup.card_mul_index
  simp only [Nat.card_eq_fintype_card, hg, hh] at h
  omega

#print axioms index_levelGroup
#print axioms full_determinant
#print axioms neg_one_mem
#print axioms scalar_mem

end
end Paper60.ExceptionalSupersingular
