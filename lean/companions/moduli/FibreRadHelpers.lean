import FibreE1728

/-!
# Embeddings into the radical torsion field

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue items E3/E4.

Helpers for `L = ℚbar(X)(E[M], roots of p)`: preimages of generic torsion points, embeddings
of `F_H` into `L`, their integrality, and uniqueness of embeddings from their values on `j` and the
coefficients `c_n` (`algHom_eq_of_coeff`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace Paper60.Descent

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)
  (p : Polynomial Kgen)

def inclBR : MR M p →ₐ[BaseJ] Ogen := (fieldMR M p).val.restrictScalars BaseJ

def inclQR : MR M p →ₐ[ℚbar] Ogen := (fieldMR M p).val.restrictScalars ℚbar

open scoped Classical in
theorem exists_preimage_MR (P : (genericCurve.baseChange Ogen).toAffine.Point) (hP : M • P = 0) :
    ∃ P' : (genericCurve.baseChange (MR M p)).toAffine.Point, Point.map (inclBR M p) P' = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hx : x ∈ fieldMR M p :=
      IntermediateField.subset_adjoin _ _ (Set.mem_union_left _ ⟨x, y, h, hP, Or.inl rfl⟩)
    have hy : y ∈ fieldMR M p :=
      IntermediateField.subset_adjoin _ _ (Set.mem_union_left _ ⟨x, y, h, hP, Or.inr rfl⟩)
    have h' : (genericCurve.baseChange (MR M p)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
      (genericCurve.toAffine.baseChange_nonsingular (inclBR M p).injective (⟨x, hx⟩ : MR M p)
        ⟨y, hy⟩).mp h
    exact ⟨Point.some _ _ h', rfl⟩

def mkψR (φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ogen) (h : ∀ f, φ f ∈ fieldMR M p) :
    xHFunctionFieldBar M H →ₐ[ℚbar] MR M p where
  toFun f := ⟨φ f, h f⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ x y)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ x y)
  commutes' r := Subtype.ext (by
    show φ (algebraMap ℚbar _ r) = algebraMap ℚbar Ogen r
    rw [AlgHom.commutes])

theorem inclQR_comp_mkψR (φ : xHFunctionFieldBar M H →ₐ[ℚbar] Ogen) (h : ∀ f, φ f ∈ fieldMR M p) :
    (inclQR M p).comp (mkψR M H p φ h) = φ := AlgHom.ext fun _ => rfl

theorem embedding_isIntegralR (ψ : xHFunctionFieldBar M H →ₐ[ℚbar] MR M p)
    (hψ : ψ (jBar M H) = tR M p) : ψ.toRingHom.IsIntegral := by
  classical
  obtain ⟨hfin, -⟩ := tR_finiteDimensional_isGalois M p
  intro m
  letI : Algebra (xHFunctionFieldBar M H) (MR M p) := ψ.toRingHom.toAlgebra
  set Kt := IntermediateField.adjoin ℚbar ({tR M p} : Set (MR M p)) with hKt
  have hKR : Kt ≤ ψ.fieldRange := by
    rw [hKt, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨jBar M H, hψ⟩
  have hs : IsIntegral Kt m := Algebra.IsIntegral.isIntegral m
  have hp0 : minpoly Kt m ≠ 0 := minpoly.ne_zero hs
  have hlift : (minpoly Kt m).map (algebraMap Kt (MR M p)) ∈
      Polynomial.lifts (algebraMap (xHFunctionFieldBar M H) (MR M p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨b, hb⟩ := AlgHom.mem_fieldRange.1 (hKR ((minpoly Kt m).coeff n).2)
    exact ⟨b, hb⟩
  obtain ⟨q, hq⟩ := Polynomial.mem_lifts _ |>.1 hlift
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact hp0 ((Polynomial.map_eq_zero_iff (algebraMap Kt (MR M p)).injective).1 hq.symm)
  refine IsAlgebraic.isIntegral ⟨q, hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, ← Polynomial.eval₂_eq_eval_map,
    ← Polynomial.aeval_def, minpoly.aeval]

/-- Embeddings of `F_H` agreeing on `j` and the `c_n` coincide. -/
theorem algHom_eq_of_coeff {Ω' : Type*} [Field Ω'] [Algebra ℚbar Ω'] (hM2 : 2 ≤ M)
    (ψ ψ' : xHFunctionFieldBar M H →ₐ[ℚbar] Ω') (hj : ψ (jBar M H) = ψ' (jBar M H))
    (hc : ∀ n, ψ (orbitCoeff M H κ hM2 n) = ψ' (orbitCoeff M H κ hM2 n)) : ψ = ψ' := by
  obtain ⟨-, -, -, hgen⟩ := orbitCoeff_spec M H κ hM2
  let E : IntermediateField ℚbar (xHFunctionFieldBar M H) :=
    { carrier := {y | ψ y = ψ' y}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_mul] at *; rw [ha, hb]
      one_mem' := by simp only [Set.mem_setOf_eq, map_one]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *; rw [ha, hb]
      zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]
      algebraMap_mem' := fun r => by simp only [Set.mem_setOf_eq, AlgHom.commutes]
      inv_mem' := fun a ha => by
        simp only [Set.mem_setOf_eq, map_inv₀] at *; rw [ha] }
  have hle : IntermediateField.adjoin ℚbar
      (insert (jBar M H) (Set.range (orbitCoeff M H κ hM2))) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact hj
    · exact hc n
  rw [hgen] at hle
  exact AlgHom.ext fun y => hle (IntermediateField.mem_top (x := y))

section MarkingUnit

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq)

variable {A : Type*} [AddCommGroup A] {M' : ℕ} [NeZero M'] (H' : Subgroup (ZMod M')ˣ)

theorem addOrderOf_unit_nsmul {P : A} (hP : addOrderOf P = M') (d : (ZMod M')ˣ) :
    addOrderOf ((d : ZMod M').val • P) = M' := by
  rw [Nat.Coprime.addOrderOf_nsmul (by rw [hP]; exact (ZMod.val_coe_unit_coprime d).symm), hP]

/-- The unit relabelling `±H·Q ↦ ±H·(d Q)` of markings. -/
def markingUnit (d : (ZMod M')ˣ) (s : XH A M' H') : XH A M' H' :=
  ⟨orb H' ((d : ZMod M').val • s.2.choose), (d : ZMod M').val • s.2.choose,
    addOrderOf_unit_nsmul s.2.choose_spec.1 d, rfl⟩

theorem markingUnit_mk (d : (ZMod M')ˣ) {Q : A} (hQ : addOrderOf Q = M') :
    markingUnit H' d (⟨orb H' Q, Q, hQ, rfl⟩ : XH A M' H') =
      ⟨orb H' ((d : ZMod M').val • Q), (d : ZMod M').val • Q, addOrderOf_unit_nsmul hQ d, rfl⟩ := by
  apply Subtype.ext
  show orb H' ((d : ZMod M').val • (⟨orb H' Q, Q, hQ, rfl⟩ : XH A M' H').2.choose) =
    orb H' ((d : ZMod M').val • Q)
  obtain ⟨hQ₀, hsQ₀⟩ := (⟨orb H' Q, Q, hQ, rfl⟩ : XH A M' H').2.choose_spec
  set Q₀ := (⟨orb H' Q, Q, hQ, rfl⟩ : XH A M' H').2.choose
  have hmem : Q₀ ∈ orb H' Q := by
    rw [show orb H' Q = (⟨orb H' Q, Q, hQ, rfl⟩ : XH A M' H').1 from rfl, hsQ₀]
    exact mem_orb_self H' (nsmul_of_addOrderOf_eq hQ₀)
  obtain ⟨u, hu, hQu⟩ := hmem
  apply orb_eq_of_mem H' (nsmul_of_addOrderOf_eq (addOrderOf_unit_nsmul hQ d))
  refine ⟨u, hu, ?_⟩
  rw [hQu, smul_comm]

end MarkingUnit


end Paper60.Descent

#print axioms Paper60.Descent.embedding_isIntegralR
#print axioms Paper60.Descent.algHom_eq_of_coeff
#print axioms Paper60.Descent.markingUnit_mk
