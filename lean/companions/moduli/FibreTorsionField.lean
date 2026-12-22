import FibreReduction

/-!
# The torsion field of the generic curve and a place over `j = a`

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue items F5/F6 of
`queue/HANDOFF.md`.

`fieldM M = ℚbar(X)(E[M]) ⊆ Ω` is generated over `ℚbar(X)` by the coordinates of the `M`-torsion
points of the generic curve `E = ofJ X`. It is finite and Galois over `ℚbar(X)`, hence over
`ℚbar⟮t⟯` with `t = X` (`tM_finiteDimensional_isGalois`). For each `a ∈ ℚbar` it has a place
`W₀` with `ord_{W₀}(t - a) > 0` (`exists_place_over`), which is rational.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace Paper60.Descent

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

variable (M : ℕ) [NeZero M]

open scoped Classical in
/-- The coordinates of the `M`-torsion points of the generic curve over `Ω`. -/
def torsCoords : Set Ogen :=
  {z | ∃ (x y : Ogen) (h : (genericCurve.baseChange Ogen).toAffine.Nonsingular x y),
    M • (Point.some x y h : (genericCurve.baseChange Ogen).toAffine.Point) = 0 ∧
      (z = x ∨ z = y)}

instance : CharZero Ogen := charZero_of_injective_algebraMap (algebraMap ℚbar Ogen).injective

open scoped Classical in
theorem torsCoords_finite : (torsCoords M).Finite := by
  have hM : ((M : ℕ) : Ogen) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hcard := WeierstrassCurve.card_torsion_of_isAlgClosed (K := Ogen) genericCurve hM
  have hfin : ((Submodule.torsionBy ℤ (genericCurve.baseChange Ogen).toAffine.Point (M : ℤ)) :
      Set (genericCurve.baseChange Ogen).toAffine.Point).Finite := by
    have : Finite (Submodule.torsionBy ℤ (genericCurve.baseChange Ogen).toAffine.Point (M : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (NeZero.ne M))
    exact Set.toFinite _
  let xc : (genericCurve.baseChange Ogen).toAffine.Point → Ogen := fun Q => match Q with
    | WeierstrassCurve.Affine.Point.zero => 0
    | WeierstrassCurve.Affine.Point.some x _ _ => x
  let yc : (genericCurve.baseChange Ogen).toAffine.Point → Ogen := fun Q => match Q with
    | WeierstrassCurve.Affine.Point.zero => 0
    | WeierstrassCurve.Affine.Point.some _ y _ => y
  refine ((hfin.image xc).union (hfin.image yc)).subset ?_
  rintro z ⟨x, y, h, hQ, hz | hz⟩ <;> subst hz
  · refine Or.inl ⟨Point.some z y h, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_torsionBy_iff, natCast_zsmul]
    exact hQ
  · refine Or.inr ⟨Point.some x z h, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_torsionBy_iff, natCast_zsmul]
    exact hQ

/-- `ℚbar(X)(E[M])` inside `Ω`. -/
def fieldM : IntermediateField Kgen Ogen := IntermediateField.adjoin Kgen (torsCoords M)

instance fieldM_finiteDimensional : FiniteDimensional Kgen (fieldM M) := by
  haveI : Finite (torsCoords M) := (torsCoords_finite M).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := Kgen) x).isIntegral

open scoped Classical in
theorem fieldM_normal : Normal Kgen (fieldM M) := by
  rw [IntermediateField.normal_iff_forall_map_le]
  intro σ
  rw [fieldM, IntermediateField.adjoin_map]
  apply IntermediateField.adjoin.mono
  rintro _ ⟨z, ⟨x, y, h, hQ, hz⟩, rfl⟩
  let σ' : Ogen →ₐ[BaseJ] Ogen := σ.restrictScalars BaseJ
  obtain ⟨h', hh'⟩ : ∃ h', Point.map σ' (Point.some x y h) = Point.some (σ' x) (σ' y) h' :=
    ⟨_, Point.map_some σ' h⟩
  refine ⟨σ' x, σ' y, h', ?_, ?_⟩
  · rw [← hh', ← map_nsmul, hQ, map_zero]
  · rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

instance fieldM_isGalois : IsGalois Kgen (fieldM M) := by
  haveI := fieldM_normal M
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The field `ℚbar(X)(E[M])` as a type. -/
abbrev MF : Type := ↥(fieldM M)

/-- `t = X ∈ ℚbar(X)(E[M])`. -/
def tM : MF M := algebraMap Kgen (MF M) RatFunc.X

/-- `ℚbar(X) → ℚbar(X)(E[M])` as a `ℚbar`-algebra map. -/
def φK : Kgen →ₐ[ℚbar] MF M := IsScalarTower.toAlgHom ℚbar Kgen (MF M)

theorem adjoin_tM_eq : IntermediateField.adjoin ℚbar {tM M} = (φK M).fieldRange := by
  have h := RatFunc.adjoin_X (K := ℚbar)
  rw [AlgHom.fieldRange_eq_map, ← h, IntermediateField.adjoin_map, Set.image_singleton]
  rfl

/-- `ℚbar(X)(E[M])` is finite and Galois over `ℚbar⟮t⟯`. -/
theorem tM_finiteDimensional_isGalois :
    FiniteDimensional (IntermediateField.adjoin ℚbar {tM M}) (MF M) ∧
      IsGalois (IntermediateField.adjoin ℚbar {tM M}) (MF M) := by
  rw [adjoin_tM_eq]
  let e : Kgen ≃ₐ[ℚbar] (φK M).fieldRange := AlgEquiv.ofInjectiveField (φK M)
  have hcomp : (algebraMap (φK M).fieldRange (MF M)).comp (e.toRingEquiv : Kgen →+* _) =
      (RingEquiv.refl (MF M) : MF M →+* MF M).comp (algebraMap Kgen (MF M)) := by
    ext r
    rfl
  exact ⟨Module.Finite.of_equiv_equiv e.toRingEquiv (RingEquiv.refl _) hcomp,
    IsGalois.of_equiv_equiv hcomp⟩

theorem φK_isIntegral : (φK M).toRingHom.IsIntegral := fun x =>
  (Algebra.IsIntegral.isIntegral (R := Kgen) x)

theorem algebraAlong_φK : algebraAlong (φK M) = (inferInstance : Algebra Kgen (MF M)) :=
  Algebra.algebra_ext _ _ fun _ => rfl

/-- **A place over `j = a`**: a place `W₀` of `ℚbar(X)(E[M])` with `ord_{W₀}(t - a) > 0`. -/
theorem exists_place_over (a : ℚbar) :
    ∃ W₀ : Place ℚbar (MF M), 0 < W₀.ord (tM M - algebraMap ℚbar (MF M) a) := by
  classical
  have hφ := φK_isIntegral M
  have hfin : FiniteAlong ℚbar (φK M) := by
    unfold FiniteAlong
    rw [algebraAlong_φK]
    infer_instance
  have hsep : SeparableAlong ℚbar (φK M) := by
    unfold SeparableAlong
    rw [algebraAlong_φK]
    infer_instance
  obtain ⟨W₀, hW₀⟩ := Place.restrictAlong_surjective (φK M) hφ hfin hsep
    (RationalFunctionField.placeOfPoint ℚbar a)
  refine ⟨W₀, ?_⟩
  have he := Place.ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint
    (φK M) hφ W₀ a hW₀
  have hpos : 0 < Place.ramificationIndexAlong (φK M) W₀ := by
    letI := algebraAlong (φK M)
    haveI := isIntegral_along (φK M) hφ
    exact Place.ramificationIndex_pos (F := Kgen) W₀
  show 0 < W₀.ord ((φK M) RatFunc.X - algebraMap ℚbar (MF M) a)
  rw [← he]
  exact_mod_cast hpos

theorem place_isRational (W₀ : Place ℚbar (MF M)) : W₀.IsRational :=
  Place.isRational_of_isAlgClosed W₀

end Paper60.Descent

#print axioms Paper60.Descent.tM_finiteDimensional_isGalois
#print axioms Paper60.Descent.exists_place_over
#print axioms Paper60.Descent.place_isRational
