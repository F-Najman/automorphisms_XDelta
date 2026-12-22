import FibreExcept

/-!
# The torsion field with an extra radical

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026), queue items E3/E4/R4 of
`queue/HANDOFF.md`.

`fieldMR M p = ℚbar(X)(E[M], roots of p) ⊆ Ω` for a nonzero polynomial `p` over `ℚbar(X)`. It is
finite and Galois over `ℚbar(X)`, hence over `ℚbar⟮t⟯`, contains `fieldM M`, and has a rational
place over every `j₀ ∈ ℚbar`. Used with `p = T⁴ - (X - 1728)` and `p = T⁶ - X`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace Paper60.Descent

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Kgen" => RatFunc ℚbar
local notation "Ogen" => AlgebraicClosure Kgen

variable (M : ℕ) [NeZero M] (p : Polynomial Kgen)

/-- `ℚbar(X)(E[M], roots of p)` inside `Ω`. -/
def fieldMR : IntermediateField Kgen Ogen :=
  IntermediateField.adjoin Kgen (torsCoords M ∪ p.rootSet Ogen)

instance fieldMR_finiteDimensional : FiniteDimensional Kgen (fieldMR M p) := by
  haveI : Finite ↥(torsCoords M ∪ p.rootSet Ogen) :=
    ((torsCoords_finite M).union (p.rootSet_finite Ogen)).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := Kgen) x).isIntegral

open scoped Classical in
theorem fieldMR_normal : Normal Kgen (fieldMR M p) := by
  rw [IntermediateField.normal_iff_forall_map_le]
  intro σ
  rw [fieldMR, IntermediateField.adjoin_map]
  apply IntermediateField.adjoin.mono
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with ⟨x, y, h, hQ, hz⟩ | hz
  · left
    let σ' : Ogen →ₐ[BaseJ] Ogen := σ.restrictScalars BaseJ
    obtain ⟨h', hh'⟩ : ∃ h', Point.map σ' (Point.some x y h) = Point.some (σ' x) (σ' y) h' :=
      ⟨_, Point.map_some σ' h⟩
    refine ⟨σ' x, σ' y, h', ?_, ?_⟩
    · rw [← hh', ← map_nsmul, hQ, map_zero]
    · rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · right
    rw [Polynomial.mem_rootSet] at hz ⊢
    exact ⟨hz.1, by rw [Polynomial.aeval_algHom_apply, hz.2, map_zero]⟩

instance fieldMR_isGalois : IsGalois Kgen (fieldMR M p) := by
  haveI := fieldMR_normal M p
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

theorem fieldM_le_fieldMR : fieldM M ≤ fieldMR M p :=
  IntermediateField.adjoin.mono _ _ _ Set.subset_union_left

theorem rootSet_subset_fieldMR {z : Ogen} (hz : z ∈ p.rootSet Ogen) : z ∈ fieldMR M p :=
  IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ hz)

/-- The field as a type. -/
abbrev MR : Type := ↥(fieldMR M p)

/-- `t = X`. -/
def tR : MR M p := algebraMap Kgen (MR M p) RatFunc.X

def φKR : Kgen →ₐ[ℚbar] MR M p := IsScalarTower.toAlgHom ℚbar Kgen (MR M p)

theorem adjoin_tR_eq : IntermediateField.adjoin ℚbar {tR M p} = (φKR M p).fieldRange := by
  have h := RatFunc.adjoin_X (K := ℚbar)
  rw [AlgHom.fieldRange_eq_map, ← h, IntermediateField.adjoin_map, Set.image_singleton]
  rfl

theorem tR_finiteDimensional_isGalois :
    FiniteDimensional (IntermediateField.adjoin ℚbar {tR M p}) (MR M p) ∧
      IsGalois (IntermediateField.adjoin ℚbar {tR M p}) (MR M p) := by
  rw [adjoin_tR_eq]
  let e : Kgen ≃ₐ[ℚbar] (φKR M p).fieldRange := AlgEquiv.ofInjectiveField (φKR M p)
  have hcomp : (algebraMap (φKR M p).fieldRange (MR M p)).comp (e.toRingEquiv : Kgen →+* _) =
      (RingEquiv.refl (MR M p) : MR M p →+* MR M p).comp (algebraMap Kgen (MR M p)) := by
    ext r
    rfl
  exact ⟨Module.Finite.of_equiv_equiv e.toRingEquiv (RingEquiv.refl _) hcomp,
    IsGalois.of_equiv_equiv hcomp⟩

theorem φKR_isIntegral : (φKR M p).toRingHom.IsIntegral := fun x =>
  (Algebra.IsIntegral.isIntegral (R := Kgen) x)

theorem algebraAlong_φKR : algebraAlong (φKR M p) = (inferInstance : Algebra Kgen (MR M p)) :=
  Algebra.algebra_ext _ _ fun _ => rfl

theorem exists_place_overR (a : ℚbar) :
    ∃ W₀ : Place ℚbar (MR M p), 0 < W₀.ord (tR M p - algebraMap ℚbar (MR M p) a) := by
  classical
  have hφ := φKR_isIntegral M p
  have hfin : FiniteAlong ℚbar (φKR M p) := by
    unfold FiniteAlong
    rw [algebraAlong_φKR]
    infer_instance
  have hsep : SeparableAlong ℚbar (φKR M p) := by
    unfold SeparableAlong
    rw [algebraAlong_φKR]
    infer_instance
  obtain ⟨W₀, hW₀⟩ := Place.restrictAlong_surjective (φKR M p) hφ hfin hsep
    (RationalFunctionField.placeOfPoint ℚbar a)
  refine ⟨W₀, ?_⟩
  have he := Place.ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint
    (φKR M p) hφ W₀ a hW₀
  have hpos : 0 < Place.ramificationIndexAlong (φKR M p) W₀ := by
    letI := algebraAlong (φKR M p)
    haveI := isIntegral_along (φKR M p) hφ
    exact Place.ramificationIndex_pos (F := Kgen) W₀
  show 0 < W₀.ord ((φKR M p) RatFunc.X - algebraMap ℚbar (MR M p) a)
  rw [← he]
  exact_mod_cast hpos

theorem placeR_isRational (W₀ : Place ℚbar (MR M p)) : W₀.IsRational :=
  Place.isRational_of_isAlgClosed W₀

/-- The inclusion `ℚbar(X)(E[M]) → ℚbar(X)(E[M], roots of p)` over `ℚbar`. -/
def inclMR : MF M →ₐ[ℚbar] MR M p :=
  ((IntermediateField.inclusion (fieldM_le_fieldMR M p)).restrictScalars ℚbar)

theorem inclMR_tM : inclMR M p (tM M) = tR M p := rfl

end Paper60.Descent

#print axioms Paper60.Descent.tR_finiteDimensional_isGalois
#print axioms Paper60.Descent.exists_place_overR
