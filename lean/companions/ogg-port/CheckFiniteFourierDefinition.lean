import CheckCyclotomicDescent
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Theorems.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional

set_option autoImplicit false

/-! Every automorphism of the arithmetic Fourier field is invariant under the fixing subgroup
of some finite Galois field containing the specified cyclotomic field. -/

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

/-- Each element of a Laurent Fourier field is fixed once finitely many constants are fixed. -/
theorem exists_finset_constants_fix_fourierElement (F : IntermediateField ℚ (LaurentSeries ℚ))
    (x : laurentBaseChange ℚbar F) :
    ∃ S : Finset ℚbar, ∀ s : Gal, (∀ c ∈ S, s c = c) → arithmeticGalois F s • x = x := by
  suffices h : ∀ R : LaurentSeries ℚbar, R ∈ laurentBaseChange ℚbar F →
      ∃ S : Finset ℚbar, ∀ s : Gal, (∀ c ∈ S, s c = c) → coeffMap s.toRingHom R = R by
    obtain ⟨S, hS⟩ := h (x : LaurentSeries ℚbar) x.2
    exact ⟨S, fun s hs => Subtype.ext (hS s hs)⟩
  classical
  intro R hx
  rw [mem_laurentBaseChange_iff] at hx
  induction hx using Subfield.closure_induction with
  | mem y hy =>
    rcases hy with ⟨c, rfl⟩ | ⟨f, hf, rfl⟩
    · refine ⟨{c}, fun s hs => ?_⟩
      rw [coeffMap_algebraMap]
      change algebraMap ℚbar (LaurentSeries ℚbar) (s c) = algebraMap ℚbar (LaurentSeries ℚbar) c
      rw [hs c (Finset.mem_singleton_self c)]
    · exact ⟨∅, fun s _ => coeffMap_coeffEmb s f⟩
  | one => exact ⟨∅, fun s _ => map_one (coeffMap s.toRingHom)⟩
  | add y z _ _ hy hz =>
    obtain ⟨S, hS⟩ := hy
    obtain ⟨T, hT⟩ := hz
    refine ⟨S ∪ T, fun s hs => ?_⟩
    rw [map_add, hS s (fun c hc => hs c (Finset.mem_union_left T hc)),
      hT s (fun c hc => hs c (Finset.mem_union_right S hc))]
  | neg y _ hy =>
    obtain ⟨S, hS⟩ := hy
    exact ⟨S, fun s hs => by rw [map_neg, hS s hs]⟩
  | inv y _ hy =>
    obtain ⟨S, hS⟩ := hy
    exact ⟨S, fun s hs => by rw [map_inv₀, hS s hs]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨S, hS⟩ := hy
    obtain ⟨T, hT⟩ := hz
    refine ⟨S ∪ T, fun s hs => ?_⟩
    rw [map_mul, hS s (fun c hc => hs c (Finset.mem_union_left T hc)),
      hT s (fun c hc => hs c (Finset.mem_union_right S hc))]

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "F" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ

omit [NeZero N] in
theorem arithmeticAutGaloisConj_apply (s : Gal) (a : Fa ≃ₐ[ℚbar] Fa) (x : Fa) :
    arithmeticAutGaloisConj N Δ s a x = arithmeticGalois F s • a (arithmeticGalois F s⁻¹ • x) := by
  have h := congrArg (fun t : SemilinearAut ℚbar Fa => t • x)
    (arithmeticAutGaloisConj_semilinear N Δ s a)
  simpa only [mul_smul, SemilinearAut.ofAlgAut_smul, map_inv] using h

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 1600000 in
/-- An arithmetic automorphism of the actual intermediate Fourier curve is defined over
some finite Galois extension that contains the specified root of unity. -/
theorem exists_finiteGalois_fourierAut_definition
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (a : Fa ≃ₐ[ℚbar] Fa) :
    ∃ L : FiniteGaloisIntermediateField ℚ ℚbar,
      L.toIntermediateField.fixingSubgroup ≤ (levelCyclotomicCharacter N κ).ker ∧
      ∀ s ∈ L.toIntermediateField.fixingSubgroup, arithmeticAutGaloisConj N Δ s a = a := by
  classical
  obtain ⟨j, hj, hjfin⟩ := (intermediateFourierFieldGenerators N Δ).1
  have := essFiniteType_of_transcendental_of_finiteDimensional hj hjfin
  have hfg : (⊤ : IntermediateField ℚbar Fa).FG := IntermediateField.fg_top ℚbar Fa
  obtain ⟨S, hS⟩ := hfg
  choose C hC using (fun x : Fa => exists_finset_constants_fix_fourierElement F x)
  let U := S.biUnion fun x => C x ∪ C (a x)
  let μ := κ (levelCyclotomicRoot N)
  let W := (insert μ U : Finset ℚbar)
  let L : FiniteGaloisIntermediateField ℚ ℚbar := FiniteGaloisIntermediateField.adjoin ℚ (W : Set ℚbar)
  have hmem {z : ℚbar} (hz : z ∈ W) : z ∈ L.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin ℚ (W : Set ℚbar) hz
  have hfix (s : Gal) (hs : s ∈ L.toIntermediateField.fixingSubgroup) (x : Fa) (hx : x ∈ S) :
      arithmeticGalois F s • x = x ∧ arithmeticGalois F s • a x = a x := by
    have h := (L.toIntermediateField.mem_fixingSubgroup_iff s).mp hs
    refine ⟨hC x s (fun c hc => h c (hmem ?_)), hC (a x) s (fun c hc => h c (hmem ?_))⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_union_left _ hc⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_union_right _ hc⟩)
  refine ⟨L, ?_, ?_⟩
  · intro s hs
    exact levelCyclotomicCharacter_eq_one_of_fixes_root N κ s
      ((L.toIntermediateField.mem_fixingSubgroup_iff s).mp hs μ (hmem (Finset.mem_insert_self μ U)))
  · intro s hs
    let Smax : IntermediateField ℚbar Fa := ⊤
    let i : Smax →ₐ[ℚbar] Fa := IntermediateField.val Smax
    have h : (arithmeticAutGaloisConj N Δ s a).toAlgHom.comp i = a.toAlgHom.comp i := by
      apply IntermediateField.algHom_ext_of_eq_adjoin ℚbar hS.symm
      intro x hx
      change arithmeticAutGaloisConj N Δ s a x = a x
      rw [arithmeticAutGaloisConj_apply N Δ s a x, (hfix s⁻¹ (inv_mem hs) x hx).1, (hfix s hs x hx).2]
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h ⟨x, IntermediateField.mem_top⟩

#print axioms exists_finset_constants_fix_fourierElement
#print axioms exists_finiteGalois_fourierAut_definition

end
end Paper60.OggPort
