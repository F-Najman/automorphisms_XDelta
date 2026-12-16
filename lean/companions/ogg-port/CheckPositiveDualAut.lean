import CheckIntersectionDifferential
import CheckIntersectionProjections

/-! # Automorphisms as transposed Picard correspondences

Use the graph with function-field maps `U` and the identity. Interchanging
the projections gives the action of the inverse on degree-zero classes.
-/

set_option autoImplicit false
namespace Paper60.OggHecke
open AlgebraicCurve Paper60.OggPort
noncomputable section

variable (F : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]

private theorem picard_correspondence_id
    (hi : (AlgHom.id ℂ F).toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong ℂ (AlgHom.id ℂ F) hi)
    (hfin : FiniteAlong ℂ (AlgHom.id ℂ F))
    (hN : NormFormulaAlong ℂ (AlgHom.id ℂ F) hfin)
    (x : Pic0 ℂ F) :
    Pic0.correspondence (AlgHom.id ℂ F) (AlgHom.id ℂ F) hi hi hFI hfin hN x = x := by
  let i := AlgHom.id ℂ F
  have hr (w : Place ℂ F) : w.restrictAlong i hi = w := by
    apply Place.ext
    ext z
    rfl
  have he (w : Place ℂ F) : w.ramificationIndexAlong i = 1 := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible w.toValuationSubring
    have h := w.ord_restrictAlong i hi (π : F)
    rw [hr, show i (π : F) = π from rfl, w.ord_coe_irreducible hπ, mul_one] at h
    exact_mod_cast h.symm
  have hf (w : Place ℂ F) : w.inertiaDegAlong i hi = 1 := by
    have h := Place.deg_restrict_mul_inertiaDeg (F := F) w
    rw [IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed, one_mul] at h
    exact h
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [Pic0.correspondence_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  rw [Pic0.coe_degZeroCorrespondence, Divisor.correspondence_apply]
  have hpb : Divisor.pullbackAlong i hi (D : Divisor ℂ F) = D := by
    apply Finsupp.ext
    intro w
    rw [Divisor.pullbackAlong_apply, hr, he, Nat.cast_one, one_mul]
  have hpf (E : Divisor ℂ F) : Divisor.pushforwardAlong i hi E = E := by
    induction E using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add D E hD hE => rw [map_add, hD, hE]
    | single w n =>
      rw [Divisor.pushforwardAlong_single, hr, hf, Nat.cast_one, mul_one]
  exact (congrArg (Divisor.pushforwardAlong i hi) hpb).trans (hpf _)

/-- Both directions of the graph of a field automorphism, with all
finite-map hypotheses required to use `exists_picard_periodMatrices`. -/
theorem exists_picard_aut_correspondence (U : F ≃ₐ[ℂ] F) :
    ∃ (φ ψ : F →ₐ[ℂ] F) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
      (hFIφ : FundamentalIdentityAlong ℂ φ hφ) (hFIψ : FundamentalIdentityAlong ℂ ψ hψ)
      (hfinφ : FiniteAlong ℂ φ) (hfinψ : FiniteAlong ℂ ψ)
      (hNφ : NormFormulaAlong ℂ φ hfinφ) (hNψ : NormFormulaAlong ℂ ψ hfinψ),
      ∀ x, Pic0.correspondence φ ψ hφ hψ hFIφ hfinψ hNψ x = U • x ∧
        Pic0.correspondence ψ φ hψ hφ hFIψ hfinφ hNφ x = U⁻¹ • x := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  let i := AlgHom.id ℂ F
  have hi : i.toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ Function.surjective_id
  have hu : U.toAlgHom.toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ U.surjective
  have fi : FiniteAlong ℂ i := RingHom.Finite.of_surjective _ Function.surjective_id
  have fu : FiniteAlong ℂ U.toAlgHom := RingHom.Finite.of_surjective _ U.surjective
  have si := separableAlong_of_charZero i hi
  have su := separableAlong_of_charZero U.toAlgHom hu
  have di := fundamentalIdentityAlong i hi fi si
  have du := fundamentalIdentityAlong U.toAlgHom hu fu su
  have ni := normFormulaAlong i fi si
  have nu := normFormulaAlong U.toAlgHom fu su
  refine ⟨U.toAlgHom, i, hu, hi, du, di, fu, fi, nu, ni, fun x => ⟨?_, ?_⟩⟩
  · exact (nativePicardCorrespondence_precompose i i U hi hi hu di du fi ni x).trans
      (picard_correspondence_id F hi di fi ni _)
  · exact (nativePicardCorrespondence_postcompose i i U hi hi hu di fi ni fu nu x).trans
      (congrArg (U⁻¹ • ·) (picard_correspondence_id F hi di fi ni x))

#print axioms exists_picard_aut_correspondence

end
end Paper60.OggHecke
