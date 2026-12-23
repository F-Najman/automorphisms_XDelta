import CheckTateFaithfulness
import CheckIntersectionPeriodTrace

/-! # Tate trace of two finite correspondences

Choose a common Abel–Jacobi description of the complex Picard group. The
period action uses row vectors, hence composition reverses the order of the
two differential matrices. Cyclicity of trace removes that reversal.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
namespace Paper60.OggHecke
open AlgebraicCurve
open scoped Manifold ContDiff
open P2MW.S_AlgebraicCurve_Pic0_exists_addEquiv_quotient_submodule_of_chartedSpace_complex.AlgebraicCurve.Pic0ComplexTorusProof
noncomputable section

private theorem trace_periodMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.trace ℝ _ ((Matrix.vecMulLinear S).restrictScalars ℝ) = 2 * S.trace.re := by
  let e := Pi.basis (fun _ : Fin n => Complex.basisOneI)
  rw [LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace, Matrix.trace, Fintype.sum_sigma,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_two, Matrix.diag_apply, LinearMap.toMatrix_apply, e,
    Pi.basis_repr, Pi.basis_apply, LinearMap.restrictScalars_apply, Matrix.vecMulLinear_apply,
    Matrix.single_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
    Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  simp [two_mul]

private theorem trace_periodMatrix_mul {n : ℕ} {W : Type}
    [AddCommGroup W] [Module ℂ W] (b : Module.Basis (Fin n) ℂ W) (d e : Module.End ℂ W) :
    let S := LinearMap.toMatrix b b d
    let T := LinearMap.toMatrix b b e
    LinearMap.trace ℝ _ (((Matrix.vecMulLinear S).comp
      (Matrix.vecMulLinear T)).restrictScalars ℝ) =
        2 * (LinearMap.trace ℂ W (d * e)).re := by
  intro S T
  have he : (Matrix.vecMulLinear S).comp (Matrix.vecMulLinear T) =
      Matrix.vecMulLinear (T * S) := by
    exact LinearMap.ext fun v => Matrix.vecMul_vecMul v T S
  rw [he, trace_periodMatrix, Matrix.trace_mul_comm, LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.toMatrix_mul]


set_option backward.isDefEq.respectTransparency.types false in
/-- The Abel–Jacobi description used in Tate faithfulness, retaining a
single basis and the lift matrix for every geometric correspondence. -/
theorem exists_picard_periodMatrices
    (F : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (hfg : ∃ f : F, Transcendental ℂ f ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({f} : Set F)) F) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F))
      (L : Submodule ℤ (Fin n → ℂ)) (q : (Fin n → ℂ) →+ Pic0 ℂ F),
      DiscreteTopology L ∧ Submodule.span ℝ (L : Set (Fin n → ℂ)) = ⊤ ∧
      Function.Surjective q ∧ (∀ x, q x = 0 ↔ x ∈ L) ∧
      ∀ (T : Type) [Field T] [Algebra ℂ T] [IsCurveOver ℂ T] [HasPrincipalDivisors ℂ T]
        (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
        (hFI : FundamentalIdentityAlong ℂ φ hφ) (hfin : FiniteAlong ℂ ψ)
        (hN : NormFormulaAlong ℂ ψ hfin) (s : Fin n → ℂ),
        Pic0.correspondence φ ψ hφ hψ hFI hfin hN (q s) =
          q (Matrix.vecMulLinear (LinearMap.toMatrix b b
            (regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfin)) s) := by
  obtain ⟨top, chart, hman, hcomp, ht2, hconn, hF⟩ :=
    Place.exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex F hfg
  let : TopologicalSpace (Place ℂ F) := top
  let : ChartedSpace ℂ (Place ℂ F) := chart
  have := hman
  have := hcomp
  have := ht2
  have := hconn
  obtain ⟨x, hx, hfd⟩ := id hfg
  have := hfd
  have := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  have : HasCanonicalDivisor (K := ℂ) (F := F) := hasCanonicalDivisor_of_isCurveOver
  obtain ⟨hfinΩ, hrk⟩ := finite_and_finrank_regularDifferentials_eq_genus (K := ℂ) (F := F)
  have := hfinΩ
  generalize hn : genus ℂ F = n at hrk
  let b : Module.Basis (Fin n) ℂ ↥(regularDifferentials ℂ F) :=
    Module.finBasisOfFinrankEq ℂ _ hrk
  let ωbasis : Fin n → Ω[F⁄ℂ] := fun i ↦ b i
  let L : Submodule ℤ (Fin n → ℂ) := pathPeriodLattice ωbasis
  let P₀ : Place ℂ F := Classical.arbitrary _
  have hL : DiscreteTopology L ∧ Submodule.span ℝ (L : Set (Fin n → ℂ)) = ⊤ :=
    discreteTopology_pathPeriodLattice_and_span_eq_top F hfg hF b
  obtain ⟨hdisc, hspan⟩ := hL
  have habel (D : Divisor ℂ F) (hD : D.IsPrincipal) :
      abelJacobiDiv ωbasis P₀ D ∈ L :=
    abelJacobiDiv_mem_pathPeriodLattice_of_isPrincipal F hfg hF (fun i ↦ b i) P₀ D hD
  have hconv (D : Divisor ℂ F) (hD0 : Divisor.degree D = 0)
      (hD : abelJacobiDiv ωbasis P₀ D ∈ L) : D.IsPrincipal :=
    Divisor.isPrincipal_of_abelJacobiDiv_mem_pathPeriodLattice F hfg hF b P₀ D hD0 hD
  have hjac (s : Fin n → ℂ) : ∃ D : Divisor ℂ F, Divisor.degree D = 0 ∧
      abelJacobiDiv ωbasis P₀ D - s ∈ L :=
    exists_degree_eq_zero_and_abelJacobiDiv_sub_mem_pathPeriodLattice F hfg hF b P₀ s
  let J := AddEquiv.ofBijective (ajPic0 ωbasis P₀ habel)
    ⟨ajPic0_injective _ P₀ habel hconv, ajPic0_surjective _ P₀ habel hjac⟩
  let q := J.symm.toAddMonoidHom.comp L.mkQ.toAddMonoidHom
  refine ⟨n, b, L, q, hdisc, hspan, J.symm.surjective.comp L.mkQ_surjective, ?_, ?_⟩
  · intro s
    change J.symm (L.mkQ s) = 0 ↔ s ∈ L
    rw [← map_zero J.symm, J.symm.injective.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · intro T _ _ _ _ φ ψ hφ hψ hFI hfin hN
    let d := regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfin
    let S : Matrix (Fin n) (Fin n) ℂ := fun k j ↦ b.repr (d (b j)) k
    have hS (j : Fin n) : Differential.correspondence φ ψ (b j : Ω[F⁄ℂ]) =
        ∑ k : Fin n, S k j • (b k : Ω[F⁄ℂ]) := by
      change (d (b j) : Ω[F⁄ℂ]) = _
      simpa only [S, Submodule.coe_sum, Submodule.coe_smul] using
        congrArg (fun y : ↥(regularDifferentials ℂ F) ↦ (y : Ω[F⁄ℂ])) (b.sum_repr (d (b j))).symm
    obtain ⟨hstable, hcorr⟩ := abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice
      F hfg hF T φ ψ hφ hψ hfin b P₀ S hS
    let U : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.vecMulLinear S
    let C := Pic0.correspondence φ ψ hφ hψ hFI hfin hN
    have hlift (s : Fin n → ℂ) : C (q s) = q (U s) := by
      obtain ⟨D, hD⟩ := Pic0.mk_surjective (q s)
      have he : J (Pic0.mk D) = L.mkQ s := (congrArg J hD).trans (J.apply_symm_apply _)
      change L.mkQ (abelJacobiDiv ωbasis P₀ (D : Divisor ℂ F)) = L.mkQ s at he
      have hmod : abelJacobiDiv ωbasis P₀ (D : Divisor ℂ F) - s ∈ L :=
        (Submodule.Quotient.eq L).mp he
      have hmod' : U (abelJacobiDiv ωbasis P₀ (D : Divisor ℂ F) - s) ∈ L := hstable _ hmod
      have hcorr' : abelJacobiDiv ωbasis P₀ (Divisor.correspondence φ ψ hφ hψ D) -
          U (abelJacobiDiv ωbasis P₀ (D : Divisor ℂ F)) ∈ L :=
        hcorr D (Divisor.mem_degZero.mp D.2)
      change C (q s) = q (U s)
      rw [← hD]
      apply J.injective
      change J (Pic0.correspondence φ ψ hφ hψ hFI hfin hN (Pic0.mk D)) =
        J (J.symm (L.mkQ (U s)))
      rw [Pic0.correspondence_mk, J.apply_symm_apply]
      change L.mkQ (abelJacobiDiv ωbasis P₀ (Divisor.correspondence φ ψ hφ hψ D)) = L.mkQ (U s)
      apply (Submodule.Quotient.eq L).mpr
      rw [map_sub] at hmod'
      convert L.add_mem hcorr' hmod' using 1
      abel
    have hs : LinearMap.toMatrix b b d = S := by
      ext i j
      exact LinearMap.toMatrix_apply b b d i j
    intro s
    change C (q s) = q (Matrix.vecMulLinear (LinearMap.toMatrix b b d) s)
    rw [hs]
    exact hlift s

#print axioms exists_picard_periodMatrices

/-- The trace of the composite of two actual Picard correspondences on
every Tate module comes from one integer. Over the reals it is twice
the real part of the trace on regular differentials. -/
theorem trace_tate_correspondence_mul
    (F T : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [Field T] [Algebra ℂ T] [IsCurveOver ℂ T]
    (hfg : ∃ f : F, Transcendental ℂ f ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({f} : Set F)) F)
    (φ ψ η θ : F →ₐ[ℂ] T)
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hη : η.toRingHom.IsIntegral) (hθ : θ.toRingHom.IsIntegral)
    (hFIφ : FundamentalIdentityAlong ℂ φ hφ) (hfinψ : FiniteAlong ℂ ψ)
    (hNψ : NormFormulaAlong ℂ ψ hfinψ)
    (hFIη : FundamentalIdentityAlong ℂ η hη) (hfinθ : FiniteAlong ℂ θ)
    (hNθ : NormFormulaAlong ℂ θ hfinθ) :
    ∃ z : ℤ, (z : ℝ) = 2 * (LinearMap.trace ℂ ↥(regularDifferentials ℂ F)
      (regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfinψ *
        regularDifferentialCorrespondence F T hfg η θ hη hθ hfinθ)).re ∧
      ∀ (p : ℕ) [Fact p.Prime], LinearMap.trace ℤ_[p] (TateModule p (Pic0 ℂ F))
        (TateModule.rep p (Pic0 ℂ F) (AddMonoid.End (Pic0 ℂ F))
          ((Pic0.correspondence φ ψ hφ hψ hFIφ hfinψ hNψ).comp
            (Pic0.correspondence η θ hη hθ hFIη hfinθ hNθ))) = (z : ℤ_[p]) := by
  obtain ⟨n, b, L, q, hdisc, hspan, hq, hker, hc⟩ := exists_picard_periodMatrices F hfg
  have : DiscreteTopology L := hdisc
  obtain ⟨hfree, hfinite, hr⟩ := free_finite_finrank_of_discrete_of_span_eq_top L hspan
  have hrk : Module.finrank ℤ L = Module.finrank ℝ (Fin n → ℂ) := by
    rw [hr, finrank_real_of_complex]
    simp
  let d := regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfinψ
  let e := regularDifferentialCorrespondence F T hfg η θ hη hθ hfinθ
  let U := Matrix.vecMulLinear (LinearMap.toMatrix b b d)
  let V := Matrix.vecMulLinear (LinearMap.toMatrix b b e)
  let C : AddMonoid.End (Pic0 ℂ F) := Pic0.correspondence φ ψ hφ hψ hFIφ hfinψ hNψ
  let D : AddMonoid.End (Pic0 ℂ F) := Pic0.correspondence η θ hη hθ hFIη hfinθ hNθ
  have hC (s) : C (q s) = q (U s) := hc T φ ψ hφ hψ hFIφ hfinψ hNψ s
  have hD (s) : D (q s) = q (V s) := hc T η θ hη hθ hFIη hfinθ hNθ s
  have hl (s) : (C * D) (q s) = q (((U.comp V).restrictScalars ℝ) s) :=
    (congrArg C (hD s)).trans (hC (V s))
  obtain ⟨z, hz, ht⟩ := trace_tate_eq_trace_real L hspan hrk q hq hker (C * D)
    ((U.comp V).restrictScalars ℝ) hl
  exact ⟨z, hz.symm.trans (trace_periodMatrix_mul b d e), ht⟩

#print axioms trace_tate_correspondence_mul

end
end Paper60.OggHecke
