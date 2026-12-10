import CheckTatePeriodLattice
import Definitions.Def_EllipticCurve_TateModule
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Theorems.Thm_AlgebraicCurve_abelJacobiDiv_correspondence_sub_vecMul_mem_pathPeriodLattice
import Theorems.Thm_AlgebraicCurve_Pic0_exists_addEquiv_quotient_submodule_of_chartedSpace_complex
import Theorems.Thm_AlgebraicCurve_Place_exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex

set_option autoImplicit false

/-! Tate faithfulness for maps induced by linear maps on a full period lattice. -/

namespace Paper60.OggHecke

noncomputable section

variable {V A : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup A]

private theorem lattice_eq_zero_of_all_divisions_mem (L : Submodule ℤ V) [Module.Free ℤ L]
    (p : ℕ) (hp : 1 < p) (x : V)
    (hx : ∀ n : ℕ, ((p : ℝ) ^ n)⁻¹ • x ∈ L) : x = 0 := by
  let x₀ : L := ⟨x, by simpa using hx 0⟩
  let b := Module.Free.chooseBasis ℤ L
  suffices he : x₀ = 0 from congrArg Subtype.val he
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  by_contra hne
  have hpos : 0 < (b.repr x₀ i).natAbs := Int.natAbs_pos.mpr hne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b.repr x₀ i).natAbs hp
  let u : L := ⟨((p : ℝ) ^ n)⁻¹ • x, hx n⟩
  have hpn : ((p : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0))
  have hu : ((p ^ n : ℕ) : ℤ) • u = x₀ := by
    apply Subtype.ext
    change ((p ^ n : ℕ) : ℤ) • (((p : ℝ) ^ n)⁻¹ • x) = x
    rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, Nat.cast_pow, smul_smul,
      mul_inv_cancel₀ hpn, one_smul]
  have hdiv : ((p ^ n : ℕ) : ℤ) ∣ b.repr x₀ i := by
    refine ⟨b.repr u i, ?_⟩
    rw [← hu, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hnat : p ^ n ∣ (b.repr x₀ i).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv
  exact (not_lt_of_ge (Nat.le_of_dvd hpos hnat)) hn

private def latticeTateElement {p : ℕ} (hp : p ≠ 0) (q : V →+ A) (x : V) (hx : q x = 0) :
    TateModule p A := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  refine ⟨fun n ↦ q (((p : ℝ) ^ n)⁻¹ • x), fun n ↦ ⟨?_, ?_⟩⟩
  · rw [← map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, Nat.cast_pow, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ hpR), one_smul, hx]
  · rw [← map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, smul_smul]
    congr 1
    rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hpR, one_mul]

/-- The (p)-adic Tate action determines a quotient endomorphism that admits a real-linear lift
through the period quotient. The period lattice is free abelian and spans the real vector space.
The conclusion concerns precisely the two maps with these linear lifts. -/
theorem eq_of_tate_eq_of_periodLattice
    (p : ℕ) (hp : 1 < p) (L : Submodule ℤ V) [Module.Free ℤ L]
    (hspan : Submodule.span ℝ (L : Set V) = ⊤)
    (q : V →+ A) (hq : Function.Surjective q) (hker : ∀ x : V, q x = 0 ↔ x ∈ L)
    (u v : A →+ A) (U W : V →ₗ[ℝ] V)
    (hu : ∀ x : V, u (q x) = q (U x)) (hv : ∀ x : V, v (q x) = q (W x))
    (hT : ∀ x : TateModule p A, ∀ n : ℕ, u ((x : ℕ → A) n) = v ((x : ℕ → A) n)) :
    u = v := by
  have hL : ∀ x ∈ L, U x - W x = 0 := by
    intro x hx
    apply lattice_eq_zero_of_all_divisions_mem L p hp
    intro n
    have he := hT (latticeTateElement (by omega : p ≠ 0) q x ((hker x).2 hx)) n
    change u (q (((p : ℝ) ^ n)⁻¹ • x)) = v (q (((p : ℝ) ^ n)⁻¹ • x)) at he
    rw [hu, hv, U.map_smul, W.map_smul] at he
    apply (hker _).mp
    rwa [smul_sub, map_sub, sub_eq_zero]
  have hsub : Submodule.span ℝ (L : Set V) ≤ LinearMap.ker (U - W) :=
    Submodule.span_le.mpr hL
  rw [hspan] at hsub
  ext y
  obtain ⟨x, rfl⟩ := hq y
  have he : U x = W x := sub_eq_zero.mp (hsub Submodule.mem_top)
  rw [hu, hv, he]

/-- An endomorphism lifts through an additive quotient if its action on the quotient is induced
by a real-linear map on the covering vector space. -/
def HasPeriodLinearLift (q : V →+ A) (u : A →+ A) : Prop :=
  ∃ U : V →ₗ[ℝ] V, ∀ x : V, u (q x) = q (U x)

namespace HasPeriodLinearLift

variable {q : V →+ A} {u v : A →+ A}

theorem add (hu : HasPeriodLinearLift q u) (hv : HasPeriodLinearLift q v) :
    HasPeriodLinearLift q (u + v) := by
  obtain ⟨U, hU⟩ := hu
  obtain ⟨W, hW⟩ := hv
  exact ⟨U + W, fun x ↦ by simp [hU, hW]⟩

theorem sub (hu : HasPeriodLinearLift q u) (hv : HasPeriodLinearLift q v) :
    HasPeriodLinearLift q (u - v) := by
  obtain ⟨U, hU⟩ := hu
  obtain ⟨W, hW⟩ := hv
  exact ⟨U - W, fun x ↦ by simp [hU, hW]⟩

theorem comp (hu : HasPeriodLinearLift q u) (hv : HasPeriodLinearLift q v) :
    HasPeriodLinearLift q (u.comp v) := by
  obtain ⟨U, hU⟩ := hu
  obtain ⟨W, hW⟩ := hv
  exact ⟨U.comp W, fun x ↦ by simp [hU, hW]⟩

end HasPeriodLinearLift

/-- On endomorphisms induced by linear maps of a full period lattice, the native Tate
representation reflects equality. -/
theorem eq_of_tateRep_eq_of_periodLinearLift
    (p : ℕ) [Fact p.Prime] (L : Submodule ℤ V) [Module.Free ℤ L]
    (hspan : Submodule.span ℝ (L : Set V) = ⊤)
    (q : V →+ A) (hq : Function.Surjective q) (hker : ∀ x : V, q x = 0 ↔ x ∈ L)
    (u v : AddMonoid.End A) (hu : HasPeriodLinearLift q u) (hv : HasPeriodLinearLift q v)
    (he : TateModule.rep p A (AddMonoid.End A) u = TateModule.rep p A (AddMonoid.End A) v) :
    u = v := by
  obtain ⟨U, hU⟩ := hu
  obtain ⟨W, hW⟩ := hv
  apply eq_of_tate_eq_of_periodLattice p (Fact.out : p.Prime).one_lt L hspan q hq hker u v U W hU hW
  intro x n
  exact congrArg (fun T : Module.End ℤ_[p] (TateModule p A) ↦ ((T x : TateModule p A) : ℕ → A) n) he

section GeometricCorrespondences

open AlgebraicCurve
open scoped Manifold ContDiff

open P2MW.S_AlgebraicCurve_Pic0_exists_addEquiv_quotient_submodule_of_chartedSpace_complex.AlgebraicCurve.Pic0ComplexTorusProof

/-- The differential action of a finite geometric correspondence on regular forms. -/
def regularDifferentialCorrespondence
    (F T : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [Field T] [Algebra ℂ T] [IsCurveOver ℂ T]
    (hfg : ∃ f : F, Transcendental ℂ f ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({f} : Set F)) F)
    (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfin : FiniteAlong ℂ ψ) :
    Module.End ℂ ↥(regularDifferentials ℂ F) :=
  ((Differential.correspondence φ ψ).comp (regularDifferentials ℂ F).subtype).codRestrict
    (regularDifferentials ℂ F) (fun u ↦
      Differential.correspondence_mem_regularDifferentials ℂ F T hfg φ ψ hφ hψ hfin u.2)

private theorem finrank_ker_periodMatrix {n : ℕ} {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (b : Module.Basis (Fin n) ℂ W) (d : Module.End ℂ W) :
    let S : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ b.repr (d (b j)) i
    Module.finrank ℝ (((Matrix.vecMulLinear S).restrictScalars ℝ - 1).ker) =
      2 * Module.finrank ℂ ((d - 1).ker) := by
  let S : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ b.repr (d (b j)) i
  let U := Matrix.vecMulLinear S
  let e := b.dualBasis.equivFun
  have he (f : Module.Dual ℂ W) : e (d.dualMap f) = U (e f) := by
    ext j
    have hf (w : W) : f w = ∑ i, b.repr w i * f (b i) := by
      calc
        f w = f (∑ i, b.repr w i • b i) := congrArg f (b.sum_repr w).symm
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul]
          rfl
    change b.dualBasis.repr (d.dualMap f) j = _
    rw [Module.Basis.dualBasis_repr, LinearMap.dualMap_apply, hf]
    change _ = ∑ i, (e f) i * b.repr (d (b j)) i
    apply Finset.sum_congr rfl
    intro i _
    change _ = b.dualBasis.repr f i * _
    rw [Module.Basis.dualBasis_repr, mul_comm]
  have hC := PeriodTate.finrank_ker_eq_of_equiv e (d - 1).dualMap (U - 1)
    (fun f ↦ by
      have hsub : (d - 1).dualMap = d.dualMap - 1 := by
        ext g w
        change g (d w - w) = g (d w) - g w
        exact map_sub g _ _
      rw [hsub]
      simpa using congrArg (fun u => u - e f) (he f))
  have hR : Module.finrank ℝ (((U.restrictScalars ℝ) - 1).ker) =
      2 * Module.finrank ℂ ((U - 1).ker) := by
    change Module.finrank ℝ ↥((U - 1).ker) = 2 * Module.finrank ℂ ((U - 1).ker)
    exact finrank_real_of_complex _
  have hdual : Module.finrank ℂ ((d - 1).dualMap.ker) = Module.finrank ℂ ((d - 1).ker) := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker (d - 1).dualMap
    have h₂ := LinearMap.finrank_range_add_finrank_ker (d - 1)
    rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h₁
    omega
  change Module.finrank ℝ (((U.restrictScalars ℝ) - 1).ker) = _
  rw [hR, ← hC, hdual]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem exists_periodRealization_of_chartedPlaces
    (F : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (hfg : ∃ f : F, Transcendental ℂ f ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({f} : Set F)) F)
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ)) :
    ∃ (n : ℕ) (L : Submodule ℤ (Fin n → ℂ)) (_ : Module.Free ℤ L)
      (q : (Fin n → ℂ) →+ Pic0 ℂ F),
      Submodule.span ℝ (L : Set (Fin n → ℂ)) = ⊤ ∧
      Function.Surjective q ∧ (∀ x, q x = 0 ↔ x ∈ L) ∧
      ∀ (T : Type) [Field T] [Algebra ℂ T] [IsCurveOver ℂ T] [HasPrincipalDivisors ℂ T]
        (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
        (hFI : FundamentalIdentityAlong ℂ φ hφ) (hfin : FiniteAlong ℂ ψ)
        (hN : NormFormulaAlong ℂ ψ hfin),
        HasPeriodLinearLift q (Pic0.correspondence φ ψ hφ hψ hFI hfin hN) ∧
        ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℤ_[p] k],
          Module.finrank k (((TateModule.rep p (Pic0 ℂ F) (AddMonoid.End (Pic0 ℂ F))
            (Pic0.correspondence φ ψ hφ hψ hFI hfin hN)).baseChange k - 1).ker) =
            2 * Module.finrank ℂ ((regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfin - 1).ker) := by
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
  have : DiscreteTopology L := hdisc
  obtain ⟨hfree, -, -⟩ := free_finite_finrank_of_discrete_of_span_eq_top L hspan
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
  refine ⟨n, L, hfree, q, hspan, J.symm.surjective.comp L.mkQ_surjective, ?_, ?_⟩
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
    refine ⟨⟨U.restrictScalars ℝ, hlift⟩, ?_⟩
    intro p _ k _ _ _
    have hJ (z : Pic0 ℂ F) :
        J (C z) = PeriodTate.quotEnd ℂ L U hstable (J z) := by
      obtain ⟨s, rfl⟩ := J.symm.surjective z
      obtain ⟨x, hx⟩ := L.mkQ_surjective s
      subst s
      change J (C (q x)) = _
      rw [hlift]
      change J (J.symm (L.mkQ (U x))) = _
      simp only [AddEquiv.apply_symm_apply]
      rfl
    exact (PeriodTate.finrank_ker_tate_eq_finrank_ker_real p k L hspan J C U hstable hJ).trans
      (finrank_ker_periodMatrix b d)

/-- A common Abel–Jacobi period quotient for the native Picard group on which every finite
geometric correspondence admits a real-linear lift. -/
theorem exists_periodRealization_for_picardCorrespondences
    (F : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (hfg : ∃ f : F, Transcendental ℂ f ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({f} : Set F)) F) :
    ∃ (n : ℕ) (L : Submodule ℤ (Fin n → ℂ)) (_ : Module.Free ℤ L)
      (q : (Fin n → ℂ) →+ Pic0 ℂ F),
      Submodule.span ℝ (L : Set (Fin n → ℂ)) = ⊤ ∧
      Function.Surjective q ∧ (∀ x, q x = 0 ↔ x ∈ L) ∧
      ∀ (T : Type) [Field T] [Algebra ℂ T] [IsCurveOver ℂ T] [HasPrincipalDivisors ℂ T]
        (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
        (hFI : FundamentalIdentityAlong ℂ φ hφ) (hfin : FiniteAlong ℂ ψ)
        (hN : NormFormulaAlong ℂ ψ hfin),
        HasPeriodLinearLift q (Pic0.correspondence φ ψ hφ hψ hFI hfin hN) := by
  obtain ⟨top, chart, hman, hcomp, ht2, hconn, hF⟩ :=
    Place.exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex F hfg
  let : TopologicalSpace (Place ℂ F) := top
  let : ChartedSpace ℂ (Place ℂ F) := chart
  have := hman
  have := hcomp
  have := ht2
  have := hconn
  obtain ⟨n, L, hfree, q, hspan, hsurj, hker, hcorr⟩ :=
    exists_periodRealization_of_chartedPlaces F hfg hF
  exact ⟨n, L, hfree, q, hspan, hsurj, hker,
    fun T _ _ _ _ φ ψ hφ hψ hFI hfin hN ↦ (hcorr T φ ψ hφ hψ hFI hfin hN).1⟩

/-- The coefficient-extended Tate fixed rank of a native geometric correspondence is twice
the fixed dimension of its action on complex regular differentials. -/
theorem finrank_ker_tate_correspondence_eq_twice
    (F T : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [Field T] [Algebra ℂ T] [IsCurveOver ℂ T]
    (hfg : ∃ f : F, Transcendental ℂ f ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({f} : Set F)) F)
    (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong ℂ φ hφ) (hfin : FiniteAlong ℂ ψ)
    (hN : NormFormulaAlong ℂ ψ hfin)
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℤ_[p] k] :
    Module.finrank k (((TateModule.rep p (Pic0 ℂ F) (AddMonoid.End (Pic0 ℂ F))
      (Pic0.correspondence φ ψ hφ hψ hFI hfin hN)).baseChange k - 1).ker) =
      2 * Module.finrank ℂ ((regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfin - 1).ker) := by
  obtain ⟨top, chart, hman, hcomp, ht2, hconn, hF⟩ :=
    Place.exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex F hfg
  let : TopologicalSpace (Place ℂ F) := top
  let : ChartedSpace ℂ (Place ℂ F) := chart
  have := hman
  have := hcomp
  have := ht2
  have := hconn
  obtain ⟨_, _, _, _, _, _, _, hcorr⟩ := exists_periodRealization_of_chartedPlaces F hfg hF
  exact (hcorr T φ ψ hφ hψ hFI hfin hN).2 p k

end GeometricCorrespondences

#print axioms eq_of_tate_eq_of_periodLattice
#print axioms eq_of_tateRep_eq_of_periodLinearLift
#print axioms exists_periodRealization_for_picardCorrespondences
#print axioms finrank_ker_tate_correspondence_eq_twice

end
end Paper60.OggHecke
