import HeckeDivisor
import HeckeIteration
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine

/-! The finite forward Hecke orbits on a compact complex modular curve. -/

namespace Paper60.Hecke

open Filter Function MulAction Set Subgroup Subgroup.CompactifiedQuotient
open Matrix Matrix.SpecialLinearGroup TauCeti.AlgebraicGeometry
open Paper60.GonalityBridge TauCeti.Fuchsian TauCeti.RiemannSurface
open scoped MatrixGroups OnePoint Pointwise Topology UpperHalfPlane

noncomputable section

private theorem im_diagonalScale_smul {p : ℕ} (hp : 0 < p) (z : ℍ) :
    (diagonalScale p • z).im = (p : ℝ) * z.im := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hs : Real.exp (Real.log (p : ℝ) / 2) = Real.sqrt (p : ℝ) := by
    rw [← Real.log_sqrt hpR.le, Real.exp_log (Real.sqrt_pos.mpr hpR)]
  have heq : NormalizerLean.Dm p = dilation (Real.log (p : ℝ)) := by
    apply Subtype.ext
    rw [NormalizerLean.coe_Dm hp, coe_dilation, Real.exp_neg, hs]
  rw [diagonalScale, heq, UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.coe_im,
    TauCeti.UpperHalfPlane.coe_dilation_smul, Real.exp_log hpR]
  simp

private theorem tendsto_diagonalScale_height {p : ℕ} (hp : 1 < p) (z : ℍ) :
    Tendsto (fun n : ℕ ↦ (diagonalScale p ^ n • z).im) atTop atTop := by
  have heq (n : ℕ) : (diagonalScale p ^ n • z).im = (p : ℝ) ^ n * z.im := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, im_diagonalScale_smul (by omega), ih, ← mul_assoc, ← pow_succ']
  simp_rw [heq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp)).atTop_mul_const z.im_pos

/-- The projective diagonal iterates of any interior point approach the cusp at infinity. -/
theorem tendsto_diagonalScale_to_cusp (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    {p : ℕ} (hp : 1 < p) (z : ℍ) :
    ∃ C : (Analytic.projectiveGroup H).CuspOrbit,
      Tendsto (fun n : ℕ ↦ (ofQuotient (Γ := Analytic.projectiveGroup H)
        (Quotient.mk'' (diagonalScale p ^ n • z)))) atTop (𝓝 (ofCusp C)) := by
  have hinfty : (Analytic.projectiveGroup H).IsCuspPoint (∞ : OnePoint ℝ) :=
    (H.isCuspPoint_map_sl2zToPSL2R_iff_orbit_infty _).mpr (mem_orbit_self _)
  obtain ⟨D, _, hD⟩ := hinfty.exists_cuspDatum (σ := 1) (one_smul _ _)
  refine ⟨D.cuspOrbit, (tendsto_ofQuotient_quotientMk_nhds_ofCusp D).comp ?_⟩
  rw [tendsto_comap_iff]
  simpa [hD, Function.comp_def] using tendsto_diagonalScale_height hp z

private theorem mem_support_step {X : Type*} (T : WeilDivisor X →+ WeilDivisor X)
    (hT : ∀ D, 0 ≤ D → 0 ≤ T D) {D : WeilDivisor X} (hD : 0 ≤ D)
    {x y : X} (hx : x ∈ D.support) (hy : y ∈ (T (WeilDivisor.ofPoint x)).support) :
    y ∈ (T D).support := by
  have hpos : 0 < WeilDivisor.coeff D x :=
    lt_of_le_of_ne (WeilDivisor.coeff_nonneg hD x) (WeilDivisor.mem_support_iff.mp hx).symm
  have hone : WeilDivisor.ofPoint x ≤ D := by
    rw [← sub_nonneg, WeilDivisor.nonneg_iff]
    intro w
    change 0 ≤ WeilDivisor.coeff D w - WeilDivisor.coeff (WeilDivisor.ofPoint x) w
    by_cases hw : w = x
    · subst w
      simp only [WeilDivisor.coeff_ofPoint_self]
      omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hw, sub_zero]
      exact WeilDivisor.coeff_nonneg hD w
  have hle : T (WeilDivisor.ofPoint x) ≤ T D := by
    have h := hT _ (sub_nonneg.mpr hone)
    rw [map_sub] at h
    exact sub_nonneg.mp h
  have hypos : 0 < WeilDivisor.coeff (T (WeilDivisor.ofPoint x)) y :=
    lt_of_le_of_ne
      (WeilDivisor.coeff_nonneg (hT _ (WeilDivisor.ofPoint_nonneg x)) y)
      (WeilDivisor.mem_support_iff.mp hy).symm
  exact WeilDivisor.mem_support_iff.mpr (ne_of_gt (hypos.trans_le (hle y)))

/-- An effective divisor correspondence that preserves cusps and contains the scaling
step has finite forward orbit precisely on the cusps. -/
theorem finite_forwardDivisorOrbit_iff_cusp_of_scaling
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    {p : ℕ} (hp : 1 < p)
    (T : WeilDivisor (Analytic.Curve H) →+ WeilDivisor (Analytic.Curve H))
    (hT : ∀ D, 0 ≤ D → 0 ≤ T D)
    (hcusp : ∀ C : (Analytic.projectiveGroup H).CuspOrbit,
      (↑(T (WeilDivisor.ofPoint (.ofCusp C))).support : Set (Analytic.Curve H)) ⊆
        range (ofCusp (Γ := Analytic.projectiveGroup H)))
    (hstep : ∀ z : ℍ, ofQuotient (Quotient.mk'' (diagonalScale p • z)) ∈
      (T (WeilDivisor.ofPoint (.ofQuotient (Quotient.mk'' z)))).support)
    (P : Analytic.Curve H) :
    (forwardDivisorOrbit T P).Finite ↔
      P ∈ range (ofCusp (Γ := Analytic.projectiveGroup H)) := by
  let S := range (ofCusp (Γ := Analytic.projectiveGroup H))
  have hfin : S.Finite := finite_range _
  have hclosed : ∀ P ∈ S, (↑(T (WeilDivisor.ofPoint P)).support : Set (Analytic.Curve H)) ⊆ S := by
    rintro _ ⟨C, rfl⟩
    exact hcusp C
  have hpres {x : Analytic.Curve H} (hx : x ∈ S) (n : ℕ) :
      (↑((T^[n]) (WeilDivisor.ofPoint x)).support : Set (Analytic.Curve H)) ⊆ S := by
    induction n with
    | zero => simpa [WeilDivisor.support_ofPoint] using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact support_subset_of_forwardClosed T S hclosed ih
  refine ⟨?_, fun hP ↦ hfin.subset ?_⟩
  · intro hfinite
    cases P with
    | ofCusp C => exact mem_range_self C
    | ofQuotient q =>
      induction q using Quotient.inductionOn' with
      | h z =>
        let f : ℕ → Analytic.Curve H := fun n ↦
          .ofQuotient (Quotient.mk'' (diagonalScale p ^ n • z))
        let D : ℕ → WeilDivisor (Analytic.Curve H) := fun n ↦
          (T^[n]) (WeilDivisor.ofPoint (.ofQuotient (Quotient.mk'' z)))
        have hD (n : ℕ) : 0 ≤ D n := by
          induction n with
          | zero => exact WeilDivisor.ofPoint_nonneg _
          | succ n ih =>
            unfold D at *
            rw [Function.iterate_succ_apply']
            exact hT _ ih
        have hpath (n : ℕ) : f n ∈ (D n).support := by
          induction n with
          | zero => simp [f, D, WeilDivisor.support_ofPoint]
          | succ n ih =>
            have hs := hstep (diagonalScale p ^ n • z)
            have h := mem_support_step T hT (hD n) ih (by
              simpa [f, pow_succ', mul_smul] using hs)
            simpa only [D, f, Function.iterate_succ_apply', pow_succ', mul_smul] using h
        have hsub : range f ⊆ forwardDivisorOrbit T (.ofQuotient (Quotient.mk'' z)) := by
          rintro _ ⟨n, rfl⟩
          exact Set.mem_iUnion.mpr ⟨n, hpath n⟩
        obtain ⟨C, hC⟩ := tendsto_diagonalScale_to_cusp H hp z
        have hmem := (hfinite.subset hsub).isClosed.mem_of_tendsto
          (show Tendsto f atTop (𝓝 (ofCusp C)) from hC)
          (.of_forall fun n ↦ mem_range_self n)
        obtain ⟨n, hn⟩ := hmem
        cases hn
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact hpres hP n hn


theorem doubleCosetPointDivisor_cusp_support
    {Γ D D' : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] {g : PSL(2, ℝ)}
    (h : D ≤ Γ) [D.IsFiniteRelIndex Γ] (h' : D' ≤ Γ) [D'.IsFiniteRelIndex Γ]
    (hg : ConjAct.toConjAct g • D = D') (C : Γ.CuspOrbit) :
    (↑(doubleCosetPointDivisor h h' hg (.ofCusp C)).support : Set Γ.CompactifiedQuotient) ⊆
      range (ofCusp (Γ := Γ)) := by
  let : DiscreteTopology D := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  intro w hw
  change w ∈ (doubleCosetPointDivisor h h' hg (.ofCusp C)).support at hw
  rw [doubleCosetPointDivisor, mem_support_correspondencePointDivisor] at hw
  obtain ⟨y, ha, rfl⟩ := hw
  cases y with
  | ofQuotient q => cases ha
  | ofCusp c => exact ⟨_, rfl⟩


section ModularHecke

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (Δ : Subgroup (ZMod N)ˣ)
  (hg : ¬ p ∣ N)

local notation "G₀" => Analytic.projectiveGroup (gammaDelta N Δ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "Cusps" => range (ofCusp (Γ := G₀))

/-- The good-prime Hecke operator on formal divisors of the complex curve. -/
def divisorOperator : WeilDivisor X →+ WeilDivisor X :=
  (WeilDivisor.pushforward (secondProjection N p Δ hg)).comp
    (divisorPullback (firstProjection N p Δ))

omit [NeZero N] in
@[simp]
theorem divisorOperator_ofPoint (P : X) :
    divisorOperator N p Δ hg (WeilDivisor.ofPoint P) = pointDivisor N p Δ hg P := rfl

omit [NeZero N] in
theorem divisorOperator_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) :
    0 ≤ divisorOperator N p Δ hg D :=
  WeilDivisor.pushforward_nonneg (divisorPullback_nonneg hD _) _

omit [NeZero N] in
theorem pointDivisor_cusp_support (C : (G₀).CuspOrbit) :
    (↑(pointDivisor N p Δ hg (.ofCusp C)).support : Set X) ⊆ Cusps :=
  doubleCosetPointDivisor_cusp_support (projective_source_le N p Δ) (projective_target_le N p Δ)
    (projective_scale N p Δ (Fact.out : p.Prime).pos
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg)) C

/-- On the compactified complex modular curve, a point has finite forward Hecke orbit
exactly when it is a cusp. -/
theorem finite_forwardDivisorOrbit_iff_cusp (P : X) :
    (forwardDivisorOrbit (divisorOperator N p Δ hg) P).Finite ↔ P ∈ Cusps := by
  apply finite_forwardDivisorOrbit_iff_cusp_of_scaling (gammaDelta N Δ)
    (Fact.out : p.Prime).one_lt (divisorOperator N p Δ hg)
    (fun _ ↦ divisorOperator_nonneg N p Δ hg) (pointDivisor_cusp_support N p Δ hg)
  intro z
  exact (mem_support_doubleCosetPointDivisor_ofQuotient
    (projective_source_le N p Δ) (projective_target_le N p Δ)
    (projective_scale N p Δ (Fact.out : p.Prime).pos
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg)) z _).mpr ⟨1, by simp⟩

/-- A permutation satisfying the twisted Hecke identity preserves the cusps when
its iterated conjugates form a finite set and the Hecke correspondence is equivariant. -/
theorem mapsTo_cusps_of_twisted_hecke (σ u : Equiv.Perm X)
    (hσ : ∀ P, pointDivisor N p Δ hg (σ P) =
      WeilDivisor.pushforward σ (pointDivisor N p Δ hg P))
    (hu : ∀ P, pointDivisor N p Δ hg (u P) =
      WeilDivisor.pushforward (conjugateIterate σ u 1) (pointDivisor N p Δ hg P))
    (hconj : (range (conjugateIterate σ u)).Finite) :
    MapsTo u Cusps Cusps := by
  apply mapsTo_of_infinite_forwardDivisorOrbit (divisorOperator N p Δ hg)
    σ u hσ hu hconj (finite_range _)
  · rintro _ ⟨C, rfl⟩
    exact pointDivisor_cusp_support N p Δ hg C
  · intro P hP
    exact fun h => hP ((finite_forwardDivisorOrbit_iff_cusp N p Δ hg P).mp h)

end ModularHecke

end

end Paper60.Hecke
