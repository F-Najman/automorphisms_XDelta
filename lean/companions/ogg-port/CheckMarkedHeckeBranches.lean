import HeckeReturns
import CheckMarkedHeckeGerm
import Paper60.AutomorphismLiftingWork.HalfPlaneAut
import TauCeti.Analysis.Complex.Fuchsian.Ramification

/-! The good-prime correspondence has uniformly finitely many matrix branches at every iterate.
A branch obtained by iterating the diagonal representative eventually reaches a point with
trivial stabilizer. -/

namespace Paper60.MarkedHecke

open Function Set Filter MulAction Matrix Paper60.Hecke Paper60.GonalityBridge
open Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
open scoped MatrixGroups OnePoint Manifold UpperHalfPlane Pointwise Topology

noncomputable section

/-- The upper half-plane projection to the compactified quotient. -/
def projection (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) : Γ.CompactifiedQuotient :=
  ofQuotient (Quotient.mk'' z)

theorem projection_smul {Γ : Subgroup PSL(2, ℝ)} (γ : Γ) (z : ℍ) :
    projection Γ (γ • z) = projection Γ z :=
  congrArg ofQuotient (Quotient.sound (orbitRel_apply.mpr (mem_orbit z γ)))

theorem mdifferentiable_projection (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (projection Γ) :=
  mdifferentiable_ofQuotient.comp (mdifferentiable_quotientMk Γ)

theorem isOpenMap_projection (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    IsOpenMap (projection Γ) :=
  isOpenMap_ofQuotient.comp isOpenMap_quotient_mk'_mul

theorem localMultiplicity_projection (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (z : ℍ) :
    RiemannSurface.localMultiplicity (projection Γ) z = Nat.card (stabilizer Γ z) := by
  have h : RiemannSurface.localMultiplicity (ofQuotient (Γ := Γ)) (Quotient.mk'' z) = 1 :=
    (RiemannSurface.localMultiplicity_eq_one_iff (.of_forall mdifferentiable_ofQuotient)).mpr
      ⟨univ, univ_mem, ofQuotient_injective.injOn⟩
  change RiemannSurface.localMultiplicity
    (ofQuotient ∘ Quotient.mk (orbitRel Γ ℍ)) z = _
  rw [RiemannSurface.localMultiplicity_comp_of_eventually_mdifferentiableAt
      (.of_forall mdifferentiable_ofQuotient) (.of_forall (mdifferentiable_quotientMk Γ)),
    h, one_mul, Subgroup.localMultiplicity_quotientMk]

private theorem finite_doubleCoset_branches {Γ D D' : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ] {g : PSL(2, ℝ)} (h : D ≤ Γ) [D.IsFiniteRelIndex Γ]
    (h' : D' ≤ Γ) [D'.IsFiniteRelIndex Γ] (hg : ConjAct.toConjAct g • D = D') :
    ∃ B : Set PSL(2, ℝ), B.Finite ∧ ∀ z x,
      x ∈ (doubleCosetPointDivisor h h' hg (projection Γ z)).support →
      x ∈ (fun b : PSL(2, ℝ) ↦ projection Γ (b • z)) '' B := by
  let Q := Γ ⧸ D.subgroupOf Γ
  let rep : Q → PSL(2, ℝ) := fun c ↦ g * ((c.out : Γ) : PSL(2, ℝ))⁻¹
  refine ⟨range rep, finite_range _, ?_⟩
  intro z x hx
  obtain ⟨γ, rfl⟩ := (mem_support_doubleCosetPointDivisor_ofQuotient h h' hg z x).mp hx
  let c : Q := Quotient.mk'' γ⁻¹
  let r : PSL(2, ℝ) := (c.out : Γ)
  have heq : (Quotient.mk'' γ⁻¹ : Q) = Quotient.mk'' c.out := (Quotient.out_eq c).symm
  have hd : (γ : PSL(2, ℝ)) * r ∈ D := by
    have hh := QuotientGroup.leftRel_apply.mp (Quotient.exact heq)
    change ((γ⁻¹ : Γ)⁻¹ : PSL(2, ℝ)) * r ∈ D at hh
    simpa only [Subgroup.coe_inv, inv_inv] using hh
  have hd' : g * ((γ : PSL(2, ℝ)) * r) * g⁻¹ ∈ Γ := by
    apply h'
    rw [← hg]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hd
  refine ⟨rep c, mem_range_self c, ?_⟩
  have he : (g * ((γ : PSL(2, ℝ)) * r) * g⁻¹) * rep c = g * γ := by
    change (g * ((γ : PSL(2, ℝ)) * r) * g⁻¹) * (g * r⁻¹) = g * γ
    group
  change projection Γ (rep c • z) = projection Γ (g • (γ • z))
  calc
    _ = projection Γ ((⟨_, hd'⟩ : Γ) • (rep c • z)) := (projection_smul _ _).symm
    _ = _ := by
      rw [Subgroup.mk_smul, ← mul_smul, he, mul_smul]
      rfl

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (Δ : Subgroup (ZMod N)ˣ)
  (hg : ¬ p ∣ N)

local notation "Γ" => Analytic.projectiveGroup (gammaDelta N Δ)
local notation "T" => divisorOperator N p Δ hg
local notation "q" => projection Γ
local notation "X" => Analytic.Curve (gammaDelta N Δ)

omit [NeZero N] in
/-- For each length, a finite family of projective matrices gives all the support points
over every representative in the upper half-plane. -/
theorem finite_iterate_branches (n : ℕ) :
    ∃ B : Set PSL(2, ℝ), B.Finite ∧ ∀ z x,
      x ∈ ((T^[n]) (WeilDivisor.ofPoint (q z))).support →
      x ∈ (fun b : PSL(2, ℝ) ↦ q (b • z)) '' B := by
  obtain ⟨S, hS, hstep⟩ := finite_doubleCoset_branches
    (projective_source_le N p Δ) (projective_target_le N p Δ)
    (projective_scale N p Δ (Fact.out : p.Prime).pos
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg))
  induction n with
  | zero =>
    refine ⟨{1}, finite_singleton 1, fun z x hx ↦ ⟨1, mem_singleton 1, ?_⟩⟩
    have h : x = q z := by simpa [WeilDivisor.support_ofPoint] using hx
    simpa using h.symm
  | succ n ih =>
    obtain ⟨B, hB, hprev⟩ := ih
    refine ⟨S * B, hS.mul hB, fun z x hx ↦ ?_⟩
    let V : Set X := (fun b : PSL(2, ℝ) ↦ q (b • z)) '' (S * B)
    let W : Set X := (fun b : PSL(2, ℝ) ↦ q (b • z)) '' B
    have hW : (↑((T^[n]) (WeilDivisor.ofPoint (q z))).support : Set X) ⊆ W :=
      fun x hx ↦ hprev z x hx
    have hv (y : X) (hy : y ∈ W) :
        (↑(T (WeilDivisor.ofPoint y)).support : Set X) ⊆ V := by
      obtain ⟨b, hb, rfl⟩ := hy
      intro x hx
      obtain ⟨a, ha, rfl⟩ := hstep (b • z) x hx
      exact ⟨a * b, mul_mem_mul ha hb, by simp only [mul_smul]⟩
    -- Apply the support bound for an additive divisor map to a divisor first restricted to W.
    have hmap : ∀ D : WeilDivisor X, (↑D.support : Set X) ⊆ W →
        (↑(T D).support : Set X) ⊆ V := by
      intro D hD
      let U := (Finsupp.supported ℤ ℤ V).toAddSubgroup
      have hgen : AddSubgroup.closure (WeilDivisor.ofPoint '' W) ≤ U.comap T := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨y, hy, rfl⟩
        exact (Finsupp.mem_supported (R := ℤ) _).mpr (hv y hy)
      exact (Finsupp.mem_supported (R := ℤ) _).mp
        (hgen (WeilDivisor.mem_closure_ofPoint_image_of_support_subset hD))
    rw [Function.iterate_succ_apply'] at hx
    exact hmap _ hW hx

omit [NeZero N] in
/-- Powers of the diagonal representative supply one explicit branch of each iterate. -/
theorem diagonal_mem_support_iterate (z : ℍ) (n : ℕ) :
    q (diagonalScale p ^ n • z) ∈ ((T^[n]) (WeilDivisor.ofPoint (q z))).support := by
  induction n with
  | zero => simp [WeilDivisor.support_ofPoint]
  | succ n ih =>
    rw [pow_succ', mul_smul]
    apply mem_support_iterate_add T
      (fun P ↦ divisorOperator_nonneg N p Δ hg (WeilDivisor.ofPoint_nonneg P)) ih
    simp only [Function.iterate_one, divisorOperator_ofPoint]
    exact (mem_support_doubleCosetPointDivisor_ofQuotient
      (projective_source_le N p Δ) (projective_target_le N p Δ)
      (projective_scale N p Δ (Fact.out : p.Prime).pos
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg)) _ _).mpr ⟨1, by simp [projection]⟩

end
end Paper60.MarkedHecke
