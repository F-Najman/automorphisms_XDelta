import CheckMarkedHeckeBranches
import Paper60.AutomorphismLiftingWork.OrbifoldLift
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite

/-! The geometric implication of the weighted Hecke identities in §5.

At an interior point represented by `z`, a sufficiently long diagonal branch reaches a point
with trivial stabilizer. Its second projection then has a local holomorphic inverse, so the
branch is locally a graph over the second coordinate. The graph's first projection has
multiplicity equal to the stabilizer order at `z`. The twisted identities send this germ into
the finitely many matrix branches above the image point. The identity theorem picks one
branch and multiplicativity forces divisibility of the two stabilizer orders. Applying the
same argument to the inverse automorphism gives equality. -/

namespace Paper60.MarkedHecke

open Function Set Filter MulAction Matrix Paper60.Hecke Paper60.GonalityBridge
open Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
open TauCeti.RiemannSurface
open scoped MatrixGroups OnePoint Manifold UpperHalfPlane Pointwise Topology

noncomputable section

private theorem localMultiplicity_eq_one_of_injective {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) 1 Z] {f : Y → Z} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hinj : Injective f) (y : Y) : localMultiplicity f y = 1 :=
  (localMultiplicity_eq_one_iff (.of_forall hf)).mpr ⟨univ, univ_mem, hinj.injOn⟩

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (Δ : Subgroup (ZMod N)ˣ)
  (hg : ¬ p ∣ N)

local notation "Γ" => Analytic.projectiveGroup (gammaDelta N Δ)
local notation "T" => divisorOperator N p Δ hg
local notation "q" => projection Γ
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "Aut" => Analytic.Aut (gammaDelta N Δ)

private theorem exists_regular_diagonal_iterate (z : ℍ) :
    ∃ n : ℕ, stabilizer Γ (diagonalScale p ^ n • z) = ⊥ := by
  let : CompactSpace X :=
    (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  obtain ⟨C, hC⟩ := tendsto_diagonalScale_to_cusp (gammaDelta N Δ)
    (Fact.out : p.Prime).one_lt z
  let E : Set X := ofQuotient '' (Γ).ellipticOrbits
  have hE : E.Finite := (finite_ellipticOrbits Γ).image _
  have hCE : ofCusp C ∈ Eᶜ := by
    rintro ⟨x, _, hx⟩
    cases hx
  obtain ⟨n, hn⟩ := (hC.eventually (hE.isClosed.isOpen_compl.mem_nhds hCE)).exists
  have hne : (Quotient.mk'' (diagonalScale p ^ n • z) :
      orbitRel.Quotient Γ ℍ) ∉ (Γ).ellipticOrbits := fun hc ↦ hn ⟨_, hc, rfl⟩
  exact ⟨n, (mem_freeLocus Γ ℍ).mp
    (not_not.mp (fun h ↦ hne ((quotientMk_mem_ellipticOrbits_iff Γ _).mpr h)))⟩

/-- An iterated correspondence identity evaluated on point divisors of the compact curve. -/
def IterateIdentity (u : Aut) (v : ℕ → Aut) : Prop :=
  ∀ n P, (T^[n]) (WeilDivisor.ofPoint (u P)) =
    WeilDivisor.pushforward (v n) ((T^[n]) (WeilDivisor.ofPoint P))

/-- The weaker assertion that the underlying supports correspond. -/
def IterateSupport (u : Aut) (v : ℕ → Aut) : Prop :=
  ∀ n P Q, Q ∈ ((T^[n]) (WeilDivisor.ofPoint P)).support ↔
    v n Q ∈ ((T^[n]) (WeilDivisor.ofPoint (u P))).support

omit [NeZero N] in
theorem IterateIdentity.support {u : Aut} {v : ℕ → Aut}
    (h : IterateIdentity N p Δ hg u v) : IterateSupport N p Δ hg u v := by
  classical
  intro n P Q
  have hinj : Injective ((v n) : X → X) := (v n).injective
  rw [h n P, WeilDivisor.pushforward_apply, Finsupp.mapDomain_support_of_injective hinj,
    Finset.mem_image]
  simp only [hinj.eq_iff, exists_eq_right]

private theorem stabilizer_order_dvd_of_iterateSupport (u : Aut) (v : ℕ → Aut)
    (h : IterateSupport N p Δ hg u v) (z w : ℍ) (huw : u (q z) = q w) :
    Nat.card (stabilizer Γ z) ∣ Nat.card (stabilizer Γ w) := by
  classical
  obtain ⟨n, hn⟩ := exists_regular_diagonal_iterate N p Δ z
  obtain ⟨S, hS, hbranches⟩ := finite_iterate_branches N p Δ hg n
  let : Finite S := hS.to_subtype
  let a := diagonalScale p ^ n
  let A : ℍ → X := u ∘ q
  let B : ℍ → X := (v n) ∘ q ∘ (fun t : ℍ ↦ a • t)
  let D : S → ℍ → X := fun b t ↦ q ((b : PSL(2, ℝ)) • t)
  have hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u := u.mdifferentiable (by simp)
  have hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (v n) := (v n).mdifferentiable (by simp)
  have hB : localMultiplicity B z = 1 := by
    dsimp only [B]
    rw [localMultiplicity_comp_of_eventually_mdifferentiableAt (.of_forall hv)
      (.of_forall ((mdifferentiable_projection Γ).comp (HalfPlaneAut.mdifferentiable_psl_smul a))),
      localMultiplicity_comp_of_eventually_mdifferentiableAt (.of_forall (mdifferentiable_projection Γ))
        (.of_forall (HalfPlaneAut.mdifferentiable_psl_smul a)), localMultiplicity_projection,
      localMultiplicity_eq_one_of_injective hv (show Injective ((v n) : X → X) from (v n).injective),
      localMultiplicity_eq_one_of_injective (HalfPlaneAut.mdifferentiable_psl_smul a) (MulAction.injective a),
      hn]
    simp
  have hdiv := localMultiplicity_dvd_of_branches (A := A) (B := B) (C := q) (D := D)
    (hu.comp (mdifferentiable_projection Γ))
    (hv.comp ((mdifferentiable_projection Γ).comp (HalfPlaneAut.mdifferentiable_psl_smul a)))
    (mdifferentiable_projection Γ)
    (fun b ↦ (mdifferentiable_projection Γ).comp (HalfPlaneAut.mdifferentiable_psl_smul b))
    huw hB (u.toHomeomorph.isOpenMap.comp (isOpenMap_projection Γ)) (by
      intro t s hts
      change u (q t) = q s at hts
      have hh := diagonal_mem_support_iterate N p Δ hg t n
      have hb : B t ∈ ((T^[n]) (WeilDivisor.ofPoint (q s))).support := by
        rw [← hts]
        exact (h n (q t) _).mp hh
      obtain ⟨b, hb', hb''⟩ := hbranches s (B t) hb
      exact ⟨⟨b, hb'⟩, hb''.symm⟩)
  dsimp only [A] at hdiv
  rwa [localMultiplicity_comp_of_eventually_mdifferentiableAt (.of_forall hu)
    (.of_forall (mdifferentiable_projection Γ)),
    localMultiplicity_eq_one_of_injective hu (show Injective (u : X → X) from u.injective), one_mul,
    localMultiplicity_projection, localMultiplicity_projection] at hdiv

/-- The good-prime Hecke support identities for all iterates force preservation of the
orders of all interior stabilizers. -/
theorem preserves_orders_of_iterateSupport (u : Aut) (v : ℕ → Aut)
    (h : IterateSupport N p Δ hg u v) (z w : ℍ) (huw : u (q z) = q w) :
    Nat.card (stabilizer Γ z) = Nat.card (stabilizer Γ w) := by
  have hsymm : IterateSupport N p Δ hg u.symm (fun n ↦ (v n).symm) := by
    intro n P Q
    simpa only [Diffeomorph.apply_symm_apply] using (h n (u.symm P) ((v n).symm Q)).symm
  exact Nat.dvd_antisymm (stabilizer_order_dvd_of_iterateSupport N p Δ hg u v h z w huw)
    (stabilizer_order_dvd_of_iterateSupport N p Δ hg u.symm _ hsymm w z
      (by rw [← huw, Diffeomorph.symm_apply_apply]))

/-- The good-prime Hecke support identities for all iterates force a permutation of the cusps.
The cusp set bounds the support sizes of all iterates at any cusp, whereas those sizes are
unbounded for an interior point. -/
theorem preserves_cusps_of_iterateSupport (u : Aut) (v : ℕ → Aut)
    (h : IterateSupport N p Δ hg u v) :
    ∀ P : X, (∃ c, u P = ofCusp c) ↔ (∃ c, P = ofCusp c) := by
  classical
  let S : Set X := range (ofCusp : (Γ).CuspOrbit → X)
  have hS : S.Finite := finite_range _
  have hclosed (P : X) (hP : P ∈ S) : (↑(T (WeilDivisor.ofPoint P)).support : Set X) ⊆ S := by
    obtain ⟨C, rfl⟩ := hP
    exact pointDivisor_cusp_support N p Δ hg C
  have hmaps : MapsTo u S S := by
    intro P hP
    by_contra huP
    obtain ⟨n, hn⟩ := exists_lt_support_card_iterate_divisorOperator N p Δ hg (u P) huP
      hS.toFinset.card
    have hs (m : ℕ) : (↑((T^[m]) (WeilDivisor.ofPoint P)).support : Set X) ⊆ S := by
      induction m with
      | zero => simpa [WeilDivisor.support_ofPoint] using hP
      | succ m hm =>
        rw [Function.iterate_succ_apply']
        exact support_subset_of_forwardClosed T S hclosed hm
    have hbound : ((T^[n]) (WeilDivisor.ofPoint P)).support.card ≤ hS.toFinset.card :=
      Finset.card_le_card fun _ hQ ↦ hS.mem_toFinset.mpr (hs n hQ)
    have hle : ((T^[n]) (WeilDivisor.ofPoint (u P))).support.card ≤
        ((T^[n]) (WeilDivisor.ofPoint P)).support.card := by
      refine Finset.card_le_card_of_injOn ((v n).symm : X → X) (fun Q hQ => ?_)
        (v n).symm.injective.injOn
      exact (h n P _).mpr (by rw [Diffeomorph.apply_symm_apply]; exact hQ)
    exact (not_lt_of_ge (hle.trans hbound)) hn
  have hbij := (hS.injOn_iff_bijOn_of_mapsTo hmaps).mp u.injective.injOn
  intro P
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨Q, hQ, hPQ⟩ := hbij.surjOn (show u P ∈ S from ⟨C, hC.symm⟩)
    obtain ⟨Q', hQ'⟩ := hQ
    exact ⟨Q', ((u.injective hPQ).symm.trans hQ'.symm)⟩
  · rintro ⟨C, hC⟩
    obtain ⟨C', hC'⟩ := hmaps (show P ∈ S from ⟨C, hC.symm⟩)
    exact ⟨C', hC'.symm⟩

/-- Support identities alone suffice for the orbifold lifting argument. -/
theorem modular_of_iterateSupport (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (u : Aut) (v : ℕ → Aut) (h : IterateSupport N p Δ hg u v) :
    Analytic.IsModular u :=
  modular_of_preserves_cusps_and_orders N Δ hs u
    (preserves_cusps_of_iterateSupport N p Δ hg u v h)
    (preserves_orders_of_iterateSupport N p Δ hg u v h)

theorem preserves_orders_of_iterateIdentity (u : Aut) (v : ℕ → Aut)
    (h : IterateIdentity N p Δ hg u v) (z w : ℍ) (huw : u (q z) = q w) :
    Nat.card (stabilizer Γ z) = Nat.card (stabilizer Γ w) :=
  preserves_orders_of_iterateSupport N p Δ hg u v (h.support N p Δ hg) z w huw

theorem preserves_cusps_of_iterateIdentity (u : Aut) (v : ℕ → Aut)
    (h : IterateIdentity N p Δ hg u v) :
    ∀ P : X, (∃ c, u P = ofCusp c) ↔ (∃ c, P = ofCusp c) :=
  preserves_cusps_of_iterateSupport N p Δ hg u v (h.support N p Δ hg)

/-- The weighted point-divisor identities for all iterates imply modularity on the actual
compactified analytic intermediate curve. -/
theorem modular_of_iterateIdentity (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (u : Aut) (v : ℕ → Aut) (h : IterateIdentity N p Δ hg u v) :
    Analytic.IsModular u :=
  modular_of_preserves_cusps_and_orders N Δ hs u
    (preserves_cusps_of_iterateIdentity N p Δ hg u v h)
    (preserves_orders_of_iterateIdentity N p Δ hg u v h)

#print axioms modular_of_iterateSupport
#print axioms localMultiplicity_dvd_of_branches
#print axioms finite_iterate_branches
#print axioms diagonal_mem_support_iterate
#print axioms preserves_orders_of_iterateIdentity
#print axioms preserves_cusps_of_iterateIdentity
#print axioms modular_of_iterateIdentity

end
end Paper60.MarkedHecke
