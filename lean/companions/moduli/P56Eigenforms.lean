import P41Basis
import P56Modular

/-! Eigenbasis versions of both results. No normalization is required
of the eigenvectors. The numbers aᵢ(n) are their Hecke eigenvalues. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Criterion

open Paper60.OggPort Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.Weighted
open Paper60.OneCorrespondence Paper60.SectionThree
open TauCeti.RiemannSurface
open scoped MatrixGroups Manifold Classical

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "X" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open NeronModelInfra
variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver Arithmetic.base R.model.toBase

open Paper60.CMComparison Paper60.SectionSeven AlgebraicGeometry
open IndependentWork.HeckeInclusion TauCeti
variable {J : Type*} [Fintype J] {b : Module.Basis J ℂ (SH (gammaDelta N Δ))} {a : J → ℕ → ℂ}

/-- The non-CM eigenvectors are exactly the remaining basis vectors. -/
theorem basis_partition (hb : Basis.Good Δ b a) (i : J) :
    b i ∈ nonCMSubspace Δ ↔ b i ∉ cmSubspaceDelta N Δ := by
  obtain ⟨_,_,hc,hn⟩ := Basis.match_oldforms hb
  exact (hn i).trans (not_congr (hc i)).symm

/-- All three sums in the chosen simultaneous eigenbasis. -/
def EigenTests (b : Module.Basis J ℂ (SH (gammaDelta N Δ))) (a : J → ℕ → ℂ) (ℓ g : ℕ) : Prop :=
  Alternatives Δ ℓ g (∑ i, ‖a i ℓ‖ ^ 2)
    (∑ i : {i // b i ∈ cmSubspaceDelta N Δ}, ‖a i.val ℓ‖ ^ 2)
    (∑ i : {i // b i ∈ nonCMSubspace Δ}, ‖a i.val ℓ‖ ^ 2)

variable {ℓ : ℕ} [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

include hg in
theorem tests_basis (hb : Basis.Good Δ b a) :
    Tests Δ ℓ ↔ EigenTests b a ℓ (Module.finrank ℂ (cmSubspaceDelta N Δ)) := by
  obtain ⟨ht,hc,hn⟩ := Basis.norms hb ℓ hg
  rw [EigenTests, ht, hc, hn]
  rfl

variable (I : PicModel ↥(xHFunctionFieldBar N Δ)) (A : CMOperator Δ)
    (C : Factor I.fourier A.op) (g : ℕ) [SmoothOfRelativeDimension g C.b]

include hg I A C in
theorem tests_basis_geometric (hb : Basis.AllGood Δ b a) :
    Tests Δ ℓ ↔ EigenTests b a ℓ g := by
  obtain ⟨ht,hc,hn⟩ := Basis.norms hb.good ℓ hg
  rw [EigenTests, ht, hc, hn]
  exact tests_geometric I A C g

include I A C in
theorem admits_basis_geometric (hb : Basis.AllGood Δ b a) :
    AdmitsPrime Δ ↔ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ N ∧ EigenTests b a p g := by
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  exact and_congr_right (fun h => tests_basis_geometric h I A C g hb)

variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)

include I A C hs in
/-- Proposition 4.1 with the geometric CM dimension and the three
eigenbasis sums. The same geometric automorphism and lift act on every point. -/
theorem proposition41_basis (hb : Basis.AllGood Δ b a) (h : EigenTests b a ℓ g)
    (u : CurveAut R) (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg) (x : Pt) :
    onPoints R ℓ (Finsupp.single (points R u x) 1) =
      Finsupp.mapDomain (points R (conjugate R σ u)) (onPoints R ℓ (Finsupp.single x 1)) := by
  rw [conjugate_points]
  exact proposition41 R hg hs ((tests_basis_geometric hg I A C g hb).mpr h) u σ hσ x

include I A C hs in
/-- Theorem 5.6 using the same basis for all three tests. -/
theorem theorem56_basis (hb : Basis.AllGood Δ b a)
    (h : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ N ∧ EigenTests b a p g) :
    (∀ (ι : Qbar →ₐ[ℚ] ℂ) (u : CurveAut R), Modular R ι u) ∧
      ∀ v : Analytic.Aut ΓΔ, Analytic.IsModular v :=
  theorem56_statement R hs ((admits_basis_geometric I A C g hb).mpr h)

end
end Paper60.Criterion
