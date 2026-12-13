import Paper60.NearHurwitzWork.Exclude
import Paper60.NearHurwitzWork.GapChecks
import TauCeti.FieldTheory.FunctionField.Place.Extension.RamificationGroup
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.RingTheory.LocalRing.RamificationGroup.Graded

/-! # Cyclic ramification groups for the compact curves

Generalize the characteristic-zero inertia argument of `Exceptional37Work.CoverLefschetz`
to an arbitrary compact Riemann surface. A stabilizer of prescribed size gives an
element of exactly that order in the full analytic automorphism group. -/

namespace Paper60.SectionEight.CentralRamification

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open scoped Manifold ContDiff

variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

local notation "FX" => MeromorphicFunction X
local notation "A" => (FX ≃ₐ[ℂ] FX)

section Inertia
variable (G : Subgroup (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)) [Finite G]
local notation "E" => (IntermediateField.fixedField G)

/-- **Inertia groups are cyclic** (characteristic zero, residue field `ℂ`). -/
private theorem isCyclic_ramificationGroup_zero (P : Place ℂ FX) :
    IsCyclic (Place.ramificationGroup E P 0) := by
  have hFE := fixedField_isFunctionField G
  have hsep : Algebra.IsSeparable (P.restrict ℂ E).ResidueField P.ResidueField :=
    (Place.isSeparable_residueField_iff_of_degree_eq_one P (place_degree_eq_one P)
      ((P.restrict ℂ E).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)).mpr inferInstance
  have key : ∀ H B : Subgroup (P.integers.decompositionSubgroup E),
      H = IsLocalRing.ramificationGroup _ P.integers 0 →
      B = IsLocalRing.ramificationGroup _ P.integers 1 → ∀ [Finite H] [(B.subgroupOf H).Normal],
      IsCyclic (H ⧸ B.subgroupOf H) := by
    rintro H B rfl rfl _ _
    exact IsLocalRing.isCyclic_ramificationGroupGraded_zero (P.restrict ℂ E).integers
  have hc : IsCyclic (Place.ramificationGroup E P 0 ⧸
      (Place.ramificationGroup E P 1).subgroupOf (Place.ramificationGroup E P 0)) :=
    key _ _ (Place.ramificationGroup_def E P 0) (Place.ramificationGroup_def E P 1)
  have : CharZero P.ResidueField := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have : Finite (Place.ramificationGroup E P 1) :=
    Finite.of_injective (fun g : Place.ramificationGroup E P 1 ↦
      ((g : P.integers.decompositionSubgroup E) : FX ≃ₐ[E] FX))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
  have h1 := Place.ramificationGroup_one_eq_bot E P
  refine isCyclic_of_injective (QuotientGroup.mk'
    ((Place.ramificationGroup E P 1).subgroupOf (Place.ramificationGroup E P 0))) ?_
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', h1, Subgroup.bot_subgroupOf]

/-- The order of a generator of inertia is realized by a biholomorphism of the curve. -/
theorem exists_order_ramificationIdx (P : Place ℂ FX) :
    ∃ u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X, orderOf u = Place.ramificationIdx (IntermediateField.fixedField G) P := by
  have hFE := fixedField_isFunctionField G
  have hsep : Algebra.IsSeparable (P.restrict ℂ E).ResidueField P.ResidueField :=
    (Place.isSeparable_residueField_iff_of_degree_eq_one P (place_degree_eq_one P)
      ((P.restrict ℂ E).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)).mpr inferInstance
  have hcyc := isCyclic_ramificationGroup_zero G P
  have hcard : Nat.card (Place.ramificationGroup E P 0) = Place.ramificationIdx E P := by
    rw [Place.ramificationGroup_zero]
    exact Place.card_inertiaSubgroup E P
  have : Finite (Place.ramificationGroup E P 0) :=
    Finite.of_injective (fun g : Place.ramificationGroup E P 0 ↦
      ((g : P.integers.decompositionSubgroup E) : FX ≃ₐ[E] FX))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Place.ramificationGroup E P 0)
  let σ : FX ≃ₐ[E] FX := (τ : P.integers.decompositionSubgroup E)
  refine ⟨autField.symm ((galEquiv G σ : G) : A), ?_⟩
  rw [MulEquiv.orderOf_eq, Subgroup.orderOf_coe, MulEquiv.orderOf_eq]
  dsimp only [σ]
  rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hτ, hcard]

end Inertia

open Paper60.NearHurwitzWork

/-- At genus five, an order-six element with a fixed point in a group of order 72
forces a stabilizer of order 18 by the signature (2,3,18). -/
theorem order_eighteen_of_seventy_two [Finite A]
    (hcard : Nat.card A = 72) (hg : 2 * (genus ℂ FX : ℚ) - 2 = 8)
    (u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (hu : orderOf u = 6) (x : X) (hx : u x = x) :
    ∃ s : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X, orderOf s = 18 := by
  obtain ⟨e, -, he, hm⟩ := branch_mem (X := X) (K := 8) (n := 72) [2,3,18]
    [2,3,4,6,8,9,12,18,24,36,72] (mem_of_bounded (by decide) (by decide +kernel))
    (by decide +kernel) (by decide) (by decide) (by decide) hcard hg
  have hd := dvd_ramificationIdx_of_fixed u x hx
  rw [hu] at hd
  have hpos : 0 < Place.ramificationIdx (IntermediateField.fixedField (⊤ : Subgroup A))
      (place x) := by
    rw [← card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have hm' := he _ (hm (place x) (lt_of_lt_of_le (by decide : 1 < 6) (Nat.le_of_dvd hpos hd)))
  have heq : ∀ m ∈ ([2,3,18] : List ℕ), 6 ∣ m → m = 18 := by decide
  obtain ⟨s, hs⟩ := exists_order_ramificationIdx (⊤ : Subgroup A) (place x)
  exact ⟨s, hs.trans (heq _ hm' hd)⟩

/-- The possible triples of branch indices in order 120 or 168 have no entry
divisible by six. -/
theorem not_120_or_168 [Finite A] (hg : 2 * (genus ℂ FX : ℚ) - 2 = 8)
    (u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (hu : orderOf u = 6) (x : X) (hx : u x = x) :
    Nat.card A ≠ 120 ∧ Nat.card A ≠ 168 := by
  constructor
  · exact card_ne_of_fixed (X := X) (K := 8) [2,3,10] [2,3,4,5,6,8,10,12,15,20,24,30,40,60,120]
      (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)
      (by decide) (by decide) (by decide) hg u x hx (by rw [hu]; decide) (by rw [hu]; decide)
  · exact card_ne_of_nil (X := X) (K := 8) [2,3,4,6,7,8,12,14,21,24,28,42,56,84,168]
      (mem_of_bounded (by decide) (by decide +kernel)) (by decide +kernel)
      (by decide) (by decide) (by decide) hg

end Paper60.SectionEight.CentralRamification
