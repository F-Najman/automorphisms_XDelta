import Paper60.NearHurwitzWork.Row39Orbit
import Paper60.SectionEight.CentralRamification

/-! # Square roots of a central involution

When eight divides the group order and the involution fixes ten points,
at least one of their stabilizers has order divisible by four. Cyclicity of
that stabilizer gives a square root fixing the same point.
-/

namespace Paper60.SectionEight.DiamondStabilizer

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Paper60.NearHurwitzWork MulAction
open scoped Manifold ContDiff

private theorem four_dvd_or_four_dvd {a b : ℕ} (h : 8 ∣ a * b) : 4 ∣ a ∨ 4 ∣ b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  change 2 ^ 3 ∣ a * b at h
  change 2 ^ 2 ∣ a ∨ 2 ^ 2 ∣ b
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero ha hb),
    Nat.factorization_mul ha hb, Finsupp.add_apply] at h
  rw [Nat.prime_two.pow_dvd_iff_le_factorization ha, Nat.prime_two.pow_dvd_iff_le_factorization hb]
  omega

private theorem exists_stabilizer (G Y : Type*) [Group G] [MulAction G Y] [Finite Y]
    (h8 : 8 ∣ Nat.card G) (hY : ¬ 4 ∣ Nat.card Y) :
    ∃ y : Y, 4 ∣ Nat.card (stabilizer G y) := by
  classical
  by_contra! h
  apply hY
  let := Fintype.ofFinite (orbitRel.Quotient G Y)
  rw [Nat.card_congr (selfEquivSigmaOrbits G Y), Nat.card_sigma]
  apply Finset.dvd_sum
  intro q _
  rw [← Nat.card_congr (orbitProdStabilizerEquivGroup G q.out), Nat.card_prod] at h8
  exact (four_dvd_or_four_dvd h8).resolve_right (h q.out)

private theorem square_root {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (w : G) (hw : orderOf w = 2) (h4 : 4 ∣ Nat.card G) :
    ∃ u : G, orderOf u = 4 ∧ u ^ 2 = w := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at h4
  have hc := IsCyclic.card_orderOf_eq_totient h4
  obtain ⟨u, hu⟩ := Finset.card_pos.mp ((show 0 < Nat.totient 4 by decide).trans_eq hc.symm)
  have hu' := Finset.mem_filter.mp hu |>.2
  refine ⟨u, hu', ?_⟩
  have h2 := IsCyclic.card_orderOf_eq_totient (show 2 ∣ Fintype.card G by omega)
  have hsq : orderOf (u ^ 2) = 2 := by
    rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) (by rw [hu']; decide), hu']
  exact Finset.card_le_one.mp (h2.trans_le (by decide)) _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)

private theorem cyclic_of_mapsTo {G K : Type*} [Group G] [Group K] (e : G ≃* K)
    (H : Subgroup G) (L : Subgroup K) (hL : IsCyclic L) (h : ∀ g ∈ H, e g ∈ L) :
    IsCyclic H := by
  let f := (e.toMonoidHom.comp H.subtype).codRestrict L fun g ↦ h g g.property
  exact isCyclic_of_injective f fun _ _ he ↦
    Subtype.ext (e.injective (congrArg Subtype.val he))

variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]

local notation "FX" => MeromorphicFunction X
local notation "A" => (FX ≃ₐ[ℂ] FX)
local notation "E" => IntermediateField.fixedField (⊤ : Subgroup A)
local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)

private theorem cyclic_place (P : Place ℂ FX) : IsCyclic (stabilizer (FX ≃ₐ[E] FX) P) := by
  have hFE := fixedField_isFunctionField (⊤ : Subgroup A)
  have hsep : Algebra.IsSeparable (P.restrict ℂ E).ResidueField P.ResidueField :=
    (Place.isSeparable_residueField_iff_of_degree_eq_one P (place_degree_eq_one P)
      ((P.restrict ℂ E).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)).mpr inferInstance
  have hcard := card_stabilizer_eq_ramificationIdx (⊤ : Subgroup A) P
  rw [Place.stabilizer_eq_decompositionSubgroup] at hcard ⊢
  have hcyc := CentralRamification.isCyclic_ramificationGroup_zero (⊤ : Subgroup A) P
  have htop : P.integers.inertiaSubgroup E = ⊤ :=
    Subgroup.eq_top_of_card_eq _ ((Place.card_inertiaSubgroup E P).trans hcard.symm)
  rwa [Place.ramificationGroup_zero, htop, Subgroup.topEquiv.isCyclic] at hcyc

/-- A subgroup of automorphisms fixing a common point of the compact surface
embeds into the cyclic stabilizer of its place. -/
theorem cyclic_of_fixed (H : Subgroup B) (x : X) (h : ∀ g ∈ H, g x = x) :
    IsCyclic H :=
  cyclic_of_mapsTo autGal H _ (cyclic_place (place x)) fun g hg ↦
    (autGal_mem_stabilizer_iff g x).mpr (h g hg)

/-- If eight divides the full automorphism order, a central involution
with ten fixed points is the square of an order-four automorphism fixing
one of those points. -/
theorem exists_four [Finite B] (w : B) (hw : orderOf w = 2) (hc : w ∈ Subgroup.center B)
    (hfix : Nat.card {x : X | w x = x} = 10) (h8 : 8 ∣ Nat.card B) :
    ∃ u : B, orderOf u = 4 ∧ u ^ 2 = w ∧ ∃ x, u x = x := by
  let Y := {x : X | w x = x}
  have hY : Nat.card Y = 10 := hfix
  let : Finite Y := Nat.finite_of_card_ne_zero (by omega)
  let : MulAction B Y := {
    smul := fun g x ↦ ⟨g x.val, by
      change (w * g) x.val = g x.val
      rw [← Subgroup.mem_center_iff.mp hc g, Diffeomorph.mul_apply, x.property]⟩
    one_smul := fun _ ↦ rfl
    mul_smul := fun _ _ _ ↦ rfl }
  obtain ⟨x, h4⟩ := exists_stabilizer B Y h8 (by omega)
  have fixed (g : B) (hg : g ∈ stabilizer B x) : g x.val = x.val :=
    congrArg Subtype.val (mem_stabilizer_iff.mp hg)
  let := cyclic_of_fixed (stabilizer B x) x.val fixed
  let v : stabilizer B x := ⟨w, mem_stabilizer_iff.mpr (Subtype.ext x.property)⟩
  have hv : orderOf v = 2 := (Subgroup.orderOf_coe v).symm.trans hw
  obtain ⟨u, hu, he⟩ := square_root v hv h4
  exact ⟨u, (Subgroup.orderOf_coe u).trans hu, congrArg Subtype.val he, x.val, fixed u u.property⟩

end Paper60.SectionEight.DiamondStabilizer
