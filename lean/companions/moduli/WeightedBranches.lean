import CheckPaper60DiamondNormalization
import CheckMarkedCorrespondence

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weighted

/-- Analytic interior points remember exactly the original integral orbits. -/
def projectOrbit (H : Subgroup SL(2, ℤ)) :
    orbitRel.Quotient H ℍ → Analytic.Curve H :=
  Quotient.lift (fun z => ofQuotient (Γ := Analytic.projectiveGroup H) (Quotient.mk'' z))
    (fun z w h => by
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
      exact congrArg ofQuotient (Quotient.sound
        (H.orbitRel_map_sl2zToPSL2R_iff.mpr ⟨g.val, g.property, hg⟩)))

theorem projectOrbit_injective (H : Subgroup SL(2, ℤ)) :
    Function.Injective (projectOrbit H) := by
  intro u v
  induction u using Quotient.inductionOn' with
  | h z =>
    induction v using Quotient.inductionOn' with
    | h w =>
      intro e
      obtain ⟨g, hg, he⟩ := H.orbitRel_map_sl2zToPSL2R_iff.mp
        (Quotient.exact (ofQuotient_injective e))
      exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨⟨g, hg⟩, he⟩))

private theorem stabilizer_card {H : Subgroup SL(2, ℤ)} (h : -1 ∈ H) (z : ℍ) :
    Nat.card (stabilizer H z) = 2 * Nat.card (stabilizer (Analytic.projectiveGroup H) z) := by
  have ht := TauCeti.card_stabilizer_eq_card_ker_mul_card_stabilizer
    (sl2zToPSL2R.subgroupMap H) (MonoidHom.subgroupMap_surjective _ _) z
    (fun g => UpperHalfPlane.sl2zToPSL2R_smul g z)
  rwa [Subgroup.ker_subgroupMap, sl2zToPSL2R_ker, (card_center_subgroupOf_eq_two_iff H).mpr h] at ht

/-- Left cosets. A representative g gives the translate g⁻¹z. -/
abbrev Branch (N ℓ : ℕ) (Δ : Subgroup (ZMod N)ˣ) :=
  gammaDelta N Δ ⧸ (sourceGroup N ℓ Δ).subgroupOf (gammaDelta N Δ)

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ
local notation "Γs" => sourceGroup N ℓ Δ
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "S" => Analytic.projectiveGroup Γs

local notation "Y" => Subgroup.CompactifiedQuotient S
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))
local notation "qS" => (fun τ : ℍ => ofQuotient (Γ := S) (Quotient.mk'' τ))

omit [NeZero N] [Fact ℓ.Prime] in
theorem card_branch (hg : ¬ ℓ ∣ N) (hp : ℓ.Prime) :
    Nat.card (Branch N ℓ Δ) = ℓ + 1 := by
  rw [← Subgroup.index_eq_card]
  exact source_relIndex N ℓ Δ hp hg

def branch (z : ℍ) (c : Branch N ℓ Δ) : Y :=
  projectOrbit Γs (orbitOfCosetTranslate z c)

omit [NeZero N] [Fact ℓ.Prime] in
theorem branch_mk (z : ℍ) (g : ΓΔ) :
    branch z (g : Branch N ℓ Δ) = qS ((g : SL(2, ℤ))⁻¹ • z) := by
  rw [branch, orbitOfCosetTranslate_mk]
  rfl

omit [NeZero N] [Fact ℓ.Prime] in
theorem branch_eq_iff (z : ℍ) (c d : Branch N ℓ Δ) :
    branch z c = branch z d ↔ c ∈ orbit (stabilizer ΓΔ z) d := by
  rw [branch, branch, (projectOrbit_injective Γs).eq_iff,
    TauCeti.orbitOfCosetTranslate_eq_iff (show Γs ≤ ΓΔ from inf_le_left)]

omit [NeZero N] in
theorem branch_first (z : ℍ) (c : Branch N ℓ Δ) :
    firstProjection N ℓ Δ (branch z c) = qG z := by
  induction c using QuotientGroup.induction_on with
  | H g =>
    rw [branch_mk, heckeFirstProjection_interior]
    exact congrArg ofQuotient (Quotient.sound ((ΓΔ).orbitRel_map_sl2zToPSL2R_iff.mpr
      ⟨_, (ΓΔ).inv_mem g.property, rfl⟩))

theorem branch_surj (hg : ¬ ℓ ∣ N) (z : ℍ) (y : Y) (hy : firstProjection N ℓ Δ y = qG z) :
    ∃ c : Branch N ℓ Δ, branch z c = y := by
  obtain ⟨g, hg', -⟩ := heckeInteriorFibre_markedDiamond hg
    (goodPrimeDiamondRepresentative N ℓ hg) (congrArg (fun u : (ZMod N)ˣ => (u : ZMod N))
      (goodPrimeDiamondRepresentative_label N ℓ hg)) z y hy
  refine ⟨(g⁻¹ : ΓΔ), ?_⟩
  rw [branch_mk, Subgroup.coe_inv, inv_inv]
  exact hg'.symm

omit [NeZero N] in
/-- The first projection's local multiplicity counts the branches in the stabilizer
orbit, including elliptic points. -/
theorem multiplicity (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) (c : Branch N ℓ Δ) :
    Nat.card {r : Branch N ℓ Δ // branch z r = branch z c} =
      localMultiplicity (firstProjection N ℓ Δ) (branch z c) := by
  induction c using QuotientGroup.induction_on with
  | H g =>
    have hneg := (neg_one_mem_gammaDelta_iff N Δ).mpr hs
    have hnegs : (-1 : SL(2, ℤ)) ∈ Γs := ⟨hneg, neg_one_mem_Gamma0⟩
    have hcard := TauCeti.card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_inv_smul
      (show Γs ≤ ΓΔ from inf_le_left) z g
    rw [stabilizer_card hnegs, stabilizer_card hneg] at hcard
    let h := projective_source_le N ℓ Δ
    have hr := card_stabilizer_mul_ellipticRamificationIndex h (g⁻¹ • z)
    have hmu : Nat.card (stabilizer G (g⁻¹ • z)) = Nat.card (stabilizer G z) := by
      have hh := TauCeti.card_stabilizer_smul g⁻¹ z
      rw [stabilizer_card hneg, stabilizer_card hneg] at hh
      omega
    rw [hmu] at hr
    have hp : 0 < Nat.card (stabilizer S (g⁻¹ • z)) := Nat.card_pos
    have he : Nat.card {r : Branch N ℓ Δ // orbitOfCosetTranslate z r =
        orbitOfCosetTranslate z (g : Branch N ℓ Δ)} =
        ellipticRamificationIndex h (g⁻¹ • z) := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [hr]
      nlinarith
    simp only [branch, (projectOrbit_injective Γs).eq_iff]
    rw [he, ← branch, branch_mk]
    exact (localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex
      h (g⁻¹ • z)).symm

end Paper60.Weighted
