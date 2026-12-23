import WeberLift
import TauCeti.NumberTheory.Modular.Stabilizer

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weber

open Paper60.Arithmetic Paper60.Weighted NeronModelInfra
open TauCeti.ModularGroup UpperHalfPlane ModularGroup
open private stabilizer_card from WeightedBranches
open scoped Modular

local notation "Qbar" => AlgebraicClosure ℚ
variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

local notation "Γs" => sourceGroup N ℓ Δ
local notation "Sg" => Analytic.projectiveGroup Γs

omit [NeZero N] in
theorem branch_index (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) (g : ΓΔ) :
    Nat.card (stabilizer Sg (g⁻¹ • z)) *
      localMultiplicity (firstProjection N ℓ Δ) (branch z (g : Branch N ℓ Δ)) =
    Nat.card (stabilizer G z) := by
  let h := projective_source_le N ℓ Δ
  rw [branch_mk]
  have hneg := (neg_one_mem_gammaDelta_iff N Δ).mpr hs
  have hmu : Nat.card (stabilizer G (g⁻¹ • z)) = Nat.card (stabilizer G z) := by
    have hh := TauCeti.card_stabilizer_smul g⁻¹ z
    rw [stabilizer_card hneg, stabilizer_card hneg] at hh
    omega
  rw [← hmu]
  have hm := localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex
    h (g⁻¹ • z)
  exact (congrArg (Nat.card (stabilizer Sg (g⁻¹ • z)) * ·) hm).trans
    (card_stabilizer_mul_ellipticRamificationIndex h (g⁻¹ • z))

omit [NeZero N] in
theorem regular_branch (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) :
    ∃ g : ΓΔ, Nat.card (stabilizer Sg (g⁻¹ • z)) = 1 := by
  by_cases hi : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' I
  · obtain ⟨g,hg'⟩ : ∃ g : SL(2, ℤ), g • I = z := Quotient.exact' hi
    exact lift_special hg hs (.inl rfl) g⁻¹ (by rw [← hg', inv_smul_smul])
  by_cases hr : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' ρ
  · obtain ⟨g,hg'⟩ : ∃ g : SL(2, ℤ), g • ρ = z := Quotient.exact' hr
    exact lift_special hg hs (.inr rfl) g⁻¹ (by rw [← hg', inv_smul_smul])
  let f : stabilizer Γs z → stabilizer SL(2, ℤ) z := fun a => ⟨a.val.val,a.property⟩
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext
    (congrArg (fun t : stabilizer SL(2, ℤ) z => t.val) h))
  have hu := Nat.card_le_card_of_injective f hinj
  rw [stabilizer_card (H := Γs) ⟨(neg_one_mem_gammaDelta_iff N Δ).mpr hs, neg_one_mem_Gamma0⟩,
    card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ z hi hr] at hu
  have hl : 0 < Nat.card (stabilizer Sg z) := Nat.card_pos
  exact ⟨1,by rw [inv_one, one_smul]; omega⟩

/-- Part (b) of the ramification lemma, with the maximum taken over the
whole fibre of the compactified first projection. -/
theorem max_ramification (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) :
    IsGreatest (localMultiplicity (firstProjection N ℓ Δ) ''
      {y | firstProjection N ℓ Δ y = qG z}) (Nat.card (stabilizer G z)) := by
  constructor
  · obtain ⟨g,hg'⟩ := regular_branch hg hs z
    refine ⟨branch z (g : Branch N ℓ Δ), branch_first _ _, ?_⟩
    have he := branch_index (ℓ := ℓ) hs z g
    rwa [hg',one_mul] at he
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨c,rfl⟩ := branch_surj hg z y hy
    induction c using QuotientGroup.induction_on with
    | H g =>
      rw [← branch_index (ℓ := ℓ) hs z g]
      exact Nat.le_mul_of_pos_left _ Nat.card_pos

/-- The order on the moduli space. Dividing by two removes the ineffective
central sign. -/
def Pair.order (a : Pair N Δ) : ℕ := Nat.card (BarIso a.mark a.mark) / 2

variable {ι : Qbar →ₐ[ℚ] ℂ}

theorem order_eq (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (a : Pair N Δ) {z : ℍ}
    (p : Presentation ι a.E a.mark z) : a.order = Nat.card (stabilizer G z) := by
  rw [Pair.order, p.aut_card hs, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem ramification_at_pair (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (a : Pair N Δ)
    {z : ℍ} (p : Presentation ι a.E a.mark z) :
    a.order ∈ ({1,2,3} : Set ℕ) ∧ IsGreatest
      (localMultiplicity (firstProjection N ℓ Δ) '' {y | firstProjection N ℓ Δ y = qG z}) a.order := by
  rw [order_eq hs a p]
  exact ⟨projective_order hs z, max_ramification hg hs z⟩

end Paper60.Weber
