import WeberAutomorphisms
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
open TauCeti.ModularGroup
open scoped Modular

local notation "Qbar" => AlgebraicClosure ℚ
variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "G" => Analytic.projectiveGroup ΓΔ

theorem stabilizer_bound (z : ℍ) : Nat.card (stabilizer SL(2, ℤ) z) ≤ 6 := by
  by_cases hi : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.I
  · rw [card_stabilizer_of_orbit_eq_I hi]; decide
  by_cases hr : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.ρ
  · rw [card_stabilizer_of_orbit_eq_ρ hr]
  rw [card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ z hi hr]; decide

theorem projective_order (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z : ℍ) :
    Nat.card (stabilizer G z) ∈ ({1,2,3} : Set ℕ) := by
  have he := aut_card_projective hs z
  rw [Weighted.aut_card hs] at he
  let f : stabilizer ΓΔ z → stabilizer SL(2, ℤ) z := fun a => ⟨a.val.val,a.property⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext
    (congrArg (fun t : stabilizer SL(2, ℤ) z => t.val) h))
  have hu := (Nat.card_le_card_of_injective f hi).trans (stabilizer_bound z)
  have hl : 0 < Nat.card (stabilizer G z) := Nat.card_pos
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end Paper60.Weber
