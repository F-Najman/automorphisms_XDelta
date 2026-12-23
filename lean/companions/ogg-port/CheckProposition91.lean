import CheckLevel63Unramified
import CheckFourierLevel63

/-!
# Proposition 9.1 on geometric Fourier function fields

Both automorphism groups act on fields over the algebraic closure of ℚ.
The quotient map is restriction to the given subfield. The choice of complex
embedding is used to express modularity through the analytic comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Paper60.Level63.Arithmetic

open ModularCurve AlgebraicCurve Paper60.OggPort HeckeTate

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "X" => xHFunctionFieldBar 63 delta63
local notation "Y" => xHFunctionFieldBar 63 ⊤
local notation "GX" => X ≃ₐ[ℚbar] X
local notation "GY" => Y ≃ₐ[ℚbar] Y
local notation "π" => fourierForget 63 (Δ := delta63) (Δ' := ⊤) le_top

/-- Each base automorphism has precisely two lifts over the Fourier inclusion.
Translation by one lift identifies the set of all lifts with the kernel. -/
theorem card_lifts (b : GY) :
    Nat.card {a : GX // ∀ f : Y, a (π f) = π (b f)} = 2 := by
  let ι : ℚbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨a, ha⟩ := restrict_surjective ι b
  let e : (restrict ι).ker ≃ {u : GX // ∀ f : Y, u (π f) = π (b f)} := {
    toFun := fun g => ⟨a * g.1, (restrict_eq_iff ι _ b).mp (by
      rw [map_mul, MonoidHom.mem_ker.mp g.2, mul_one, ha])⟩
    invFun := fun u => ⟨a⁻¹ * u.1, MonoidHom.mem_ker.mpr (by
      rw [map_mul, map_inv, ha, (restrict_eq_iff ι _ b).mpr u.2, inv_mul_cancel])⟩
    left_inv := fun _ => Subtype.ext (inv_mul_cancel_left _ _)
    right_inv := fun _ => Subtype.ext (mul_inv_cancel_left _ _) }
  rw [← Nat.card_congr e, ker_restrict ι diamondUnit diamondUnit_not_mem,
    Nat.card_zpowers, orderOf_diamondAutHBar _ diamondUnit_not_mem]

variable (ι : ℚbar →ₐ[ℚ] ℂ) (d : (ZMod 63)ˣ) (hd : d ∉ delta63)
local notation "δ" => diamondAutHBar 63 delta63 d

include hd in
/-- Proposition 9.1 for X = X_Δ(63) and Y = X₀(63). The quotient
isomorphism is characterized by its value on each included function. -/
theorem proposition91 :
    genusFF ℚbar X = 9 ∧ genusFF ℚbar Y = 5 ∧
    finrankAlong ℚbar π = 2 ∧
    (∀ P : Place ℚbar X, P.ramificationIndexAlong π = 1) ∧
    orderOf δ = 2 ∧ (∀ a : GX, Commute a δ) ∧
    (restrict ι).ker = Subgroup.zpowers δ ∧
    Function.Surjective (restrict ι) ∧
    (∀ b : GY, Nat.card {a : GX // ∀ f : Y, a (π f) = π (b f)} = 2) ∧
    (∃ e : ((GX) ⧸ Subgroup.zpowers δ) ≃* (GY),
      ∀ (a : GX) (f : Y), a (π f) = π (e (QuotientGroup.mk a) f)) ∧
    Nonempty (((GX) ⧸ Subgroup.zpowers δ) ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) ∧
    Nonempty ((GY) ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) ∧
    Nat.card (GX) = 96 ∧ Nat.card (GY) = 48 ∧
    Nat.card {a : GX // IsFourierModular 63 delta63 ι a} = 48 ∧
    Nat.card {a : GX // ¬ IsFourierModular 63 delta63 ι a} = 48 ∧
    Nat.card {b : GY // IsFourierModular 63 ⊤ ι b} = 24 ∧
    Nat.card {b : GY // ¬ IsFourierModular 63 ⊤ ι b} = 24 :=
  ⟨genusX, genusY, fourierForget_unramified_double.1, fourierForget_unramified_double.2,
    orderOf_diamondAutHBar d hd, central_diamondAutHBar d, ker_restrict ι d hd,
    restrict_surjective ι, card_lifts, ⟨quotientEquiv ι d hd, restrict_apply ι⟩,
    quotient_structure d hd, base_structure, card_X, card_Y,
    modular_X ι, nonmodular_X ι, modular_Y ι, nonmodular_Y ι⟩

#print axioms card_lifts
#print axioms proposition91

end Paper60.Level63.Arithmetic
