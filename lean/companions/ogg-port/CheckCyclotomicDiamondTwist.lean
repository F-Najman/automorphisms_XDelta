import CheckCyclotomicDescent
import Theorems.Thm_ModularCurve_diamondAutHBar_mul_and_diamondAutHBar_one
import Theorems.Thm_ModularCurve_galois_smul_genOpH_comm

set_option autoImplicit false

/-! The cyclotomic diamond twist relating the two normalizations of geometric conjugation. -/

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open P2MW.S_ModularCurve_galois_smul_genOpH_comm.ModularCurve.GaloisSmulGenOpHComm

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "F" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ

/-- The arithmetic diamond automorphisms form an action of the units modulo the level. -/
def arithmeticDiamond : (ZMod N)ˣ →* (Fa ≃ₐ[ℚbar] Fa) where
  toFun := diamondAutHBar N Δ
  map_one' := (diamondAutHBar_mul_and_diamondAutHBar_one N Δ).2
  map_mul' := (diamondAutHBar_mul_and_diamondAutHBar_one N Δ).1

theorem arithmeticGalois_commutes_diamond (s : Gal) (d : (ZMod N)ˣ) :
    Commute (arithmeticGalois F s) (SemilinearAut.ofAlgAut (arithmeticDiamond N Δ d)) :=
  arithmeticGalois_mul_ofAlgAut_diamondAutHBar N Δ ((heckeDiamondInputsHAll N Δ).isDiamondAutHBar d) s

omit [NeZero N] in
private theorem ofAlgAut_injective :
    Function.Injective (SemilinearAut.ofAlgAut : (Fa ≃ₐ[ℚbar] Fa) →* SemilinearAut ℚbar Fa) := by
  intro a b h
  apply AlgEquiv.ext
  intro x
  exact congrArg (fun t => SemilinearAut.toRingAut t x) h

/-- The cyclotomic diamond twist of the coefficient Galois action on the Fourier field. -/
def cyclotomicDiamondGalois (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) :
    Gal →* SemilinearAut ℚbar Fa where
  toFun s := SemilinearAut.ofAlgAut (arithmeticDiamond N Δ (levelCyclotomicCharacter N κ s)) *
    arithmeticGalois F s
  map_one' := by rw [map_one, map_one, map_one, map_one, one_mul]
  map_mul' s t := by
    let D : Gal →* SemilinearAut ℚbar Fa :=
      SemilinearAut.ofAlgAut.comp ((arithmeticDiamond N Δ).comp (levelCyclotomicCharacter N κ))
    let G : Gal →* SemilinearAut ℚbar Fa := arithmeticGalois F
    change D (s * t) * G (s * t) = (D s * G s) * (D t * G t)
    rw [map_mul, map_mul]
    exact (arithmeticGalois_commutes_diamond N Δ s (levelCyclotomicCharacter N κ t)).mul_mul_mul_comm _ _ |>.symm

/-- Conjugation of a geometric pullback under the cyclotomic diamond twist. -/
def cyclotomicDiamondConj (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (s : Gal) (a : Fa ≃ₐ[ℚbar] Fa) : Fa ≃ₐ[ℚbar] Fa :=
  let d := arithmeticDiamond N Δ (levelCyclotomicCharacter N κ s)
  d * arithmeticAutGaloisConj N Δ s a * d⁻¹

theorem cyclotomicDiamondConj_semilinear (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (s : Gal) (a : Fa ≃ₐ[ℚbar] Fa) :
    SemilinearAut.ofAlgAut (cyclotomicDiamondConj N Δ κ s a) =
      cyclotomicDiamondGalois N Δ κ s * SemilinearAut.ofAlgAut a *
        (cyclotomicDiamondGalois N Δ κ s)⁻¹ := by
  unfold cyclotomicDiamondConj cyclotomicDiamondGalois
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv, arithmeticAutGaloisConj_semilinear,
    mul_inv_rev, mul_assoc]

theorem cyclotomicDiamondConj_of_character_eq_one (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (s : Gal) (a : Fa ≃ₐ[ℚbar] Fa) (hs : levelCyclotomicCharacter N κ s = 1) :
    cyclotomicDiamondConj N Δ κ s a = arithmeticAutGaloisConj N Δ s a := by
  simp [cyclotomicDiamondConj, hs]

omit [NeZero N] in
private theorem arithmeticAutGaloisConj_mul (s : Gal) (a b : Fa ≃ₐ[ℚbar] Fa) :
    arithmeticAutGaloisConj N Δ s (a * b) =
      arithmeticAutGaloisConj N Δ s a * arithmeticAutGaloisConj N Δ s b := by
  apply ofAlgAut_injective N Δ
  simp only [arithmeticAutGaloisConj_semilinear, map_mul]
  group

omit [NeZero N] in
theorem arithmeticAutGaloisConj_comp (s t : Gal) (a : Fa ≃ₐ[ℚbar] Fa) :
    arithmeticAutGaloisConj N Δ s (arithmeticAutGaloisConj N Δ t a) =
      arithmeticAutGaloisConj N Δ (s * t) a := by
  apply ofAlgAut_injective N Δ
  simp only [arithmeticAutGaloisConj_semilinear, map_mul, mul_inv_rev]
  group

/-- Descent to the cyclotomic field makes the twisted conjugate independent of its lift. -/
theorem cyclotomicDiamondConj_eq_of_character_eq (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (a : Fa ≃ₐ[ℚbar] Fa)
    (hfix : ∀ s : Gal, levelCyclotomicCharacter N κ s = 1 → arithmeticAutGaloisConj N Δ s a = a)
    (s t : Gal) (h : levelCyclotomicCharacter N κ s = levelCyclotomicCharacter N κ t) :
    cyclotomicDiamondConj N Δ κ s a = cyclotomicDiamondConj N Δ κ t a := by
  have hker : levelCyclotomicCharacter N κ (t⁻¹ * s) = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hcomp := arithmeticAutGaloisConj_comp N Δ t (t⁻¹ * s) a
  rw [hfix _ hker, ← mul_assoc, mul_inv_cancel, one_mul] at hcomp
  simp only [cyclotomicDiamondConj, h, ← hcomp]

private theorem arithmeticAutGaloisConj_diamond (s : Gal) (d : (ZMod N)ˣ) :
    arithmeticAutGaloisConj N Δ s (arithmeticDiamond N Δ d) = arithmeticDiamond N Δ d := by
  apply ofAlgAut_injective N Δ
  rw [arithmeticAutGaloisConj_semilinear, arithmeticGalois_commutes_diamond N Δ s d,
    mul_assoc, mul_inv_cancel, mul_one]

/-- At the square of a cyclotomic lift, the positive diamond conjugation for the
twisted action becomes the inverse diamond conjugation for coefficient Galois. -/
theorem inverseDiamond_conjugates_coefficient_conjugates (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
    (d : (ZMod N)ˣ) (s : Gal) (hd : levelCyclotomicCharacter N κ s = d)
    (a : Fa ≃ₐ[ℚbar] Fa)
    (hdiamond : cyclotomicDiamondConj N Δ κ (s * s) a =
      arithmeticDiamond N Δ d * a * (arithmeticDiamond N Δ d)⁻¹) :
    (arithmeticDiamond N Δ d)⁻¹ * arithmeticAutGaloisConj N Δ s⁻¹ a * arithmeticDiamond N Δ d =
      arithmeticAutGaloisConj N Δ s a := by
  let D := arithmeticDiamond N Δ d
  simp only [cyclotomicDiamondConj, map_mul, hd] at hdiamond
  change (D * D) * arithmeticAutGaloisConj N Δ (s * s) a * (D * D)⁻¹ = D * a * D⁻¹ at hdiamond
  have hq : arithmeticAutGaloisConj N Δ (s * s) a = D⁻¹ * a * D := calc
    arithmeticAutGaloisConj N Δ (s * s) a =
      (D * D)⁻¹ * ((D * D) * arithmeticAutGaloisConj N Δ (s * s) a * (D * D)⁻¹) * (D * D) := by
        group
    _ = D⁻¹ * a * D := by rw [hdiamond]; group
  calc
    D⁻¹ * arithmeticAutGaloisConj N Δ s⁻¹ a * D =
      arithmeticAutGaloisConj N Δ s⁻¹ (D⁻¹ * a * D) := by
        dsimp only [D]
        rw [arithmeticAutGaloisConj_mul, arithmeticAutGaloisConj_mul, ← map_inv,
          arithmeticAutGaloisConj_diamond, arithmeticAutGaloisConj_diamond]
    _ = arithmeticAutGaloisConj N Δ s a := by
      rw [← hq, arithmeticAutGaloisConj_comp, inv_mul_cancel_left]

#print axioms arithmeticGalois_commutes_diamond
#print axioms cyclotomicDiamondGalois
#print axioms cyclotomicDiamondConj_semilinear
#print axioms cyclotomicDiamondConj_eq_of_character_eq
#print axioms inverseDiamond_conjugates_coefficient_conjugates

end
end Paper60.OggPort
