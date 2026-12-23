import CheckArithmeticCusps
import Paper60.Yang37Exact
import Paper60.Gamma0ThirtySeven

/-! # Remark 9.3 on the arithmetic Fourier Jacobian

All statements in the final theorem use places of the arithmetic Fourier
fields. A cusp is a pole of j and the map to X₀ is restriction of places.
Both fibres are covered, independently of the choice of complex embedding.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cusps37

open AlgebraicCurve ModularCurve Paper60.Yang37
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups OnePoint
noncomputable section

local notation "Qb" => AlgebraicClosure ℚ
local notation "P" => Place Qb (xHFunctionFieldBar 37 delta37)
local notation "B" => Place Qb (xHFunctionFieldBar 37 ⊤)
local notation "X" => Analytic.Curve Level37.H

/-- Restriction of a geometric place along the natural inclusion of Fourier fields. -/
def Above (v : P) (u : B) : Prop :=
  v.toValuationSubring.comap (fourierForget 37 (le_top : delta37 ≤ ⊤)).toRingHom =
    u.toValuationSubring

/-- The arithmetic class of the difference of two points. -/
def difference (v w : P) : JH 37 delta37 :=
  Pic0.mk (arithmeticDifference 37 delta37 v w)

theorem base_cusps_card :
    Nat.card {u : B // IsArithmeticCusp 37 ⊤ u} = 2 := by
  rw [← Nat.card_congr (arithmeticCuspEquiv 37 ⊤ IsAlgClosed.lift)]
  rw [gammaDelta_top_eq]
  exact gamma0_37_cusps

variable (ι : Qb →ₐ[ℚ] ℂ)

theorem base_cusp_side (u : B) (hu : IsArithmeticCusp 37 ⊤ u) :
    ∃ s, arithmeticPoint 37 ⊤ ι u = baseCusp ⊤ s := by
  classical
  obtain ⟨c,hc⟩ := (isArithmeticCusp_iff 37 ⊤ ι u).mp hu
  let G := Analytic.projectiveGroup (gammaDelta 37 ⊤)
  let a (s : Side) : G.CuspOrbit := (gammaDelta 37 ⊤).cuspOrbitOfSL2Z (baseMatrix s)
  have hcard : Nat.card G.CuspOrbit = 2 :=
    (Nat.card_congr (arithmeticCuspEquiv 37 ⊤ ι)).trans base_cusps_card
  have hn : a .infinity ≠ a .zero := fun e => baseCusp_distinct (congrArg ofCusp e)
  let : Finite G.CuspOrbit := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype G.CuspOrbit := Fintype.ofFinite _
  have hall : ({a .infinity,a .zero} : Finset G.CuspOrbit) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card, hcard]
    simp [hn]
  have hmem : c ∈ ({a .infinity,a .zero} : Finset G.CuspOrbit) := by
    rw [hall]; exact Finset.mem_univ c
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact ⟨.infinity,hc.trans (congrArg ofCusp h)⟩
  · exact ⟨.zero,hc.trans (congrArg ofCusp h)⟩

theorem above_iff (v : P) (u : B) :
    Above v u ↔ Level37.forgetful (arithmeticPoint 37 delta37 ι v) =
      arithmeticPoint 37 ⊤ ι u :=
  arithmeticPoint_forget_iff 37 delta37 ι le_top Level37.forgetful (fun _ => rfl) v u

/-- Each arithmetic cusp fibre is the whole analytic fibre. -/
def fibreEquiv (u : B) (hu : IsArithmeticCusp 37 ⊤ u) :
    {v : P // Above v u} ≃ {x : X // Level37.forgetful x = arithmeticPoint 37 ⊤ ι u} :=
  Equiv.ofBijective (fun v => ⟨arithmeticPoint 37 delta37 ι v.val, (above_iff ι _ _).mp v.2⟩)
    (by
      constructor
      · intro v w h
        exact Subtype.ext (arithmeticPoint_injective 37 delta37 ι (congrArg Subtype.val h))
      · rintro ⟨x,hx⟩
        obtain ⟨s,hs⟩ := base_cusp_side ι u hu
        obtain ⟨i,rfl⟩ : ∃ i : I, x = downstairs s i := by
          rcases (downstairs_fibre s x).mp (hx.trans hs) with h | h | h <;> exact ⟨_,h⟩
        let c := (gammaDelta 37 delta37).cuspOrbitOfSL2Z (cuspMatrix s i)
        have he : arithmeticPoint 37 delta37 ι (cuspPlace 37 delta37 ι c) = downstairs s i :=
          arithmeticPoint_cuspPlace _ _ _ _
        exact ⟨⟨cuspPlace 37 delta37 ι c, (above_iff ι _ _).mpr (by rw [he]; exact hx)⟩,
          Subtype.ext he⟩)

theorem fibre_card (u : B) (hu : IsArithmeticCusp 37 ⊤ u) :
    Nat.card {v : P // Above v u} = 3 :=
  (Nat.card_congr (fibreEquiv IsAlgClosed.lift u hu)).trans (Level37.forgetful_card_fiber _)

/-- Exact order on the arithmetic Jacobian, for any two distinct places
above either pole of the modular invariant. -/
theorem remark93 (u : B) (hu : IsArithmeticCusp 37 ⊤ u)
    (v w : P) (hv : Above v u) (hw : Above w u) (hne : v ≠ w) :
    addOrderOf (difference v w) = 21 := by
  let ι : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨s,hs⟩ := base_cusp_side ι u hu
  rw [difference, arithmeticDifference_order 37 delta37 ι]
  exact fibre_pair_order s _ _ (((above_iff ι v u).mp hv).trans hs)
    (((above_iff ι w u).mp hw).trans hs) ((arithmeticPoint_injective _ _ ι).ne hne)

#print axioms base_cusps_card
#print axioms fibre_card
#print axioms remark93

end
end Paper60.OggPort.Cusps37
