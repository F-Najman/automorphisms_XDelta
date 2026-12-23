import CheckOpusFourHecke
import CheckFourierForgetIff

/-! Descent for the arithmetic Fourier fields. The automorphism induced on
the base is uniquely characterized by commutation with the field inclusion. -/

set_option autoImplicit false
namespace Paper60.OpusFour
open ModularCurve OggPort OggHecke ClaudeWork.DescentModular

local notation "Qb" => AlgebraicClosure ℚ
local notation "F" n:max d:max => xHFunctionFieldBar n d
local notation "G" n:max d:max => (F n d ≃ₐ[Qb] F n d)

/-- Descent on the compact curves implies unique restriction on the Fourier fields. -/
theorem fourier_descends {N : ℕ} [NeZero N] {D E : Subgroup (ZMod N)ˣ} (h : D ≤ E)
    (hx : 2 ≤ Analytic.genus (gammaDelta N D))
    (hy : 2 ≤ Analytic.genus (gammaDelta N E))
    (hd : ∀ u : Analytic.Aut (gammaDelta N D), ∃ v : Analytic.Aut (gammaDelta N E),
      ∀ x, forget h (u x) = v (forget h x)) (a : G N D) :
    ∃! b : G N E, ∀ f : F N E, a (fourierForget N h f) = fourierForget N h (b f) := by
  let ι : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨v, hv⟩ := hd (fourierAutEquiv N D ι hx a)
  obtain ⟨b, hb⟩ := (fourierAutEquivOfEq N ι hy rfl).surjective v
  have hc := (fourierForget_commutes_iff N ι h rfl (forget h) (forget_ofQuotient h)
      hx hy a b).mp (by rw [hb]; exact hv)
  refine ⟨b, hc, ?_⟩
  intro c hcomp
  exact AlgEquiv.ext fun f ↦ (fourierForget N h).injective ((hcomp f).symm.trans (hc f))

open Row15 in
theorem row15_fourier_descends (a : G 40 Da) :
    ∃! b : G 40 Db, ∀ f : F 40 Db, a (fourierForget 40 Da_le_Db f) =
      fourierForget 40 Da_le_Db (b f) :=
  fourier_descends Da_le_Db ((by decide : 2 ≤ 7).trans Ramified40.genus_H.ge)
    ((by decide : 2 ≤ 3).trans Ramified40.base_genus.ge) table1_row15_descends a

open Row18 in
theorem row18_fourier_descends (a : G 42 Da) :
    ∃! b : G 42 Db, ∀ f : F 42 Db, a (fourierForget 42 Da_le_Db f) =
      fourierForget 42 Da_le_Db (b f) :=
  fourier_descends Da_le_Db ((by decide : 2 ≤ 9).trans Unramified42.genus_H.ge)
    ((by decide : 2 ≤ 5).trans Unramified42.base_genus.ge) table1_row18_descends a

open Row28 in
theorem row28_fourier_descends (a : G 56 Da) :
    ∃! b : G 56 Db, ∀ f : F 56 Db, a (fourierForget 56 Da_le_Db f) =
      fourierForget 56 Da_le_Db (b f) :=
  fourier_descends Da_le_Db ((by decide : 2 ≤ 9).trans Unramified56.genus_H.ge)
    ((by decide : 2 ≤ 5).trans Unramified56.base_genus.ge) table1_row28_descends a

open Row29 in
theorem row29_fourier_descends (a : G 60 Da) :
    ∃! b : G 60 Db, ∀ f : F 60 Db, a (fourierForget 60 Da_le_Db f) =
      fourierForget 60 Da_le_Db (b f) :=
  fourier_descends Da_le_Db ((by decide : 2 ≤ 15).trans X0Batch.Ramified60.genus_H.ge)
    ((by decide : 2 ≤ 7).trans X0Batch.Ramified60.base_genus.ge) table1_row29_descends a

open Row38 in
theorem row38_fourier_descends (a : G 120 Da) :
    ∃! b : G 120 Db, ∀ f : F 120 Db, a (fourierForget 120 Da_le_Db f) =
      fourierForget 120 Da_le_Db (b f) :=
  fourier_descends Da_le_Db ((by decide : 2 ≤ 33).trans Unramified120.genus_H.ge)
    ((by decide : 2 ≤ 17).trans Unramified120.base_genus.ge) table1_row38_descends a

#print axioms fourier_descends
#print axioms row15_fourier_descends
#print axioms row18_fourier_descends
#print axioms row28_fourier_descends
#print axioms row29_fourier_descends
#print axioms row38_fourier_descends

end Paper60.OpusFour
