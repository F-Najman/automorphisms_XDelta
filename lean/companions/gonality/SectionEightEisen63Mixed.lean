import SectionEightEisen63Arithmetic

/-! # Orbits and coefficients for the 180 mixed products at level 63 -/

set_option autoImplicit false
namespace Paper60.OggPort.Scan.Mixed63
open Eisen.Arithmetic63

def jet (e : Fin 180 → Pair) (w : Fin 180 → ℤ) (n : ℕ) : ℤ :=
  ∑ t, w t * productCoeff (e t) n

def dilate (e : Fin 180 → Pair) (u : ZMod 63) : Fin 180 → Pair :=
  fun t => ((e t).1 * u, (e t).2 * u)

def forward (j : Fin 180) : Fin 180 :=
  ⟨j.val / 6 * 6 + (j.val + 1) % 6, by omega⟩

def prev (j : Fin 180) : Fin 180 :=
  ⟨j.val / 6 * 6 + (j.val + 5) % 6, by omega⟩

def partner (j : Fin 180) : Fin 180 :=
  ⟨j.val / 6 * 6 + (j.val + 3) % 6, by omega⟩

theorem partner_inv : Function.Involutive partner := by
  change ∀ t, partner (partner t) = t
  decide +kernel

theorem cycle : ∀ t, prev (forward t) = t ∧ forward (prev t) = t := by decide +kernel

end Paper60.OggPort.Scan.Mixed63
