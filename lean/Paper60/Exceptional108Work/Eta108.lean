import Paper60.EtaQuotientForms
import Paper60.EtaEulerExpansion
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width

/-!
# Ten eta-quotient cusp forms on `Γ₀(108)`

The rows are the exponent vectors `r_δ`, `δ ∣ 108`.  They span `S₂(Γ₀(108))` (checked through
q-expansions in `Coords108.lean`).  Form `3` is `η(6τ)²η(18τ)² = f₂₇(2τ)`, Harrison's `e₆/2`.
All weight, congruence, order and character conditions are exact finite checks.
-/

namespace Paper60.Exceptional108

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm
open scoped BigOperators MatrixGroups ModularForm

/-- The ten exponent vectors. -/
def etaExp (i : Fin 10) (d : ℕ) : ℤ :=
  match d with
  | 1 => ![0, 0, 0, 0, 0, 0, -1, -1, 0, 0] i
  | 2 => ![0, 0, 0, 0, 0, 0, 2, 2, 0, 0] i
  | 3 => ![0, 0, 0, 0, 0, 2, 0, 0, -1, 0] i
  | 6 => ![0, 0, 1, 2, 4, 0, 0, 2, 3, 0] i
  | 9 => ![0, 0, 0, 0, 0, 2, 1, 1, 0, 0] i
  | 12 => ![0, 2, 0, 0, 0, 0, 0, 0, 0, 1] i
  | 18 => ![4, 0, 0, 2, 0, 0, 2, 0, 0, 2] i
  | 27 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i
  | 36 => ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0] i
  | 54 => ![0, 0, 3, 0, 0, 0, 0, 0, 1, 2] i
  | 108 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1] i
  | _ => 0

theorem eta_weight :
    ∀ i : Fin 10, (∑ δ ∈ (108 : ℕ).divisors, etaExp i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence :
    ∀ i : Fin 10, (24 : ℤ) ∣ ∑ δ ∈ (108 : ℕ).divisors, (δ : ℤ) * etaExp i δ := by
  decide +kernel

theorem eta_second_congruence :
    ∀ i : Fin 10, (24 : ℤ) ∣ ∑ δ ∈ (108 : ℕ).divisors, ((108 / δ : ℕ) : ℤ) * etaExp i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 10) (d : ℕ), d ∈ (108 : ℕ).divisors → 0 < etaQuotientOrder 108 (etaExp i) d := by
  decide +kernel

private theorem kroneckerSym_zpow_reduce {d b : ℤ} (h : d.gcd b = 1) (r : ℤ) :
    (kroneckerSym d b : ℂ) ^ r = ((kroneckerSym d b ^ (r % 2).toNat : ℤ) : ℂ) := by
  have hsq : (kroneckerSym d b : ℂ) ^ (2 : ℕ) = 1 := sq_intCast_kroneckerSym_eq_one h
  have hn : (kroneckerSym d b : ℂ) ≠ 0 := by
    intro hz
    simp [hz] at hsq
  calc
    _ = (kroneckerSym d b : ℂ) ^ (r % 2 + 2 * (r / 2)) := by
      congr 1
      omega
    _ = _ := by
      rw [zpow_add₀ hn, zpow_mul, zpow_ofNat, hsq, one_zpow, mul_one, Int.cast_pow,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

private theorem eta_character_product :
    ∀ (i : Fin 10) (d : ℕ), d < 108 → Nat.Coprime d 108 →
      (∏ δ ∈ (108 : ℕ).divisors, kroneckerSym (δ : ℤ) (d : ℤ) ^ (etaExp i δ % 2).toNat) = 1 := by
  decide +kernel

/-- Every eta character is trivial on all of `(ℤ/108)ˣ`. -/
theorem eta_character_trivial (i : Fin 10) :
    (⊤ : Subgroup (ZMod 108)ˣ) ≤ (etaQuotientChar 108 (etaExp i) 2 (eta_weight i)
      (eta_first_congruence i) (eta_second_congruence i)).ker := by
  intro u _
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  set d : ℕ := (u : ZMod 108).val with hd
  have hcop : Nat.Coprime d 108 := ZMod.val_coe_unit_coprime u
  have hdlt : d < 108 := ZMod.val_lt _
  have hcast : (((d : ℤ)) : ZMod 108) = (u : ZMod 108) := by
    rw [Int.cast_natCast, hd, ZMod.natCast_zmod_val]
  rw [etaQuotientChar_apply (eta_weight i) (eta_first_congruence i) (eta_second_congruence i)
    u hcast, Units.val_one]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by simp), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (eta_character_product i d hdlt hcop)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  have hg : (δ : ℤ).gcd (d : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hδ) hcop.symm
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce hg (etaExp i δ)

/-- The congruence subgroup `Γ₀(108)` as a subgroup of `GL₂(ℝ)`. -/
noncomputable abbrev G108 := (gammaDelta 108 ⊤).map (mapGL ℝ)

/-- The ten eta quotients as actual weight-two cusp forms on `X₀(108)`. -/
noncomputable def etaForm (i : Fin 10) : CuspForm G108 2 :=
  etaQuotientCuspFormGammaDelta 108 ⊤ (etaExp i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i)
    (eta_character_trivial i)

@[simp]
theorem coe_etaForm (i : Fin 10) :
    ⇑(etaForm i) = fun τ : UpperHalfPlane ↦ etaQuotient 108 (etaExp i) τ := rfl

theorem etaForm_ne_zero (i : Fin 10) (τ : UpperHalfPlane) : etaForm i τ ≠ 0 := by
  rw [coe_etaForm]
  exact etaQuotient_ne_zero 108 (etaExp i) τ.im_pos

/-- Orders at the cusp `∞` in the parameter `q`. -/
def etaOrdInf (i : Fin 10) : ℕ := ![3, 4, 7, 2, 1, 1, 2, 1, 4, 2] i

theorem eta_initial_exponent :
    ∀ i : Fin 10, (∑ d ∈ (108 : ℕ).divisors, (d : ℤ) * etaExp i d) = 24 * (etaOrdInf i : ℤ) := by
  decide +kernel

/-- The analytic q-expansion of each eta form is its integral Euler series. -/
theorem etaForm_qExpansion_eq_etaEulerSeries (i : Fin 10) :
    UpperHalfPlane.qExpansion 1 (etaForm i : UpperHalfPlane → ℂ) =
      (etaEulerSeries 108 (etaExp i) (etaOrdInf i)).map (Int.castRingHom ℂ) := by
  rw [coe_etaForm]
  exact qExpansion_etaQuotient_eq_etaEulerSeries 108 _ _ (eta_initial_exponent i)

#print axioms etaForm
#print axioms etaForm_qExpansion_eq_etaEulerSeries

end Paper60.Exceptional108
