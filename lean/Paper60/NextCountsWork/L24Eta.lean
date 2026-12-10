import Paper60.EtaQuotientForms
import NormalizerDelta.Table1

/-! # Three eta-quotient cusp forms on `X_Δ(24)`, `Δ = ⟨-1, 17, 7⟩` (Table 1, row 1)

Exponents at the divisors `1, 2, 3, 4, 6, 8, 12, 24`:

* `f₀ = η₂η₄η₆η₁₂` (trivial character on `Γ₀(24)`), `q − q³ − 2q⁵ + q⁹ + …`;
* `g₁ = η₁²η₄⁻¹η₆⁻¹η₈η₁₂⁴η₂₄⁻¹` (character `χ₈ = (2/·)`), `q − 2q² − q³ + 2q⁴ + …`;
* `g₂ = η₁⁻¹η₂⁴η₃η₄⁻¹η₆⁻¹η₂₄²` (character `χ₈`), `q² + q³ − 2q⁴ − …`.

`χ₈` is trivial on `Δ` (`17 ≡ 7² ≡ 1 mod 8` up to `±1`: `(2/7) = (2/17) = 1`), so all three
are weight-two cusp forms on `Γ_Δ(24)`.  Together they span `S₂(Γ_Δ(24))` (genus three); the
canonical model is the smooth quartic `L24Poly.GP` in the coordinates
`(f₀ : g₁ + (1+i)g₂ : g₁ + (1−i)g₂)` (checked numerically to `q⁸⁰`, `level24/Rel.lean`). -/

namespace Paper60.L24

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open TauCeti.ModularForm
open scoped BigOperators MatrixGroups ModularForm

/-- The subgroup of Table 1, row 1. -/
abbrev D24 : Subgroup (ZMod 24)ˣ := (NormalizerLean.Table1.entries 1).subgroup

/-- The three exponent vectors `f₀, g₁, g₂`. -/
def etaExponent (i : Fin 3) (d : ℕ) : ℤ :=
  match d with
  | 1 => ![0, 2, -1] i
  | 2 => ![1, 0, 4] i
  | 3 => ![0, 0, 1] i
  | 4 => ![1, -1, -1] i
  | 6 => ![1, -1, -1] i
  | 8 => ![0, 1, 0] i
  | 12 => ![1, 4, 0] i
  | 24 => ![0, -1, 2] i
  | _ => 0

theorem eta_weight :
    ∀ i : Fin 3, (∑ δ ∈ (24 : ℕ).divisors, etaExponent i δ) = 2 * 2 := by decide +kernel

theorem eta_first_congruence :
    ∀ i : Fin 3, (24 : ℤ) ∣ ∑ δ ∈ (24 : ℕ).divisors, (δ : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_second_congruence :
    ∀ i : Fin 3, (24 : ℤ) ∣ ∑ δ ∈ (24 : ℕ).divisors, ((24 / δ : ℕ) : ℤ) * etaExponent i δ := by
  decide +kernel

theorem eta_positive_orders :
    ∀ (i : Fin 3) (d : ℕ), d ∈ (24 : ℕ).divisors → 0 < etaQuotientOrder 24 (etaExponent i) d := by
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

private theorem eta_character_product_small :
    ∀ (i : Fin 3) (j : Fin 4),
      (∏ δ ∈ (24 : ℕ).divisors,
        kroneckerSym (δ : ℤ) (![(-1 : ℤ), 17, 7, 1] j) ^ (etaExponent i δ % 2).toNat) = 1 := by
  decide +kernel

private theorem eta_character_gcd_small :
    ∀ (j : Fin 4) (δ : ℕ), δ ∈ (24 : ℕ).divisors →
      (δ : ℤ).gcd (![(-1 : ℤ), 17, 7, 1] j) = 1 := by
  decide +kernel

private def generator (j : Fin 4) : (ZMod 24)ˣ :=
  ![-1, (NormalizerLean.Table1.entries 1).unit₁, (NormalizerLean.Table1.entries 1).unit₂,
    (NormalizerLean.Table1.entries 1).unit₃] j

private theorem coe_generator :
    ∀ j : Fin 4, (((![(-1 : ℤ), 17, 7, 1] j : ℤ) : ZMod 24)) = (generator j : ZMod 24) := by
  decide +kernel

private theorem eta_character_one_on_generator (i : Fin 3) (j : Fin 4) :
    etaQuotientChar 24 (etaExponent i) 2 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i) (generator j) = 1 := by
  apply Units.ext
  rw [etaQuotientChar_apply (eta_weight i) (eta_first_congruence i) (eta_second_congruence i)
    (generator j) (coe_generator j), Units.val_one]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by simp), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) (eta_character_product_small i j)
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_one] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using
    kroneckerSym_zpow_reduce (eta_character_gcd_small j δ hδ) (etaExponent i δ)

theorem eta_character_one_on_delta (i : Fin 3) :
    D24 ≤ (etaQuotientChar 24 (etaExponent i) 2 (eta_weight i) (eta_first_congruence i)
      (eta_second_congruence i)).ker := by
  change NormalizerLean.Table1.delta _ _ _ ≤ _
  refine sup_le (sup_le (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    (Subgroup.zpowers_le.mpr ?_)) (Subgroup.zpowers_le.mpr ?_)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 0)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 1)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 2)
  · exact MonoidHom.mem_ker.mpr (eta_character_one_on_generator i 3)

/-- `f₀, g₁, g₂` as actual weight-two cusp forms on `Γ_Δ(24)`. -/
noncomputable def etaCuspForm (i : Fin 3) :
    CuspForm ((gammaDelta 24 D24).map (mapGL ℝ)) 2 :=
  etaQuotientCuspFormGammaDelta 24 D24 (etaExponent i) 2 (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) (eta_positive_orders i)
    (eta_character_one_on_delta i)

@[simp]
theorem coe_etaCuspForm (i : Fin 3) :
    ⇑(etaCuspForm i) = fun τ : UpperHalfPlane ↦ etaQuotient 24 (etaExponent i) τ := rfl

end Paper60.L24

#print axioms Paper60.L24.eta_character_one_on_delta
#print axioms Paper60.L24.etaCuspForm
