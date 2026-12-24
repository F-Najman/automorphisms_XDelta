import SFScanTrace
import Paper60.SectionSeven.Brandt.Family
import Paper60.OpusFour.DiamondParity

/-! # SFScanRBase: scan traces from forms on `Γ₀(N)` (s2, target 1)

Forms on `Γ₀(N)` (here: theta differences of quaternary lattices, `Brandt.thetaDiff`) restrict to
`S₂(Γ_Δ(N))` (`toSpace`) with the same `q`-expansion. If every diamond operator is trivial on
`S₂(Γ_Δ(N))` (e.g. `Δ` = all units, `X_Δ(N) = X₀(N)`), `SFScanTrace.fullTrace_of_pivots` gives
`S_ℓ = tr(A²)` from the Hecke matrix `A` of `T_ℓ` checked at the pivot degrees (`x0_fullTrace`). -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SFScan.R

open Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta Paper60.IndependentWork.GenusEnumeration
open Paper60.IndependentWork.HeckeInclusion CongruenceSubgroup
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin coeffLin_apply)

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Restriction of a cusp form on `Γ₀(N)` to `Γ_Δ(N)`. -/
def toSpace (Δ : Subgroup (ZMod N)ˣ) : SH (Gamma0 N) →ₗ[ℂ] Space Δ where
  toFun f := CuspForm.restrict (Subgroup.map_mono (gammaDelta_le_gamma0 N Δ)) f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeff_toSpace (Δ : Subgroup (ZMod N)ˣ) (n : ℕ) (f : SH (Gamma0 N)) :
    coeff Δ n (toSpace Δ f) = coeffLin N n f := by
  rw [coeff_apply, coeffLin_apply]
  rfl

/-- **`S_ℓ = tr(A²)`** when all diamond operators are trivial. -/
theorem x0_fullTrace (Δ : Subgroup (ZMod N)ˣ) (hall : ∀ u : (ZMod N)ˣ, u ∈ Δ)
    (ℓ : ℕ) [Fact ℓ.Prime] (hgood : ¬ ℓ ∣ N) {d K : ℕ} (forms : Fin d → Space Δ)
    (hd : d = Analytic.genus (gammaDelta N Δ))
    (q : Fin d → ℕ → ℤ) (hq : ∀ i n, n ≤ K → coeff Δ n (forms i) = (q i n : ℂ))
    (degrees : Fin d → ℕ) (hK : ∀ k, ℓ * degrees k ≤ K)
    (W : Matrix (Fin d) (Fin d) ℤ) {c : ℤ} (hc : c ≠ 0)
    (hW : ∀ i j, (∑ k, W i k * q j (degrees k)) = if i = j then c else 0)
    (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i k, q i (ℓ * degrees k) +
      (if ℓ ∣ degrees k then (ℓ : ℤ) * q i (degrees k / ℓ) else 0) =
        ∑ j, A j i * q j (degrees k)) :
    fullTrace Δ ℓ hgood = ((A * A).trace : ℝ) := by
  have hdia : ∀ u : (ZMod N)ˣ, ∀ f : Space Δ, diamond Δ u f = f := by
    intro u f
    have h := Paper60.OpusFour.DiamondParity.diamondH_of_mem Δ (hall u)
    change Paper60.OpusFour.DiamondParity.dia Δ u f = f
    rw [h]
    rfl
  have hdeg : ∀ k, degrees k ≤ K := fun k =>
    le_trans (Nat.le_mul_of_pos_left _ (Fact.out : ℓ.Prime).pos) (hK k)
  have h := fullTrace_of_pivots Δ ℓ hgood forms hd q hq degrees hK W hc hW q
    (fun i k _ => by
      rw [hdia]
      exact hq i _ (le_trans (Nat.div_le_self _ _) (hdeg k)))
    A hA (fun i k => q i (degrees k))
    (fun i k => by rw [hdia]; exact hq i _ (hdeg k))
    1 (fun i k => by simp [Matrix.one_apply])
  rw [h, Matrix.one_mul]

end

#print axioms coeff_toSpace
#print axioms x0_fullTrace

end Paper60.SFScan.R
