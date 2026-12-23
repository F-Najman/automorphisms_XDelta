import SFScanTrace
import Paper60.OpusFour.DiamondParity

/-! # SFScanTraceMem: exact `S_ℓ` when `ℓ ∈ Δ` (s1)

When the residue of the good prime `ℓ` lies in `Δ`, the diamond operators `⟨ℓ⟩^{±1}` act trivially on
`S₂(Γ_Δ(N))` (`DiamondParity.diamondH_of_mem`), so `S_ℓ = tr(T_ℓ²)` and the diamond data of
`SFScanTrace.eisen_fullTrace` are not needed. This is always the case for `X₀(N)` (`Δ = (ℤ/N)ˣ`). -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SFScan

open Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta Paper60.IndependentWork.GenusEnumeration
open Paper60.IndependentWork.HeckeInclusion

noncomputable section

variable {N : ℕ} [NeZero N]

theorem diamond_apply_of_mem {Δ : Subgroup (ZMod N)ˣ} {u : (ZMod N)ˣ} (hu : u ∈ Δ) (f : Space Δ) :
    diamond Δ u f = f :=
  LinearMap.congr_fun (Paper60.OpusFour.DiamondParity.diamondH_of_mem Δ hu) f

/-- **Quadratic Eisenstein families, `ℓ ∈ Δ`**: `S_ℓ = tr(A·A)` from the jets up to
`K ≥ ℓ · max(degrees)` and the matrix `A` of `T_ℓ` checked at the pivot degrees. -/
theorem eisen_fullTrace_mem {m d s K : ℕ} (hv : validB N m = true) (ℓ : ℕ) [Fact ℓ.Prime]
    (hgood : ¬ ℓ ∣ N) (hmem : m.testBit (ℓ % N) = true)
    (e : Fin s → Eisen.Pair N) (w : Fin d → Fin s → ℤ)
    (cusp_mem : ∀ i, Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _)
    (hi : ∀ i, Eisen.Invariant (maskSub m hv) e (w i))
    (hd : d = Analytic.genus (gammaDelta N (maskSub m hv)))
    (q : Fin d → ℕ → ℤ) (hq : ∀ i (n : Fin (K + 1)), Eisen.jet e (w i) n = q i n)
    (degrees : Fin d → ℕ) (hK : ∀ k, ℓ * degrees k ≤ K)
    (W : Matrix (Fin d) (Fin d) ℤ) {c : ℤ} (hc : c ≠ 0)
    (hW : ∀ i j, (∑ k, W i k * q j (degrees k)) = if i = j then c else 0)
    (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i k, q i (ℓ * degrees k) +
      (if ℓ ∣ degrees k then (ℓ : ℤ) * q i (degrees k / ℓ) else 0) =
        ∑ j, A j i * q j (degrees k)) :
    fullTrace (maskSub m hv) ℓ hgood = ((A * A).trace : ℝ) := by
  let G := maskSub m hv
  let F (i : Fin d) : Space G := Eisen.form (cusp_mem i) (hi i)
  have hcop : Nat.Coprime ℓ N := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hgood
  let u := ZMod.unitOfCoprime ℓ hcop
  have hu : u ∈ G := by
    rw [mem_maskSub]
    have : ((u : ZMod N)).val = ℓ % N := by simp [u, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    rw [this]
    exact hmem
  have hp := (Fact.out : ℓ.Prime).pos
  have hcoef : ∀ i n, n ≤ K → coeff G n (F i) = (q i n : ℂ) := fun i n hn =>
    (Eisen.coeff_form (cusp_mem i) (hi i) n).trans (congrArg Int.cast (hq i ⟨n, by omega⟩))
  have hdegK : ∀ k, degrees k ≤ K := fun k => le_trans (Nat.le_mul_of_pos_left _ hp) (hK k)
  have h := fullTrace_of_pivots G ℓ hgood F hd q hcoef degrees hK W hc hW
    (fun i n => q i n) (fun i k _ => by
      rw [diamond_apply_of_mem hu]
      exact hcoef i _ ((Nat.div_le_self _ _).trans (hdegK k)))
    A hA (fun i k => q i (degrees k)) (fun i k => by
      rw [diamond_apply_of_mem (G.inv_mem hu)]
      exact hcoef i _ (hdegK k))
    1 (fun i k => by simp [Matrix.one_apply])
  rw [h, Matrix.one_mul]

end

#print axioms diamond_apply_of_mem
#print axioms eisen_fullTrace_mem

end Paper60.SFScan
