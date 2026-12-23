import SFScanDef
import SectionEightEisenExact

/-! # SFScanTrace: exact scan traces `S_ℓ` from a spanning family, checked at pivot degrees (s1)

Generic in the level `N`, the subgroup `Δ`, the good prime `ℓ` and the family of forms.

If `forms : Fin d → S₂(Γ_Δ(N))` has `d = g(X_Δ(N))` and a pivot certificate (an integer matrix `W`
with `W · (a_{degrees k}(forms j))_{k,j} = c · 1`, `c ≠ 0`), the forms are a basis, and an element of
the space is determined by its Fourier coefficients at the `d` pivot degrees. Hence the matrices of
`T_ℓ` and of `⟨ℓ⟩⁻¹` are determined by the coefficients of `T_ℓ f` and `⟨ℓ⟩⁻¹ f` at the pivot
degrees only, i.e. by `a_n(f)` for `n ≤ ℓ · max(degrees)` (no Sturm bound at precision `ℓ·index/6`
is needed). Then `S_ℓ = fullTrace Δ ℓ = tr(D·A·A)` (`fullTrace_of_pivots`).

`eisen_fullTrace` specialises this to the library's quadratic Eisenstein families
(`Eisen.form`, coefficients `jet`), the form used by the generated certificates `SFScanX*`.

Only `S_ℓ` is computed here; together with `SFScanDef.not_scanOK_of_trace_le` this certifies the
BOUNDED FAILURE of the scan (not `¬ Prop41`).
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SFScan

open Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta Paper60.IndependentWork.GenusEnumeration
open Paper60.IndependentWork.HeckeInclusion

noncomputable section

variable {N : ℕ} [NeZero N] {H : Subgroup (ZMod N)ˣ}

/-- On a spanning family with a pivot certificate, the coefficients at the pivot degrees
determine an element. -/
theorem eq_zero_of_pivots {d : ℕ} (forms : Fin d → Space H)
    (hd : d = Module.finrank ℂ (Space H)) (degrees : Fin d → ℕ) (Q : Fin d → Fin d → ℤ)
    (hQ : ∀ j k, coeff H (degrees k) (forms j) = (Q j k : ℂ))
    (W : Matrix (Fin d) (Fin d) ℤ) {c : ℤ} (hc : c ≠ 0)
    (hW : ∀ i j, (∑ k, W i k * Q j k) = if i = j then c else 0)
    (x : Space H) (hx : ∀ k, coeff H (degrees k) x = 0) : x = 0 := by
  have hli := independent_of_coeff forms degrees Q hQ W hc hW
  have : (gammaDelta N H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (gamma1_le_gammaDelta N H)
  have : FiniteDimensional ℂ (Space H) := finiteDimensional_SH
  let b := basisOfLinearIndependentOfCardEqFinrank' forms hli (by simp [hd])
  have hb : ⇑b = forms := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hL : ∀ i j, (∑ k, (W i k : ℂ) * coeff H (degrees k) (forms j)) =
      if i = j then (c : ℂ) else 0 := by
    intro i j
    simp only [hQ]
    have h := hW i j
    split_ifs at h ⊢ <;> exact_mod_cast h
  have hx' : x = ∑ j, b.repr x j • forms j := by
    conv_lhs => rw [← b.sum_repr x]
    rw [hb]
  have hz : ∀ i, b.repr x i = 0 := by
    intro i
    have h1 : (∑ k, (W i k : ℂ) * coeff H (degrees k) x) = 0 := by simp [hx]
    rw [hx'] at h1
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum] at h1
    rw [Finset.sum_comm] at h1
    have h2 : ∀ j, (∑ k, (W i k : ℂ) * (b.repr x j * coeff H (degrees k) (forms j))) =
        b.repr x j * (∑ k, (W i k : ℂ) * coeff H (degrees k) (forms j)) := by
      intro j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h2, hL, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    exact (mul_eq_zero.mp h1).resolve_right (by exact_mod_cast hc)
  rw [hx']
  simp [hz]

/-- **Exact trace of `⟨p⟩⁻¹T_p²` from coefficients at the pivot degrees.** -/
theorem trace_of_pivots {p : ℕ} [NeZero p] (hp : p.Prime) (hg : p.Coprime N) {d K : ℕ}
    (forms : Fin d → Space H) (hd : d = Module.finrank ℂ (Space H))
    (q : Fin d → ℕ → ℤ) (hq : ∀ i n, n ≤ K → coeff H n (forms i) = (q i n : ℂ))
    (degrees : Fin d → ℕ) (hK : ∀ k, p * degrees k ≤ K)
    (W : Matrix (Fin d) (Fin d) ℤ) {c : ℤ} (hc : c ≠ 0)
    (hW : ∀ i j, (∑ k, W i k * q j (degrees k)) = if i = j then c else 0)
    (r : Fin d → ℕ → ℤ)
    (hr : ∀ i k, p ∣ degrees k → coeff H (degrees k / p)
      (diamond H (ZMod.unitOfCoprime p hg) (forms i)) = (r i (degrees k / p) : ℂ))
    (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i k, q i (p * degrees k) +
      (if p ∣ degrees k then (p : ℤ) * r i (degrees k / p) else 0) =
        ∑ j, A j i * q j (degrees k))
    (sd : Fin d → Fin d → ℤ)
    (hs : ∀ i k, coeff H (degrees k) (diamond H (ZMod.unitOfCoprime p hg)⁻¹ (forms i)) =
      (sd i k : ℂ))
    (D : Matrix (Fin d) (Fin d) ℤ) (hD : ∀ i k, sd i k = ∑ j, D j i * q j (degrees k)) :
    (LinearMap.trace ℂ (Space H) (sumSqOp (gamma1_le_gammaDelta N H)
        (gammaDelta_le_gamma0 N H) p hg)).re = ((D * A * A).trace : ℝ) := by
  have hdegK : ∀ k, degrees k ≤ K := fun k =>
    le_trans (Nat.le_mul_of_pos_left _ hp.pos) (hK k)
  have hQ : ∀ j k, coeff H (degrees k) (forms j) = ((fun j k => q j (degrees k)) j k : ℂ) :=
    fun j k => hq j _ (hdegK k)
  have hli := independent_of_coeff forms degrees (fun j k => q j (degrees k)) hQ W hc hW
  have act : ∀ i, hecke H p (forms i) = ∑ j, (A j i : ℂ) • forms j := by
    intro i
    rw [← sub_eq_zero]
    apply eq_zero_of_pivots forms hd degrees (fun j k => q j (degrees k)) hQ W hc hW
    intro k
    rw [map_sub, coeff_hecke hp hg, hq i _ (hK k), sub_eq_zero]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hQ]
    have h := hA i k
    by_cases hdk : p ∣ degrees k
    · rw [if_pos hdk, hr i k hdk]
      rw [if_pos hdk] at h
      exact_mod_cast h
    · rw [if_neg hdk]
      rw [if_neg hdk] at h
      exact_mod_cast h
  have dia : ∀ i, diamond H (ZMod.unitOfCoprime p hg)⁻¹ (forms i) =
      ∑ j, (D j i : ℂ) • forms j := by
    intro i
    rw [← sub_eq_zero]
    apply eq_zero_of_pivots forms hd degrees (fun j k => q j (degrees k)) hQ W hc hW
    intro k
    rw [map_sub, hs i k, sub_eq_zero]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hQ]
    exact_mod_cast hD i k
  exact Eisen.matrix_trace_exact hg forms hli (by simp [hd]) D A act dia

/-- **`S_ℓ` of the scan from a spanning family**, in the form of `SFScanDef`. -/
theorem fullTrace_of_pivots (Δ : Subgroup (ZMod N)ˣ) (ℓ : ℕ) [Fact ℓ.Prime] (hgood : ¬ ℓ ∣ N)
    {d K : ℕ} (forms : Fin d → Space Δ)
    (hd : d = Analytic.genus (gammaDelta N Δ))
    (q : Fin d → ℕ → ℤ) (hq : ∀ i n, n ≤ K → coeff Δ n (forms i) = (q i n : ℂ))
    (degrees : Fin d → ℕ) (hK : ∀ k, ℓ * degrees k ≤ K)
    (W : Matrix (Fin d) (Fin d) ℤ) {c : ℤ} (hc : c ≠ 0)
    (hW : ∀ i j, (∑ k, W i k * q j (degrees k)) = if i = j then c else 0)
    (r : Fin d → ℕ → ℤ)
    (hr : ∀ i k, ℓ ∣ degrees k → coeff Δ (degrees k / ℓ)
      (diamond Δ (ZMod.unitOfCoprime ℓ ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hgood))
        (forms i)) = (r i (degrees k / ℓ) : ℂ))
    (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i k, q i (ℓ * degrees k) +
      (if ℓ ∣ degrees k then (ℓ : ℤ) * r i (degrees k / ℓ) else 0) =
        ∑ j, A j i * q j (degrees k))
    (sd : Fin d → Fin d → ℤ)
    (hs : ∀ i k, coeff Δ (degrees k) (diamond Δ
      (ZMod.unitOfCoprime ℓ ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hgood))⁻¹ (forms i)) =
      (sd i k : ℂ))
    (D : Matrix (Fin d) (Fin d) ℤ) (hD : ∀ i k, sd i k = ∑ j, D j i * q j (degrees k)) :
    fullTrace Δ ℓ hgood = ((D * A * A).trace : ℝ) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  rw [trace_comparison]
  exact trace_of_pivots (Fact.out : ℓ.Prime) _ forms (by rw [hd, Eisen.dimension]) q hq degrees hK
    W hc hW r hr A hA sd hs D hD

/-- **Quadratic Eisenstein families** (the generated certificates): `S_ℓ = tr(D·A·A)` from the
jets of the family up to `K ≥ ℓ · max(degrees)`, the jets of its `ℓ⁻¹`-dilate at `degrees/ℓ`,
and the jets of its `ℓ`-dilate at the pivot degrees. -/
theorem eisen_fullTrace {m d s K : ℕ} (hv : validB N m = true) (ℓ : ℕ) [Fact ℓ.Prime]
    (hgood : ¬ ℓ ∣ N) (inv : ZMod N) (hinv : (ℓ : ZMod N) * inv = 1)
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
      (if ℓ ∣ degrees k then (ℓ : ℤ) * Eisen.jet (Eisen.dilate e inv) (w i) (degrees k / ℓ)
        else 0) = ∑ j, A j i * q j (degrees k))
    (D : Matrix (Fin d) (Fin d) ℤ)
    (hD : ∀ i k, Eisen.jet (Eisen.dilate e ℓ) (w i) (degrees k) =
      ∑ j, D j i * q j (degrees k)) :
    fullTrace (maskSub m hv) ℓ hgood = ((D * A * A).trace : ℝ) := by
  let G := maskSub m hv
  let F (i : Fin d) : Space G := Eisen.form (cusp_mem i) (hi i)
  have hcop : Nat.Coprime ℓ N := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hgood
  let u := ZMod.unitOfCoprime ℓ hcop
  have hu : (u : ZMod N) = ℓ := by simp [u, ZMod.coe_unitOfCoprime]
  have hv' : (↑u⁻¹ : ZMod N) = inv := by
    apply u.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, hu]
    exact hinv.symm
  refine fullTrace_of_pivots G ℓ hgood F hd q ?_ degrees hK W hc hW
    (fun i n => Eisen.jet (Eisen.dilate e inv) (w i) n) ?_ A hA
    (fun i k => Eisen.jet (Eisen.dilate e ℓ) (w i) (degrees k)) ?_ D hD
  · intro i n hn
    exact (Eisen.coeff_form (cusp_mem i) (hi i) n).trans
      (congrArg Int.cast (hq i ⟨n, by omega⟩))
  · intro i k _
    rw [Eisen.coeff_diamond]
    change ((Eisen.jet (Eisen.dilate e (↑u⁻¹)) (w i) (degrees k / ℓ) : ℤ) : ℂ) = _
    rw [hv']
  · intro i k
    rw [Eisen.coeff_diamond, inv_inv]
    change ((Eisen.jet (Eisen.dilate e (↑u)) (w i) (degrees k) : ℤ) : ℂ) = _
    rw [hu]

end

#print axioms eq_zero_of_pivots
#print axioms trace_of_pivots
#print axioms fullTrace_of_pivots
#print axioms eisen_fullTrace

end Paper60.SFScan
