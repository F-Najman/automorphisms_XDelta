import SFScanRBase
import SFScanR373TData
import SFScanR373EExp
import SFScanRLevel37
import SectionEightThreeTrace
import SectionEightThreeCusp

/-! # SFScanR373: the scan of §§7–8 finds no witness on `X_Δ(37)`, `Δ` = mask `0x10ac804d42` (index 3) (s2, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: this curve (genus 4) is one of the 87 left by the scan.
We certify the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37`, with exact traces `S_ℓ = tr(D_ℓ A_ℓ A_ℓ)`. Basis of `S₂(Γ_Δ(37))` (mixed family):
* `FT 0, FT 1`: the saturated Brandt theta basis of `S₂(Γ₀(37))` (pulled back; diamonds act trivially,
  `diamondH_pullback`), coefficients through `q^124` (`SFScanR373TData`);
* `FE 0, FE 1`: a saturated `ℤ`-basis of the cubic-character part, `(1/27380) Σ_b ME_ab E_b`, `E_b` quadratic
  Eisenstein products (s1's construction: `SFScanR373EData`/`Exp`, cusp identities `SFScanRLevel37`).
Eisenstein products alone do not span (the rank-one newform 37a is missing). Branch c) fails by
`SFScanDef.not_condC_of_printed`. NOT `¬ Prop41`. -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

namespace Paper60.SFScan.R373
open Paper60.SectionSeven.Brandt Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta Paper60.OggPort.Scan.Mixed
open Paper60.IndependentWork.GenusEnumeration Paper60.IndependentWork.HeckeInclusion Paper60.RMScan
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin coeffLin_apply)
open CongruenceSubgroup
open scoped Matrix

noncomputable section

theorem valid : validB 37 0x10ac804d42 = true := by decide +kernel

abbrev Δ := maskSub (N := 37) 0x10ac804d42 valid

theorem genus : Analytic.genus (gammaDelta 37 Δ) = 4 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (b : Fin 2) : Eisen.Invariant Δ R373E.e (R373E.w b) :=
  Eisen.invariant_cycle (r := 6) valid R373E.e (R373E.w b) 8 (shift 6 1) (shift 6 5)
    R373E.generates R373E.cycle R373E.rotates (R373E.weights b)

theorem cuspidal (b : Fin 2) : Eisen.quad R373E.e (R373E.w b) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 37) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.Paired.quad_cusp (partner := id) Paper60.SFScan.levelR37
    ⟨R373E.rows, fun _ => rfl, fun t => by simp [Eisen.dilate], fun _ => rfl,
      R373E.atInfinity b, R373E.atZero b⟩

def E (b : Fin 2) : Space Δ := Eisen.form (cuspidal b) (invariant b)

def theta (j : Fin 2) : SH (Gamma0 37) := thetaDiff (R373T.grams j.succ) (R373T.grams 0)

theorem hle : gammaDelta 37 Δ ≤ Gamma0 37 := (gammaDelta_le_gamma0 37 Δ).trans (gamma0_le_of_dvd dvd_rfl)

def MT : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]

def ME : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]

def FT (i : Fin 2) : Space Δ := pullback hle (((2 : ℂ))⁻¹ • ∑ j, (MT i j : ℂ) • theta j)

def FE (a : Fin 2) : Space Δ := ((27380 : ℂ))⁻¹ • ∑ b, (ME a b : ℂ) • E b

def qTlist : Fin 2 → List ℤ := ![[0, -1, 0, -1, 2, 0, 0, 1, 0, 2, 0, -3, 2, 4, 0, 0, -4, -6, 0, -2, 0, 1, 0, -6, 0, 5, 0, 5, -2, 6, 0, 4, 0, -3, 0, 0, -4, -1, 0, 4, 0, 9, 0, -8, 6, 0, 0, -3, -4, 6, 0, -6, -8, 3, 0, 0, 0, -2, 0, -12, 0, -8, 0, -2, 8, 0, 0, 4, 12, -6, 0, 15, 0, -11, 0, 5, 4, 3, 0, 10, 0, -1, 0, -9, -2, 0, 0, 6, 0, -6, 0, -4, 12, 4, 0, 0, 0, -8, 0, 6, -10, -3, 0, 4, 0, 0, 0, -12, -10, -2, 0, -1, 4, 6, 0, 0, -12, -8, 0, 6, 0, 2, 0, 9, -8], [0, 0, -1, -2, 2, -1, 3, 0, 0, 4, 2, -4, -2, 1, 1, 3, -4, -3, -6, -1, -2, 2, 5, -2, 0, 2, 2, -2, -2, 6, -6, 0, 4, 6, 0, 1, 4, -1, 0, 5, 0, 0, -3, -3, -2, -6, -2, -6, 4, 0, 1, -3, -6, 2, 9, 5, 0, -1, -6, -2, 6, -8, 4, -4, 0, 2, -15, 6, 6, -6, -2, 12, 0, -6, 1, 4, 2, 4, -6, 7, 4, 4, 9, -12, 2, 0, -2, -6, 0, -1, 12, -1, 8, 8, 9, 0, -12, -2, 6, -12, -6, 0, 0, 11, 0, -3, -1, -12, -14, -9, -10, 1, 4, -6, 0, -2, 0, -10, -8, 3, 0, 8, 8, 18, -8]]

def qElist : Fin 2 → List ℤ := ![[0, 1, 0, 0, 1, -1, 0, -2, -3, 0, 1, -2, 0, 2, 2, 0, 0, 0, 3, 6, 0, 0, 0, -4, 0, 0, -2, 0, 0, 9, 0, -10, -5, 0, -3, 0, 3, -7, -6, 0, 3, 9, 0, 2, -2, -3, 0, 6, 0, 0, 4, 0, 0, 0, 0, 2, 6, 0, 0, 0, 0, -1, 0, -6, 7, 0, 0, 10, -3, 0, -2, -6, 0, -10, 3, 0, 0, 4, 0, -10, -1, -9, -9, 0, 0, 3, 0, 0, 6, 0, 0, 0, -4, 0, 0, 0, 0, 7, 3, 0, 4, -3, 0, 6, -6, 0, 2, 18, 0, 0, -2, 0, -2, 0, 0, 4, 9, 6, 4, 6, 0, -7, 1, 0, -10], [0, 0, 1, 0, 1, -1, 0, -2, 0, -3, 0, 0, 0, 2, 0, 0, -1, 3, 3, 6, -1, 0, -2, 0, 0, -4, 0, 0, -2, 0, 0, 0, -5, 0, -3, 2, 0, -3, 0, 0, 3, 9, 0, 0, -2, 0, -4, 0, 0, -3, 4, 0, 2, -2, 0, 2, 6, 0, 9, -4, 0, -1, -10, 0, 0, -2, 0, 10, 0, 0, -2, -6, 9, 0, -4, 0, 6, 4, 0, -10, 0, -9, 0, -12, 0, 0, 2, 0, 0, 7, -3, -4, -4, 0, 6, -6, 0, 0, 3, 6, 0, 0, 0, 0, -6, 0, 2, 18, 0, 5, 0, 0, 0, 6, 0, 4, 9, 0, 4, 0, 0, 0, 0, 0, -10]]

def qT (i : Fin 2) (n : ℕ) : ℤ := (qTlist i).getD n 0

def qE (i : Fin 2) (n : ℕ) : ℤ := (qElist i).getD n 0

def forms : Fin 4 → Space Δ := ![FT 0, FT 1, FE 0, FE 1]

def q : Fin 4 → ℕ → ℤ := ![qT 0, qT 1, qE 0, qE 1]

theorem satT : ∀ i : Fin 2, ∀ n : Fin (124 + 1), (2 : ℤ) * qT i n =
    ∑ j, MT i j * countDiff (R373T.grams j.succ) (R373T.grams 0) n := by
  decide +kernel

theorem satE : ∀ a : Fin 2, ∀ n : Fin (124 + 1), (27380 : ℤ) * qE a n = ∑ b, ME a b * R373E.q b n := by
  decide +kernel

theorem hqT (i : Fin 2) (n : ℕ) (hn : n ≤ 124) : coeff Δ n (FT i) = (qT i n : ℂ) := by
  rw [FT, coeff_apply, coe_pullback, ← coeffLin_apply, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, theta, coeffLin_thetaDiff _ _ hn]
  have h := satT i ⟨n, by omega⟩
  have h' : ((2 : ℤ) : ℂ) * (qT i n : ℂ) =
      ∑ j, ((MT i j : ℤ) : ℂ) * (countDiff (R373T.grams j.succ) (R373T.grams 0) n : ℂ) := by
    exact_mod_cast h
  rw [← h']
  push_cast
  field_simp

theorem hqE (a : Fin 2) (n : ℕ) (hn : n ≤ 124) : coeff Δ n (FE a) = (qE a n : ℂ) := by
  rw [FE, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, E, Eisen.coeff_form]
  have h1 : ∀ b, (Eisen.jet R373E.e (R373E.w b) n : ℂ) = (R373E.q b n : ℂ) := fun b => by
    exact_mod_cast R373E.expanded b ⟨n, by omega⟩
  simp only [h1]
  have h := satE a ⟨n, by omega⟩
  have h' : ((27380 : ℤ) : ℂ) * (qE a n : ℂ) = ∑ b, ((ME a b : ℤ) : ℂ) * (R373E.q b n : ℂ) := by
    exact_mod_cast h
  rw [← h']
  push_cast
  field_simp

theorem hq (i : Fin 4) (n : ℕ) (hn : n ≤ 124) : coeff Δ n (forms i) = (q i n : ℂ) := by
  fin_cases i
  · exact hqT 0 n hn
  · exact hqT 1 n hn
  · exact hqE 0 n hn
  · exact hqE 1 n hn

theorem diaT (u : (ZMod 37)ˣ) (i : Fin 2) : diamond Δ u (FT i) = FT i :=
  diamondH_pullback dvd_rfl (gamma1_le_gammaDelta 37 Δ) (gammaDelta_le_gamma0 37 Δ) u _

theorem diaE (u : (ZMod 37)ˣ) (a : Fin 2) (n : ℕ) :
    coeff Δ n (diamond Δ u (FE a)) = ((27380 : ℂ))⁻¹ *
      ∑ b, (ME a b : ℂ) * (Eisen.jet (Eisen.dilate R373E.e (↑u⁻¹)) (R373E.w b) n : ℂ) := by
  rw [FE, map_smul, map_sum, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, E, Eisen.coeff_diamond]

def degrees : Fin 4 → ℕ := ![1, 2, 3, 4]

def W : Matrix (Fin 4) (Fin 4) ℤ := !![-2, -2, 3, 2; 1, 1, -3, -1; 1, -2, 3, 2; 1, 4, -3, -1]

theorem pivots : ∀ i j, (∑ k, W i k * q j (degrees k)) = if i = j then (3 : ℤ) else 0 := by
  decide +kernel

theorem degrees_le : ∀ k, degrees k ≤ 4 := by decide

theorem trace_mixed (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ 37) (inv : ZMod 37)
    (hinv : (ℓ : ZMod 37) * inv = 1) (rE : Fin 2 → ℕ → ℤ)
    (hrE : ∀ a, ∀ n : Fin 5, (27380 : ℤ) * rE a n =
      ∑ b, ME a b * Eisen.jet (Eisen.dilate R373E.e inv) (R373E.w b) n)
    (sdE : Fin 2 → Fin 4 → ℤ)
    (hsdE : ∀ a k, (27380 : ℤ) * sdE a k =
      ∑ b, ME a b * Eisen.jet (Eisen.dilate R373E.e (ℓ : ZMod 37)) (R373E.w b) (degrees k))
    (A D : Matrix (Fin 4) (Fin 4) ℤ) (hK : ∀ k, ℓ * degrees k ≤ 124)
    (hA : ∀ i k, q i (ℓ * degrees k) +
      (if ℓ ∣ degrees k then (ℓ : ℤ) * (![qT 0, qT 1, rE 0, rE 1] i) (degrees k / ℓ) else 0) =
        ∑ j, A j i * q j (degrees k))
    (hD : ∀ i k, (![fun k => qT 0 (degrees k), fun k => qT 1 (degrees k), sdE 0, sdE 1] i) k =
      ∑ j, D j i * q j (degrees k)) :
    fullTrace Δ ℓ hg = ((D * A * A).trace : ℝ) := by
  have hcop : Nat.Coprime ℓ 37 := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg
  set u := ZMod.unitOfCoprime ℓ hcop with hudef
  have hu : (u : ZMod 37) = ℓ := by simp [u, ZMod.coe_unitOfCoprime]
  have hv' : (↑u⁻¹ : ZMod 37) = inv := by
    apply u.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, hu]
    exact hinv.symm
  have hcast : ∀ (x : ℤ) (y : ℂ), ((27380 : ℤ) : ℂ) * (x : ℂ) = y → (x : ℂ) = ((27380 : ℂ))⁻¹ * y := by
    intro x y h
    rw [← h]
    push_cast
    field_simp
  refine fullTrace_of_pivots Δ ℓ hg forms (by rw [genus]) q hq degrees hK W
    (by decide : (3 : ℤ) ≠ 0) pivots ![qT 0, qT 1, rE 0, rE 1] ?_ A hA
    (fun i k => (![fun k => qT 0 (degrees k), fun k => qT 1 (degrees k), sdE 0, sdE 1] i) k) ?_ D hD
  · intro i k _
    have hn : degrees k / ℓ ≤ 4 := le_trans (Nat.div_le_self _ _) (degrees_le k)
    fin_cases i
    · change coeff Δ _ (diamond Δ u (FT 0)) = _
      rw [diaT]; exact hqT 0 _ (by omega)
    · change coeff Δ _ (diamond Δ u (FT 1)) = _
      rw [diaT]; exact hqT 1 _ (by omega)
    · change coeff Δ _ (diamond Δ u (FE 0)) = _
      rw [diaE, hv']
      have h := hrE 0 ⟨degrees k / ℓ, by omega⟩
      have h1 : ((27380 : ℤ) : ℂ) * (rE 0 (degrees k / ℓ) : ℂ) = ∑ b, ((ME 0 b : ℤ) : ℂ) *
          (Eisen.jet (Eisen.dilate R373E.e inv) (R373E.w b) (degrees k / ℓ) : ℂ) := by
        exact_mod_cast h
      have h' := hcast _ _ h1
      simpa using h'.symm
    · change coeff Δ _ (diamond Δ u (FE 1)) = _
      rw [diaE, hv']
      have h := hrE 1 ⟨degrees k / ℓ, by omega⟩
      have h1 : ((27380 : ℤ) : ℂ) * (rE 1 (degrees k / ℓ) : ℂ) = ∑ b, ((ME 1 b : ℤ) : ℂ) *
          (Eisen.jet (Eisen.dilate R373E.e inv) (R373E.w b) (degrees k / ℓ) : ℂ) := by
        exact_mod_cast h
      have h' := hcast _ _ h1
      simpa using h'.symm
  · intro i k
    fin_cases i
    · change coeff Δ _ (diamond Δ u⁻¹ (FT 0)) = _
      rw [diaT]; exact hqT 0 _ (by have := degrees_le k; omega)
    · change coeff Δ _ (diamond Δ u⁻¹ (FT 1)) = _
      rw [diaT]; exact hqT 1 _ (by have := degrees_le k; omega)
    · change coeff Δ _ (diamond Δ u⁻¹ (FE 0)) = _
      rw [diaE, inv_inv, hu]
      have h := hsdE 0 k
      have h1 : ((27380 : ℤ) : ℂ) * (sdE 0 k : ℂ) = ∑ b, ((ME 0 b : ℤ) : ℂ) *
          (Eisen.jet (Eisen.dilate R373E.e (ℓ : ZMod 37)) (R373E.w b) (degrees k) : ℂ) := by
        exact_mod_cast h
      have h' := hcast _ _ h1
      simpa using h'.symm
    · change coeff Δ _ (diamond Δ u⁻¹ (FE 1)) = _
      rw [diaE, inv_inv, hu]
      have h := hsdE 1 k
      have h1 : ((27380 : ℤ) : ℂ) * (sdE 1 k : ℂ) = ∑ b, ((ME 1 b : ℤ) : ℂ) *
          (Eisen.jet (Eisen.dilate R373E.e (ℓ : ZMod 37)) (R373E.w b) (degrees k) : ℂ) := by
        exact_mod_cast h
      have h' := hcast _ _ h1
      simpa using h'.symm

def rE2 : Fin 2 → ℕ → ℤ := fun a n => (![[0, -1, 1, 0, 0], [0, -1, 0, 0, -1]] a).getD n 0

def sdE2 : Fin 2 → Fin 4 → ℤ := !![0, -1, 0, -1; 1, -1, 0, 0]

def A2 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 0, -2, 0, 0; 0, 0, 0, 1; 0, 0, -1, -1]

def D2 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, -1, -1]

/-- `S_2 = 6 ≤ 9 = (2+1)²` on `X_Δ(37)` (exact). -/
theorem trace2 [Fact (Nat.Prime 2)] (hg : ¬ 2 ∣ 37) : fullTrace Δ 2 hg = 6 := by
  have h := trace_mixed 2 hg 19 (by decide) rE2 (by decide +kernel) sdE2 (by decide +kernel)
    A2 D2 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D2 * A2 * A2).trace = 6 := by decide +kernel
  rw [this]
  norm_num

def rE3 : Fin 2 → ℕ → ℤ := fun a n => (![[0, 0, -1, 0, -1], [0, 1, -1, 0, 0]] a).getD n 0

def sdE3 : Fin 2 → Fin 4 → ℤ := !![-1, 1, 0, 0; -1, 0, 0, -1]

def A3 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 2, 0, 0; 0, -3, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def D3 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, -1; 0, 0, 1, 0]

/-- `S_3 = 10 ≤ 16 = (3+1)²` on `X_Δ(37)` (exact). -/
theorem trace3 [Fact (Nat.Prime 3)] (hg : ¬ 3 ∣ 37) : fullTrace Δ 3 hg = 10 := by
  have h := trace_mixed 3 hg 25 (by decide) rE3 (by decide +kernel) sdE3 (by decide +kernel)
    A3 D3 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D3 * A3 * A3).trace = 10 := by decide +kernel
  rw [this]
  norm_num

def rE5 : Fin 2 → ℕ → ℤ := fun a n => (![[0, 0, -1, 0, -1], [0, 1, -1, 0, 0]] a).getD n 0

def sdE5 : Fin 2 → Fin 4 → ℤ := !![-1, 1, 0, 0; -1, 0, 0, -1]

def A5 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 0, -2, 0, 0; 0, 0, -1, -1; 0, 0, 1, 0]

def D5 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, -1; 0, 0, 1, 0]

/-- `S_5 = 6 ≤ 36 = (5+1)²` on `X_Δ(37)` (exact). -/
theorem trace5 [Fact (Nat.Prime 5)] (hg : ¬ 5 ∣ 37) : fullTrace Δ 5 hg = 6 := by
  have h := trace_mixed 5 hg 15 (by decide) rE5 (by decide +kernel) sdE5 (by decide +kernel)
    A5 D5 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D5 * A5 * A5).trace = 6 := by decide +kernel
  rw [this]
  norm_num

def rE7 : Fin 2 → ℕ → ℤ := fun a n => (![[0, 0, -1, 0, -1], [0, 1, -1, 0, 0]] a).getD n 0

def sdE7 : Fin 2 → Fin 4 → ℤ := !![-1, 1, 0, 0; -1, 0, 0, -1]

def A7 : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -2, -2; 0, 0, 2, 0]

def D7 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, -1; 0, 0, 1, 0]

/-- `S_7 = 10 ≤ 64 = (7+1)²` on `X_Δ(37)` (exact). -/
theorem trace7 [Fact (Nat.Prime 7)] (hg : ¬ 7 ∣ 37) : fullTrace Δ 7 hg = 10 := by
  have h := trace_mixed 7 hg 16 (by decide) rE7 (by decide +kernel) sdE7 (by decide +kernel)
    A7 D7 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D7 * A7 * A7).trace = 10 := by decide +kernel
  rw [this]
  norm_num

def rE11 : Fin 2 → ℕ → ℤ := fun a n => (![[0, 1, 0, 0, 1], [0, 0, 1, 0, 1]] a).getD n 0

def sdE11 : Fin 2 → Fin 4 → ℤ := !![1, 0, 0, 1; 0, 1, 0, 1]

def A11 : Matrix (Fin 4) (Fin 4) ℤ := !![3, 4, 0, 0; 0, -5, 0, 0; 0, 0, -2, 0; 0, 0, 0, -2]

def D11 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- `S_11 = 42 ≤ 144 = (11+1)²` on `X_Δ(37)` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 37) : fullTrace Δ 11 hg = 42 := by
  have h := trace_mixed 11 hg 27 (by decide) rE11 (by decide +kernel) sdE11 (by decide +kernel)
    A11 D11 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D11 * A11 * A11).trace = 42 := by decide +kernel
  rw [this]
  norm_num

def rE13 : Fin 2 → ℕ → ℤ := fun a n => (![[0, 0, -1, 0, -1], [0, 1, -1, 0, 0]] a).getD n 0

def sdE13 : Fin 2 → Fin 4 → ℤ := !![-1, 1, 0, 0; -1, 0, 0, -1]

def A13 : Matrix (Fin 4) (Fin 4) ℤ := !![-4, -1, 0, 0; 0, -2, 0, 0; 0, 0, 2, 2; 0, 0, -2, 0]

def D13 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, -1; 0, 0, 1, 0]

/-- `S_13 = 28 ≤ 196 = (13+1)²` on `X_Δ(37)` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 37) : fullTrace Δ 13 hg = 28 := by
  have h := trace_mixed 13 hg 20 (by decide) rE13 (by decide +kernel) sdE13 (by decide +kernel)
    A13 D13 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D13 * A13 * A13).trace = 28 := by decide +kernel
  rw [this]
  norm_num

def rE17 : Fin 2 → ℕ → ℤ := fun a n => (![[0, -1, 1, 0, 0], [0, -1, 0, 0, -1]] a).getD n 0

def sdE17 : Fin 2 → Fin 4 → ℤ := !![0, -1, 0, -1; 1, -1, 0, 0]

def A17 : Matrix (Fin 4) (Fin 4) ℤ := !![6, 3, 0, 0; 0, 0, 0, 0; 0, 0, 0, 3; 0, 0, -3, -3]

def D17 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, -1, -1]

/-- `S_17 = 54 ≤ 324 = (17+1)²` on `X_Δ(37)` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 37) : fullTrace Δ 17 hg = 54 := by
  have h := trace_mixed 17 hg 24 (by decide) rE17 (by decide +kernel) sdE17 (by decide +kernel)
    A17 D17 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D17 * A17 * A17).trace = 54 := by decide +kernel
  rw [this]
  norm_num

def rE19 : Fin 2 → ℕ → ℤ := fun a n => (![[0, 0, -1, 0, -1], [0, 1, -1, 0, 0]] a).getD n 0

def sdE19 : Fin 2 → Fin 4 → ℤ := !![-1, 1, 0, 0; -1, 0, 0, -1]

def A19 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 1, 0, 0; 0, 0, 0, 0; 0, 0, 6, 6; 0, 0, -6, 0]

def D19 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, -1; 0, 0, 1, 0]

/-- `S_19 = 76 ≤ 400 = (19+1)²` on `X_Δ(37)` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 37) : fullTrace Δ 19 hg = 76 := by
  have h := trace_mixed 19 hg 2 (by decide) rE19 (by decide +kernel) sdE19 (by decide +kernel)
    A19 D19 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D19 * A19 * A19).trace = 76 := by decide +kernel
  rw [this]
  norm_num

def rE23 : Fin 2 → ℕ → ℤ := fun a n => (![[0, 1, 0, 0, 1], [0, 0, 1, 0, 1]] a).getD n 0

def sdE23 : Fin 2 → Fin 4 → ℤ := !![1, 0, 0, 1; 0, 1, 0, 1]

def A23 : Matrix (Fin 4) (Fin 4) ℤ := !![6, 2, 0, 0; 0, 2, 0, 0; 0, 0, -4, 0; 0, 0, 0, -4]

def D23 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- `S_23 = 72 ≤ 576 = (23+1)²` on `X_Δ(37)` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 37) : fullTrace Δ 23 hg = 72 := by
  have h := trace_mixed 23 hg 29 (by decide) rE23 (by decide +kernel) sdE23 (by decide +kernel)
    A23 D23 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D23 * A23 * A23).trace = 72 := by decide +kernel
  rw [this]
  norm_num

def rE29 : Fin 2 → ℕ → ℤ := fun a n => (![[0, 1, 0, 0, 1], [0, 0, 1, 0, 1]] a).getD n 0

def sdE29 : Fin 2 → Fin 4 → ℤ := !![1, 0, 0, 1; 0, 1, 0, 1]

def A29 : Matrix (Fin 4) (Fin 4) ℤ := !![-6, -6, 0, 0; 0, 6, 0, 0; 0, 0, 9, 0; 0, 0, 0, 9]

def D29 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- `S_29 = 234 ≤ 900 = (29+1)²` on `X_Δ(37)` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 37) : fullTrace Δ 29 hg = 234 := by
  have h := trace_mixed 29 hg 23 (by decide) rE29 (by decide +kernel) sdE29 (by decide +kernel)
    A29 D29 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D29 * A29 * A29).trace = 234 := by decide +kernel
  rw [this]
  norm_num

def rE31 : Fin 2 → ℕ → ℤ := fun a n => (![[0, 1, 0, 0, 1], [0, 0, 1, 0, 1]] a).getD n 0

def sdE31 : Fin 2 → Fin 4 → ℤ := !![1, 0, 0, 1; 0, 1, 0, 1]

def A31 : Matrix (Fin 4) (Fin 4) ℤ := !![-4, 0, 0, 0; 0, -4, 0, 0; 0, 0, -10, 0; 0, 0, 0, -10]

def D31 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- `S_31 = 232 ≤ 1024 = (31+1)²` on `X_Δ(37)` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 37) : fullTrace Δ 31 hg = 232 := by
  have h := trace_mixed 31 hg 6 (by decide) rE31 (by decide +kernel) sdE31 (by decide +kernel)
    A31 D31 (by decide) (by decide +kernel) (by decide +kernel)
  rw [h]
  have : (D31 * A31 * A31).trace = 232 := by decide +kernel
  rw [this]
  norm_num

theorem printed_mem : (37, 0x10ac804d42) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X_Δ(37)`, `Δ` = mask `0x10ac804d42`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 37 Δ := by
  apply Paper60.SFScan.not_scanOK_of_trace_le printed_mem valid
  intro ℓ hℓ hg hl
  interval_cases ℓ
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace2 hg).le.trans (by norm_num)
  · exact (trace3 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace5 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace7 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace11 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace13 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace17 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace19 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace23 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace29 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace31 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd (by norm_num) hg

end

end Paper60.SFScan.R373

#print axioms Paper60.SFScan.R373.scan_fails
