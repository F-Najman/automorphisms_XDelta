import CheckFourierDeck40
import CheckFourierTateRealization
import CheckFourierClassification
import CheckHecke40Compare

/-! Section 8, Table 1, row 16. The representation in the Frobenius
separation criterion is the actual action on the rational 2-adic Tate
module. Good reduction at 7 gives the quadratic, and conjugation by the
diamond adjusts the Frobenius convention. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Paper60.Row40Hecke.Realization

open ModularCurve AlgebraicCurve Paper60.OggPort Paper60.OggPort.TateRealization
open Paper60.OggHecke MvPolynomial
open scoped TensorProduct

noncomputable section

local notation "Qb" => AlgebraicClosure ℚ
local notation "V" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH 40 Da)
local notation "U" => Analytic.Aut (gammaDelta 40 Da)
local notation "H" => op 40 Da 2 (CohCarrier.Gen.T 7 (by decide) (by simp) (by decide))
local notation "E" => op 40 Da 2 (CohCarrier.Gen.dia d7)
local notation "D" => op 40 Da 2 (CohCarrier.Gen.dia d9)
local notation "B₊" => ((E ^ 3 * H ^ 2 - 4) * (E ^ 3 * H ^ 2 - 16) : Module.End ℚ_[2] V)

private theorem cancel_double (v : V) (h : v + v = 0) : v = 0 := by
  have he : (2 : ℚ_[2]) • v = 0 := by rwa [two_smul]
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem plus (h : B₊ * (1 + E ^ 2) = 0) (v : V) (hv : (E ^ 2) v = v) :
    B₊ v = 0 := by
  have he := DFunLike.congr_fun h v
  rw [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, hv, map_add,
    LinearMap.zero_apply] at he
  exact cancel_double _ he

theorem minus (h : H * (1 - E ^ 2) = 0) (v : V) (hv : (E ^ 2) v = -v) :
    H v = 0 := by
  have he := DFunLike.congr_fun h v
  rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hv, sub_neg_eq_add, map_add,
    LinearMap.zero_apply] at he
  exact cancel_double _ he

/-- All the arithmetic data for the separation argument, with just the
simultaneous Hecke identities left as inputs. -/
theorem row16_of_tate
    (hs : E ^ 2 = D) (hf : E ^ 4 = 1)
    (hplus : B₊ * (1 + E ^ 2) = 0) (hminus : H * (1 - E ^ 2) = 0) :
    Nat.card U = 64 ∧ ∀ u : U, Analytic.IsModular u := by
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨7, by decide⟩
  let ι : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hg := row16_genus_ge_two
  have hHE : Commute H E := hecke_diamond 40 Da 2 (by decide : Nat.Prime 7) (by decide)
  have hq : (E * frob 40 Da 2 σ) ^ 2 - H * (E * frob 40 Da 2 σ) + 7 * E = 0 := by
    have h := twisted_quadratic 40 Da 2 σ (by decide : Nat.Prime 7) (by decide) (by decide) A hA hσ
    rw [Nat.cast_ofNat] at h
    exact h
  exact row16_of_frobenius_realization (E * frob 40 Da 2 σ) H E (rep 40 Da 2 ι hg)
    (twistedAction 40 Da ι hg σ d7) (faithful 40 Da 2 ι hg) (equivariant 40 Da 2 ι hg σ d7)
    (hHE.symm.mul_left (frob_commutes 40 Da 2 σ _))
    ((Commute.refl E).mul_left (frob_commutes 40 Da 2 σ _))
    hHE hq hf (plus hplus) (minus hminus) (fourierAutEquiv_d9_mem ι hg)
    (fourierAutEquiv_d9_ne_one ι hg) ((rep_diamond 40 Da 2 ι hg d9).trans hs.symm)

abbrev xH : MvPolynomial (GoodHeckeGen 40 ∅) ℤ :=
  X (.inl ⟨7, by decide, by decide, by simp⟩)
abbrev xE : MvPolynomial (GoodHeckeGen 40 ∅) ℤ := X (.inr d7)
abbrev xD : MvPolynomial (GoodHeckeGen 40 ∅) ℤ := X (.inr d9)
local notation "C" => cuspHeckeEval 40 Da ∅

theorem row16_of_cusp
    (hs : C (xE ^ 2 - xD) = 0)
    (hf : C (xE ^ 4 - 1) = 0)
    (hplus : C ((xE ^ 3 * xH ^ 2 - 4) * (xE ^ 3 * xH ^ 2 - 16) * (1 + xE ^ 2)) = 0)
    (hminus : C (xH * (1 - xE ^ 2)) = 0) :
    Nat.card U = 64 ∧ ∀ u : U, Analytic.IsModular u := by
  obtain ⟨r, hr, hd, hk⟩ := exists_eval 40 Da 2 (by decide : Nat.Prime 7) (by decide)
  have hH : r xH = H := hr
  have hE : r xE = E := hd d7
  have hD : r xD = D := hd d9
  apply row16_of_tate
  · simpa only [map_sub, map_pow, hE, hD, sub_eq_zero] using hk _ hs
  · simpa only [map_sub, map_pow, map_one, hE, sub_eq_zero] using hk _ hf
  · simpa only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, hH, hE] using hk _ hplus
  · simpa only [map_mul, map_sub, map_pow, map_one, hH, hE] using hk _ hminus

/-- The remaining input is entirely on the nine-dimensional complex cusp
space. No Tate-module or descent hypothesis remains. -/
theorem row16_of_vanishing (hminus : ∀ f : SX, delta f = -f → T7X f = 0) :
    Nat.card U = 64 ∧ ∀ u : U, Analytic.IsModular u :=
  row16_of_cusp Compare.cusp_square Compare.cusp_fourth Compare.cusp_plus
    (Compare.cusp_minus hminus)

theorem row16_fourier_of_vanishing (ι : Qb →ₐ[ℚ] ℂ)
    (hminus : ∀ f : SX, delta f = -f → T7X f = 0) :
    let K := xHFunctionFieldBar 40 Da
    Nat.card (K ≃ₐ[Qb] K) = 64 ∧ ∀ a : K ≃ₐ[Qb] K, IsFourierModular 40 Da ι a := by
  obtain ⟨hc, hm⟩ := row16_of_vanishing hminus
  exact ⟨(card_fourierAut_eq_analytic 40 Da row16_genus_ge_two).trans hc,
    (fourier_all_modular_iff 40 Da ι row16_genus_ge_two).mpr hm⟩

#print axioms row16_of_vanishing
#print axioms row16_fourier_of_vanishing
#print axioms plus
#print axioms minus
#print axioms row16_of_tate
#print axioms row16_of_cusp

end
end Paper60.Row40Hecke.Realization
