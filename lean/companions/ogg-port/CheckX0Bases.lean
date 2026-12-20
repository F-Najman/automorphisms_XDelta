import Paper60.OpusBases.X34.Classification
import Paper60.OpusBases.X43.Classification
import Paper60.OpusBases.X57.Classification
import Paper60.OpusBases.X80.Classification
import Paper60.OpusBases.X98.Classification
import Paper60.OpusBases.X100.Classification
import Paper60.OpusBases.X61.Classification
import Paper60.OpusBases.X60.Classification
import Paper60.OpusBases.W31.Full
import Paper60.OpusBases.W29.Full
import Paper60.OpusBases.X81.Classification
import Paper60.OpusBases.X54.Classification
import Paper60.OpusBases.X45.Classification
import Paper60.OpusBases.X44.Classification
import Paper60.OpusBases.X38.Classification
import Paper60.OpusBases.X42.Classification
import Paper60.OpusBases.X56.Classification
import Paper60.OpusBases.L22Full
import Paper60.OpusBases.H23Full
import Paper60.OpusBases.L28Full
import Paper60.OpusBases.O30Full
import Paper60.OpusBases.O33Full
import Paper60.OpusBases.O35Full
import Paper60.OpusBases.Curve40
import Paper60.OpusBases.After56.W26Full
import Paper60.OpusBases.After56.W39Full
import Paper60.OpusBases.After56.W50Full
import CheckFourierClassification
import Paper60.X0Aut.Level48
import Paper60.X0Batch.Level64
import Paper60.X0Batch.Section8a

/-! Arithmetic counts for the ordinary X₀ curves of Section 8(a). -/
set_option autoImplicit false

namespace Paper60.X0Aut
open ModularCurve AlgebraicCurve OggPort X0Batch
local notation "Qb" => AlgebraicClosure ℚ

private theorem to_fourier (N : ℕ) [NeZero N] (g m : ℕ) (ι : Qb →ₐ[ℚ] ℂ)
    (hg : 2 ≤ g) (h : Analytic.genus (gammaDelta N ⊤) = g ∧
      Nat.card (Analytic.Aut (gammaDelta N ⊤)) = m ∧
      ∀ u : Analytic.Aut (gammaDelta N ⊤), Analytic.IsModular u) :
    let K := xHFunctionFieldBar N ⊤
    genusFF Qb K = g ∧ Nat.card (K ≃ₐ[Qb] K) = m ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular N ⊤ ι a := by
  have h2 := hg.trans h.1.ge
  exact ⟨(Specialization.genusFF_eq_analyticGenus N ⊤).trans h.1,
    (card_fourierAut_eq_analytic N ⊤ h2).trans h.2.1,
    (fourier_all_modular_iff N ⊤ ι h2).mpr h.2.2⟩

theorem X0_22_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 22 ⊤
    genusFF Qb K = 2 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 22 ⊤ ι a :=
  to_fourier 22 2 4 ι (by decide) OpusBases.L22.X0_22_full_aut

#print axioms X0_22_fourier_full_aut

theorem X0_23_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 23 ⊤
    genusFF Qb K = 2 ∧ Nat.card (K ≃ₐ[Qb] K) = 2 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 23 ⊤ ι a :=
  to_fourier 23 2 2 ι (by decide) OpusBases.H23.X0_23_full_aut

#print axioms X0_23_fourier_full_aut

theorem X0_26_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 26 ⊤
    genusFF Qb K = 2 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 26 ⊤ ι a :=
  to_fourier 26 2 4 ι (by decide) OpusBases.After56.W26.X0_26_full_aut

#print axioms X0_26_fourier_full_aut

theorem X0_28_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 28 ⊤
    genusFF Qb K = 2 ∧ Nat.card (K ≃ₐ[Qb] K) = 12 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 28 ⊤ ι a :=
  to_fourier 28 2 12 ι (by decide) OpusBases.L28.X0_28_full_aut

#print axioms X0_28_fourier_full_aut

theorem X0_30_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 30 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 8 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 30 ⊤ ι a :=
  to_fourier 30 3 8 ι (by decide) OpusBases.O30.X0_30_full_aut

#print axioms X0_30_fourier_full_aut

theorem X0_33_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 33 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 33 ⊤ ι a :=
  to_fourier 33 3 4 ι (by decide) OpusBases.O33.X0_33_full_aut

#print axioms X0_33_fourier_full_aut

theorem X0_35_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 35 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 35 ⊤ ι a :=
  to_fourier 35 3 4 ι (by decide) OpusBases.O35.X0_35_full_aut

#print axioms X0_35_fourier_full_aut

theorem X0_38_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 38 ⊤
    genusFF Qb K = 4 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 38 ⊤ ι a :=
  to_fourier 38 4 4 ι (by decide) OpusBases.X38.full38

#print axioms X0_38_fourier_full_aut

theorem X0_39_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 39 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 39 ⊤ ι a :=
  to_fourier 39 3 4 ι (by decide) OpusBases.After56.W39.X0_39_full_aut

#print axioms X0_39_fourier_full_aut

theorem X0_40_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 40 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 16 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 40 ⊤ ι a :=
  to_fourier 40 3 16 ι (by decide) OpusBases.Level40.X0_40_full_aut

#print axioms X0_40_fourier_full_aut

theorem X0_42_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 42 ⊤
    genusFF Qb K = 5 ∧ Nat.card (K ≃ₐ[Qb] K) = 8 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 42 ⊤ ι a :=
  to_fourier 42 5 8 ι (by decide) OpusBases.X42.full42

#print axioms X0_42_fourier_full_aut

theorem X0_56_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 56 ⊤
    genusFF Qb K = 5 ∧ Nat.card (K ≃ₐ[Qb] K) = 16 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 56 ⊤ ι a :=
  to_fourier 56 5 16 ι (by decide) OpusBases.X56.full56

#print axioms X0_56_fourier_full_aut

theorem X0_44_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 44 ⊤
    genusFF Qb K = 4 ∧ Nat.card (K ≃ₐ[Qb] K) = 12 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 44 ⊤ ι a :=
  to_fourier 44 4 12 ι (by decide) OpusBases.X44.full44

#print axioms X0_44_fourier_full_aut

theorem X0_45_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 45 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 24 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 45 ⊤ ι a :=
  to_fourier 45 3 24 ι (by decide) OpusBases.X45.full45

#print axioms X0_45_fourier_full_aut

theorem X0_29_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 29 ⊤
    genusFF Qb K = 2 ∧ Nat.card (K ≃ₐ[Qb] K) = 2 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 29 ⊤ ι a :=
  to_fourier 29 2 2 ι (by decide) OpusBases.W29.X0_29_full_aut

#print axioms X0_29_fourier_full_aut

theorem X0_31_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 31 ⊤
    genusFF Qb K = 2 ∧ Nat.card (K ≃ₐ[Qb] K) = 2 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 31 ⊤ ι a :=
  to_fourier 31 2 2 ι (by decide) OpusBases.W31.X0_31_full_aut

#print axioms X0_31_fourier_full_aut

theorem X0_60_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 60 ⊤
    genusFF Qb K = 7 ∧ Nat.card (K ≃ₐ[Qb] K) = 24 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 60 ⊤ ι a :=
  to_fourier 60 7 24 ι (by decide) OpusBases.X60.full60

#print axioms X0_60_fourier_full_aut

theorem X0_61_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 61 ⊤
    genusFF Qb K = 4 ∧ Nat.card (K ≃ₐ[Qb] K) = 2 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 61 ⊤ ι a :=
  to_fourier 61 4 2 ι (by decide) OpusBases.X61.full61

#print axioms X0_61_fourier_full_aut

theorem X0_48_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 48 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 48 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 48 ⊤ ι a :=
  to_fourier 48 3 48 ι (by decide) X0_48_full_aut

theorem X0_50_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 50 ⊤
    genusFF Qb K = 2 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 50 ⊤ ι a :=
  to_fourier 50 2 4 ι (by decide) OpusBases.After56.W50.X0_50_full_aut

#print axioms X0_50_fourier_full_aut

theorem X0_54_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 54 ⊤
    genusFF Qb K = 4 ∧ Nat.card (K ≃ₐ[Qb] K) = 36 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 54 ⊤ ι a :=
  to_fourier 54 4 36 ι (by decide) OpusBases.X54.full54

#print axioms X0_54_fourier_full_aut

theorem X0_72_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 72 ⊤
    genusFF Qb K = 5 ∧ Nat.card (K ≃ₐ[Qb] K) = 96 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 72 ⊤ ι a :=
  to_fourier 72 5 96 ι (by decide) X0_72_full_aut

theorem X0_64_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 64 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 96 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 64 ⊤ ι a :=
  to_fourier 64 3 96 ι (by decide) X0_64_full_aut

theorem X0_81_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 81 ⊤
    genusFF Qb K = 4 ∧ Nat.card (K ≃ₐ[Qb] K) = 18 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 81 ⊤ ι a :=
  to_fourier 81 4 18 ι (by decide) OpusBases.X81.full81

#print axioms X0_81_fourier_full_aut

theorem X0_34_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 34 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 34 ⊤ ι a :=
  to_fourier 34 3 4 ι (by decide) OpusBases.X34.full34

#print axioms X0_34_fourier_full_aut

theorem X0_43_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 43 ⊤
    genusFF Qb K = 3 ∧ Nat.card (K ≃ₐ[Qb] K) = 2 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 43 ⊤ ι a :=
  to_fourier 43 3 2 ι (by decide) OpusBases.X43.full43

#print axioms X0_43_fourier_full_aut

theorem X0_57_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 57 ⊤
    genusFF Qb K = 5 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 57 ⊤ ι a :=
  to_fourier 57 5 4 ι (by decide) OpusBases.X57.full57

#print axioms X0_57_fourier_full_aut

theorem X0_80_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 80 ⊤
    genusFF Qb K = 7 ∧ Nat.card (K ≃ₐ[Qb] K) = 48 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 80 ⊤ ι a :=
  to_fourier 80 7 48 ι (by decide) OpusBases.X80.full80

#print axioms X0_80_fourier_full_aut

theorem X0_98_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 98 ⊤
    genusFF Qb K = 7 ∧ Nat.card (K ≃ₐ[Qb] K) = 4 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 98 ⊤ ι a :=
  to_fourier 98 7 4 ι (by decide) OpusBases.X98.full98

#print axioms X0_98_fourier_full_aut

theorem X0_100_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 100 ⊤
    genusFF Qb K = 7 ∧ Nat.card (K ≃ₐ[Qb] K) = 12 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 100 ⊤ ι a :=
  to_fourier 100 7 12 ι (by decide) OpusBases.X100.full100

#print axioms X0_100_fourier_full_aut

theorem X0_144_fourier_full_aut (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 144 ⊤
    genusFF Qb K = 13 ∧ Nat.card (K ≃ₐ[Qb] K) = 288 ∧
      ∀ a : K ≃ₐ[Qb] K, IsFourierModular 144 ⊤ ι a :=
  to_fourier 144 13 288 ι (by decide) X0_144_full_aut

/-- The earlier candidate bound at 128. CheckOpusFourOrders proves the exact order. -/
theorem X0_128_fourier_candidates (ι : Qb →ₐ[ℚ] ℂ) :
    let K := xHFunctionFieldBar 128 ⊤
    let G := K ≃ₐ[Qb] K
    genusFF Qb K = 9 ∧ (Nat.card G = 128 ∨ Nat.card G = 384) ∧
      ((∀ a : G, IsFourierModular 128 ⊤ ι a) ↔ Nat.card G = 128) := by
  have hg : 2 ≤ Analytic.genus (gammaDelta 128 ⊤) := by rw [genus128]; decide
  dsimp only
  rw [Specialization.genusFF_eq_analyticGenus, card_fourierAut_eq_analytic 128 ⊤ hg,
    fourier_all_modular_iff 128 ⊤ ι hg]
  exact ⟨genus128, X0_128_candidates, X0_128_all_modular_iff⟩

/-- On each of the 37 ordinary curves the arithmetic genus and modular order
are the listed ones. A nonmodular automorphism forces at least twice that order. -/
theorem section8a_fourier (ι : Qb →ₐ[ℚ] ℂ) (r : X0Row) (hr : r ∈ section8a) :
    letI : NeZero r.N := ⟨r.pos.ne'⟩
    let K := xHFunctionFieldBar r.N ⊤
    let G := K ≃ₐ[Qb] K
    genusFF Qb K = r.g ∧ Nat.card {a : G // IsFourierModular r.N ⊤ ι a} = r.modular ∧
      ((∃ a : G, ¬ IsFourierModular r.N ⊤ ι a) → 2 * r.modular ≤ Nat.card G) := by
  have : NeZero r.N := ⟨r.pos.ne'⟩
  obtain ⟨hg, hm⟩ := section8a_holds r hr
  have h2 := (section8a_genus_ge_two r hr).trans hg.ge
  dsimp only
  rw [Specialization.genusFF_eq_analyticGenus, card_fourier_modular r.N ⊤ ι h2,
    exists_fourier_nonmodular_iff r.N ⊤ ι h2, card_fourierAut_eq_analytic r.N ⊤ h2]
  exact ⟨hg, hm, fun ⟨u, hu⟩ => section8a_two_mul_le_of_nonmodular r hr u hu⟩

#print axioms X0_48_fourier_full_aut
#print axioms X0_72_fourier_full_aut
#print axioms X0_64_fourier_full_aut
#print axioms X0_144_fourier_full_aut
#print axioms X0_128_fourier_candidates
#print axioms section8a_fourier
end Paper60.X0Aut
