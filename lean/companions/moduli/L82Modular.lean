import L82Level40
import L82Level48
import L82Level72
import L82Apply60
import L82Apply69
import L82Apply120
import L82Apply72b
import L82Apply96
import MarkedBaseChange
import MarkedTheorem11
import CheckFourierClassification
import CheckX0Bases
import Check69
import Check120
import Grid96Orders
import Paper60.Row40.Classification
import Paper60.AutomorphismLiftingWork.Level48
import Paper60.AutomorphismLiftingWork.Level72

/-! # From Lemma 8.2 to "all automorphisms are modular" (Worker 1)

`DescentConclusion h R S ι` (Maps bundle) has as third conjunct: if every automorphism of the
marked curve `S` of `X_{Δ'}(N)` is modular, then so is every automorphism of the marked curve `R`
of `X_Δ(N)`. Modularity is `Paper60.MarkedCurve.IsModular ι R u :=
IsFourierModular N Δ ι (SectionThree.pull R u)` (companions/moduli/MarkedTheorem11.lean).

Downstairs modularity is taken from analytic / Fourier-field classifications of the
downstairs curve ONLY, never from the marked Theorem 1.1 (`MarkedCurve.theorem11`):

| upstairs (row) | Δ' | Lemma 8.2 input | downstairs source |
|---|---|---|---|
| 60 (29)  | ⊤ | w2 `lemma82_60`        | `Paper60.X0Aut.X0_60_fourier_full_aut` (CheckX0Bases; `OpusBases.X60.full60`) |
| 69 (32)  | ⊤ | w2 `lemma82_69`        | `Paper60.X0Aut.X0_69_fourier_full_aut` (Check69; `OpusBases.X69.full69`, point counts at 17, 41) |
| 120 (38) | ⊤ | w2 `lemma82_120`       | `Paper60.X0Aut.X0_120_fourier_full_aut` (Check120; `X120.full120`) |
| 72⟨23,53⟩ (33) | ⊤ | w2 `lemma82_72_23_53` | `Paper60.X0Aut.X0_72_fourier_full_aut` (CheckX0Bases; `X0Aut.X0_72_full_aut`, Hurwitz) |
| 96 (37)  | ⊤ | w2 `lemma82_96`        | `Paper60.X0_96_fourier_full_aut` (Grid96Orders; `X0Aut.X0_96_full_aut`) |
| 40 (16)  | Db = row 17 | w1 `lemma82_40_intermediate` | `Paper60.table1_row17_genus_full_aut` (Row40/Classification) |
| 48 (23)  | Db = row 24 | w1 `lemma82_48_intermediate` | `Paper60.table1_row24_genus_full_aut` (AutomorphismLiftingWork/Level48, Hurwitz) |
| 72⟨47⟩ (34) | Db = row 35 | w1 `lemma82_72_intermediate` | `Paper60.table1_row35_genus_full_aut` (AutomorphismLiftingWork/Level72, Hurwitz) |

The X₀(N) sources are X₀(N)-specific (independent of all Table 1 rows). The three intermediate
sources are other Table 1 rows (17, 24, 35), independent of the upstairs rows (16, 23, 34).
Analytic statements are transferred by `OggPort.fourier_all_modular_iff`.

Dependency check (transitive constant closure, 2026-12-22): none of the five X₀(N) sources uses any
constant whose name contains `theorem11`, `MarkedClassification`, `Corollaries.arithmetic`,
`table1_row` or `Table1Row`; each of `table1_row17/24/35_genus_full_aut` uses no other Table 1 row
theorem and not the marked Theorem 1.1. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82.Modular

open ModularCurve AlgebraicCurve Paper60.OggPort Paper60.Arithmetic Paper60.Forget

local notation "Qbar" => AlgebraicClosure ℚ

section Generic
variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ} {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

/-- The third conjunct of Lemma 8.2's conclusion. -/
theorem modular_of_descent {h : Δ ≤ Δ'} {R : RationalCurve N Δ κ} {S : RationalCurve N Δ' κ}
    {ι : Qbar →ₐ[ℚ] ℂ} (hD : DescentConclusion h R S ι)
    (hS : ∀ v : SectionThree.CurveAut S, MarkedCurve.IsModular ι S v) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u :=
  hD.2.2 hS

/-- Fourier-field modularity of all automorphisms gives marked modularity. -/
theorem marked_of_fourier (S : RationalCurve N Δ κ) (ι : Qbar →ₐ[ℚ] ℂ)
    (h : ∀ a : xHFunctionFieldBar N Δ ≃ₐ[Qbar] xHFunctionFieldBar N Δ, IsFourierModular N Δ ι a) :
    ∀ v : SectionThree.CurveAut S, MarkedCurve.IsModular ι S v :=
  fun v => h (SectionThree.pull S v)

/-- Analytic modularity of all automorphisms (genus ≥ 2) gives marked modularity. -/
theorem marked_of_analytic (S : RationalCurve N Δ κ) (ι : Qbar →ₐ[ℚ] ℂ)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (h : ∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u) :
    ∀ v : SectionThree.CurveAut S, MarkedCurve.IsModular ι S v :=
  marked_of_fourier S ι ((fourier_all_modular_iff N Δ ι hg).mpr h)

end Generic

/-! ## Levels with Δ' = (ℤ/N)ˣ (Worker 2's Lemma 8.2 applications; X₀(N) downstairs) -/

/-- All automorphisms of `X_Δ(60)`, `Δ = ⟨−1,43,11⟩`, are modular, via Lemma 8.2(a) over
`X₀(60)`; downstairs: `X0Aut.X0_60_fourier_full_aut`. -/
theorem modular_60 (κ : CyclotomicField 60 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 60 Paper60.X0Batch.Ramified60.Da κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 60 (⊤ : Subgroup (ZMod 60)ˣ) κ
  exact modular_of_descent (lemma82_60 κ R S ι)
    (marked_of_fourier S ι (Paper60.X0Aut.X0_60_fourier_full_aut ι).2.2)

/-- All automorphisms of `X_Δ(69)`, `Δ = ⟨−1,44⟩`, are modular, via Lemma 8.2(a) over
`X₀(69)`; downstairs: `X0Aut.X0_69_fourier_full_aut`. -/
theorem modular_69 (κ : CyclotomicField 69 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 69 Paper60.X0Batch.Cover69.Da κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 69 (⊤ : Subgroup (ZMod 69)ˣ) κ
  exact modular_of_descent (lemma82_69 κ R S ι)
    (marked_of_fourier S ι (Paper60.X0Aut.X0_69_fourier_full_aut ι).2.2)

/-- All automorphisms of `X_Δ(120)`, `Δ = ⟨−1,7,71,61⟩`, are modular, via Lemma 8.2(a) over
`X₀(120)`; downstairs: `X0Aut.X0_120_fourier_full_aut`. -/
theorem modular_120 (κ : CyclotomicField 120 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 120 Paper60.OpusFour.Unramified120.Da κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 120 (⊤ : Subgroup (ZMod 120)ˣ) κ
  exact modular_of_descent (lemma82_120 κ R S ι)
    (marked_of_fourier S ι (Paper60.X0Aut.X0_120_fourier_full_aut ι).2.2)

/-- All automorphisms of `X_Δ(72)`, `Δ = ⟨−1,23,53⟩`, are modular, via Lemma 8.2(a) over
`X₀(72)`; downstairs: `X0Aut.X0_72_fourier_full_aut`. -/
theorem modular_72_23_53 (κ : CyclotomicField 72 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 72 Paper60.Table1Row33.L72b.Da κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 72 (⊤ : Subgroup (ZMod 72)ˣ) κ
  exact modular_of_descent (lemma82_72_23_53 κ R S ι)
    (marked_of_fourier S ι (Paper60.X0Aut.X0_72_fourier_full_aut ι).2.2)

/-- All automorphisms of `X_Δ(96)`, `Δ = ⟨−1,43,95⟩`, are modular, via Lemma 8.2(a) over
`X₀(96)`; downstairs: `X0_96_fourier_full_aut`. -/
theorem modular_96 (κ : CyclotomicField 96 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 96 Paper60.Row96Hecke.Da κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 96 (⊤ : Subgroup (ZMod 96)ˣ) κ
  exact modular_of_descent (lemma82_96 κ R S ι)
    (marked_of_fourier S ι (Paper60.X0_96_fourier_full_aut ι).2.2)

/-! ## Index-four levels, via the INTERMEDIATE cover Δ ⊂ Db (not the paper's Δ') -/

/-- All automorphisms of `X_Δ(40)`, `Δ = ⟨−1,21⟩`, are modular, via Lemma 8.2(a) applied to the
intermediate cover over `X_Db(40)`, `Db = ⟨−1,9,21,31⟩` (row 17), NOT the paper's `Δ' = (ℤ/40)ˣ`;
downstairs: `table1_row17_genus_full_aut`. -/
theorem modular_40 (κ : CyclotomicField 40 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 40 Paper60.Row40Hecke.Da κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 40 Paper60.Row40Hecke.Db κ
  have h := Paper60.table1_row17_genus_full_aut
  exact modular_of_descent (Level40.lemma82_40_intermediate R S ι)
    (marked_of_analytic S ι (h.1.symm ▸ (by decide)) h.2.2)

/-- All automorphisms of `X_Δ(48)`, `Δ = ⟨−1,25,47⟩`, are modular, via Lemma 8.2(a) applied to
the intermediate cover over `X_Db(48)`, `Db = ⟨−1,37,47⟩` (row 24), NOT the paper's
`Δ' = (ℤ/48)ˣ`; downstairs: `table1_row24_genus_full_aut`. -/
theorem modular_48 (κ : CyclotomicField 48 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 48 Paper60.Row48Hecke.Da κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 48 Paper60.Row48Hecke.Db κ
  have h := Paper60.table1_row24_genus_full_aut
  exact modular_of_descent (Level48.lemma82_48_intermediate R S ι)
    (marked_of_analytic S ι (h.1.symm ▸ (by decide)) h.2.2)

/-- All automorphisms of `X_Δ(72)`, `Δ = ⟨−1,47⟩`, are modular, via Lemma 8.2(a) applied to
the intermediate cover over `X_Db(72)`, `Db = ⟨−1,47,37⟩` (row 35), NOT the paper's
`Δ' = (ℤ/72)ˣ`; downstairs: `table1_row35_genus_full_aut`. -/
theorem modular_72_47 (κ : CyclotomicField 72 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 72 Paper60.Row72Hecke.Da κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 72 Paper60.Row72Hecke.Db κ
  have h := Paper60.table1_row35_genus_full_aut
  exact modular_of_descent (Level72.lemma82_72_intermediate R S ι)
    (marked_of_analytic S ι (h.1.symm ▸ (by decide)) h.2.2)

end Paper60.Lemma82.Modular

#print axioms Paper60.Lemma82.Modular.modular_of_descent
#print axioms Paper60.Lemma82.Modular.marked_of_analytic
#print axioms Paper60.Lemma82.Modular.modular_60
#print axioms Paper60.Lemma82.Modular.modular_69
#print axioms Paper60.Lemma82.Modular.modular_120
#print axioms Paper60.Lemma82.Modular.modular_72_23_53
#print axioms Paper60.Lemma82.Modular.modular_96
#print axioms Paper60.Lemma82.Modular.modular_40
#print axioms Paper60.Lemma82.Modular.modular_48
#print axioms Paper60.Lemma82.Modular.modular_72_47
