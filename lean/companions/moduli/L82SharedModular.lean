import L82SharedLevels
import Paper60.OpusFour.X128Full

/-! # Rows 39 and 40 (N = 128, 144): all automorphisms modular, conditional on `Cusp128/144`

Lemma 8.2(b) (`descent_128_of_cusp`, `descent_144_of_cusp`) combined with the third conjunct of
`DescentConclusion` (as in worker 1's `L82Modular.modular_of_descent`, restated here to avoid
importing worker 2's modules) and the downstairs classifications of `X₀(128)`
(`Paper60.OpusFour.X0_128_all_modular`, Paper60/OpusFour/X128Full.lean) and `X₀(144)`
(`Paper60.X0Batch.X0_144_full_aut`, Paper60/X0Batch/Level144.lean). The only unproved premises are
the cusp-form statements `Cusp128`, `Cusp144` (L82SharedLevels.lean). -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Paper60.Lemma82

open ModularCurve AlgebraicCurve Paper60.OggPort Paper60.Arithmetic Paper60.Forget
open Paper60.NearHurwitzWork

local notation "Qbar" => AlgebraicClosure ℚ

/-- Analytic modularity downstairs gives marked modularity upstairs through Lemma 8.2. -/
theorem shared_modular_of_descent {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} {h : Δ ≤ Δ'} {R : RationalCurve N Δ κ}
    {S : RationalCurve N Δ' κ} {ι : Qbar →ₐ[ℚ] ℂ} (hD : DescentConclusion h R S ι)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ'))
    (hS : ∀ u : Analytic.Aut (gammaDelta N Δ'), Analytic.IsModular u) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u :=
  hD.2.2 fun v => (fourier_all_modular_iff N Δ' ι hg).mpr hS (SectionThree.pull S v)

/-- **Row 39**: every automorphism of the marked curve `X_Δ(128)`, `Δ = ⟨-1, 25, 127⟩`, is
modular, conditional on the cusp-form identities `Cusp128`. -/
theorem modular_128_of_cusp (κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 128 L128.D128 κ) (ι : Qbar →ₐ[ℚ] ℂ) (h : Cusp128) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 128 (⊤ : Subgroup (ZMod 128)ˣ) κ
  exact shared_modular_of_descent (descent_128_of_cusp R S ι h)
    (by rw [Paper60.X0Batch.genus128]; norm_num) Paper60.OpusFour.X0_128_all_modular

/-- **Row 40**: every automorphism of the marked curve `X_Δ(144)`, `Δ = ⟨-1, 11, 71⟩`, is
modular, conditional on the cusp-form identities `Cusp144`. -/
theorem modular_144_of_cusp (κ : CyclotomicField 144 ℚ →ₐ[ℚ] Qbar)
    (R : RationalCurve 144 L144.D144 κ) (ι : Qbar →ₐ[ℚ] ℂ) (h : Cusp144) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 144 (⊤ : Subgroup (ZMod 144)ˣ) κ
  exact shared_modular_of_descent (descent_144_of_cusp R S ι h)
    (by rw [Paper60.X0Batch.genus144]; norm_num) Paper60.X0Batch.X0_144_full_aut.2.2

#print axioms modular_128_of_cusp
#print axioms modular_144_of_cusp

end Paper60.Lemma82
