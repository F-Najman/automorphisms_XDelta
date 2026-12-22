import L75Full
import L192Full

/-! Orders on the geometric marked curves by descent and the independent
normalizer counts. We never need the earlier upper bounds for the two rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Paper60.Lemma82
open Paper60.Arithmetic Paper60.Forget Paper60.SectionThree
local notation "Qb" => AlgebraicClosure ℚ
local notation "T1" k:max => NormalizerLean.Table1.Row.subgroup (NormalizerLean.Table1.entries k)

private theorem count {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb} {R : RationalCurve N Δ κ}
    {ι : Qb →ₐ[ℚ] ℂ}
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (hm : ∀ u, MarkedCurve.IsModular ι R u) :
    Nat.card (CurveAut R) =
      Nat.card {u : Analytic.Aut (gammaDelta N Δ) // Analytic.IsModular u} := by
  rw [← OggPort.card_fourier_modular N Δ ι hg, ← MarkedCurve.card_modular ι R]
  exact Nat.card_congr
    (⟨fun u => ⟨u, hm u⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩ :
      CurveAut R ≃ {u : CurveAut R // MarkedCurve.IsModular ι R u})

private theorem baseCount {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb} (R : RationalCurve N Δ κ)
    (ι : Qb →ₐ[ℚ] ℂ) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ)) :
    Nat.card (CurveAut R) = Nat.card (Analytic.Aut (gammaDelta N Δ)) :=
  (MarkedCurve.card_aut R).trans (Nat.card_congr (OggPort.fourierAutEquiv N Δ ι hg).toEquiv)

theorem Summary.orders75 {κ : CyclotomicField 75 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 75 (T1 36) κ)
    (S : RationalCurve 75 (NormalizerLean.Table2.entries 2).subgroup κ)
    (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion D75_le_Dp R S ι ∧
    (∀ v, MarkedCurve.IsModular ι S v) ∧ (∀ u, MarkedCurve.IsModular ι R u) ∧
    Nat.card (CurveAut S) = 120 ∧ Nat.card (CurveAut R) = 240 := by
  obtain ⟨h,hR⟩ := Summary.row75 R S ι
  refine ⟨h, baseModular75 S ι, hR, ?_, ?_⟩
  · have hb := OpusBases.T2Row2.table2_row2_full
    exact (baseCount S ι ((by decide : 2 ≤ 9).trans hb.1.ge)).trans hb.2.1
  · exact (count ((by decide : 2 ≤ 17).trans NearHurwitzWork.L75.genus_H.ge) hR).trans
      (table1_modularAutomorphisms 36)

theorem Summary.orders192 {κ : CyclotomicField 192 ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve 192 (T1 41) κ)
    (S : RationalCurve 192 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧
    (∀ v, MarkedCurve.IsModular ι S v) ∧ (∀ u, MarkedCurve.IsModular ι R u) ∧
    Nat.card (CurveAut S) = 192 ∧ Nat.card (CurveAut R) = 384 := by
  obtain ⟨h,hR⟩ := Summary.row192_full R S ι
  refine ⟨h, baseModular192 S ι, hR, ?_, ?_⟩
  · have hb := X0Aut.X0_192_full_aut
    exact (baseCount S ι ((by decide : 2 ≤ 21).trans hb.1.ge)).trans hb.2.1
  · exact (count ((by decide : 2 ≤ 41).trans NearHurwitzWork.L192.genus_H.ge) hR).trans
      (table1_modularAutomorphisms 41)

#print axioms Summary.orders75
#print axioms Summary.orders192
end Paper60.Lemma82
