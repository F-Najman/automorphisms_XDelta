import Paper60.OpusBases.After56.W26Full
import Paper60.OpusFour.Row4Assembly

/-! # Table 1, row 4, over the base X₀(26)

`OpusFour.Row4.row4_of_frobenius_realization` took the modularity of every automorphism of
X₀(26) as the hypothesis `hbase`. `W26.X0_26_full_aut` supplies it, so only the Frobenius
realization and the two Hecke tests at `p = 11` remain (`(T − 6)(T + 2) = 0` on the plus space,
`T = 0` on the minus space of `⟨11⟩`). In the FLT companion, `row4_of_cusp_tests` can now be
applied to `W26.X0_26_full_aut.2.2`. -/

namespace Paper60.OpusBases.After56
open Paper60.Analytic Paper60.OpusFour Paper60.OpusFour.Row4 ClaudeWork.DescentModular

/-- **Table 1, row 4, without the base hypothesis.** -/
theorem table1_row4_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (G H δ : Module.End K V) (ρ : Aut (gammaDelta 26 Ramified26.Da) →* Module.End K V)
    (σ : Aut (gammaDelta 26 Ramified26.Da) ≃* Aut (gammaDelta 26 Ramified26.Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 11 * δ = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → ((H - 6) * (H + 2) : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → H x = 0)
    {e : Aut (gammaDelta 26 Ramified26.Da)}
    (he : ∀ x, ClaudeWork.DescentModular.forget IndexTwoDescent.le_top' (e x) =
      ClaudeWork.DescentModular.forget IndexTwoDescent.le_top' x)
    (he1 : e ≠ 1) (hρe : ρ e = δ) :
    Analytic.genus (gammaDelta 26 Ramified26.Da) = 4 ∧
      Nat.card (Aut (gammaDelta 26 Ramified26.Da)) = 8 ∧
      ∀ u : Aut (gammaDelta 26 Ramified26.Da), IsModular u :=
  row4_of_frobenius_realization W26.X0_26_full_aut.2.2 G H δ ρ σ hfaith heq hGH hGδ hHδ hq hδ2
    hplus hminus he he1 hρe

end Paper60.OpusBases.After56

#print axioms Paper60.OpusBases.After56.table1_row4_of_frobenius_realization
