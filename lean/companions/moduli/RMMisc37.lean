import Paper60.Exceptional37Work.CoverDescent

/-! # Every automorphism of `X₀(37)` lifts to `X_{Δ37}(37)`

Manuscript `main.tex` (fd7834f), line 110: "… just as all the automorphisms of X₀(37) lift to
X_{Δ37}(37)."

Analytic statement (compact Riemann surfaces `Γ̄\H*`, groups of biholomorphisms), from the twelve
explicit lifts of four distinct automorphisms of `X₀(37)` (`Level37.exists_twelve_lifts`) and
`#Aut(X₀(37)) = 4` (`Level37.card_baseAut`). "Lift" means `forgetful ∘ u = a ∘ forgetful` for the
forgetful map `X_{Δ37}(37) → X₀(37)` (`Level37.forgetful`).
-/

set_option autoImplicit false

namespace Paper60.RMMisc

open Paper60.Level37

/-- **Every automorphism of `X₀(37)` lifts to `X_{Δ37}(37)`** (analytic). -/
theorem all_lift_37 (a : Analytic.Aut G) :
    ∃ u : Analytic.Aut H, ∀ x, forgetful (u x) = a (forgetful x) := by
  obtain ⟨base, F, hb, -, hover⟩ := exists_twelve_lifts
  haveI : Finite (Analytic.Aut G) := finiteBaseAut
  have hbij : Function.Bijective base :=
    hb.bijective_of_nat_card_le (by rw [card_baseAut, Nat.card_eq_fintype_card, Fintype.card_fin])
  obtain ⟨i, rfl⟩ := hbij.2 a
  exact ⟨F (i, 0), hover (i, 0)⟩

end Paper60.RMMisc

#print axioms Paper60.RMMisc.all_lift_37
