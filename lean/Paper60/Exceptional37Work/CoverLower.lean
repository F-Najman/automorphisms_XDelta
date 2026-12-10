import Paper60.Exceptional37Work.CoverGenus

/-! # `X_Δ₃₇(37)` has at least twelve automorphisms

Each of the four automorphisms `1, Uw, ι, ι ∘ Uw` of `X₀(37)` has three lifts to the unramified
cyclic triple cover `X_Δ₃₇(37) → X₀(37)`:

* over `1`: the diamond automorphisms `diamond (rep i)`;
* over `Uw`: the Fricke lifts `fricke (rep i)`;
* over `ι`: `u ∘ diamond (rep i)`, where `u` is the lift of the hyperelliptic involution
  (`exists_lift_curve`);
* over `ι ∘ Uw`: `u ∘ fricke (rep i)`.

Lifts of distinct base automorphisms are distinct (`over_unique`), and the three lifts of a
given one are distinct since the three diamond classes are. -/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

theorem diamond_rep_injective : Function.Injective (fun i : Fin 3 => diamond (rep i)) := by
  intro i j h
  apply quotientEquiv.symm.injective
  rw [← rep_mk i, ← rep_mk j]
  exact diamond_eq_iff.mp h

theorem fricke_rep_injective : Function.Injective (fun i : Fin 3 => fricke (rep i)) := by
  intro i j h
  apply quotientEquiv.symm.injective
  rw [← rep_mk i, ← rep_mk j]
  have h0 := (Analytic.normalizerAut_eq_iff H).mp h
  rw [QuotientGroup.eq] at h0 ⊢
  have h2 : (Fricke37.wP * (rep i : PSL(2, ℝ)))⁻¹ * (Fricke37.wP * (rep j : PSL(2, ℝ))) ∈ HR :=
    h0
  have e : (Fricke37.wP * (rep i : PSL(2, ℝ)))⁻¹ * (Fricke37.wP * (rep j : PSL(2, ℝ))) =
      (rep i : PSL(2, ℝ))⁻¹ * (rep j : PSL(2, ℝ)) := by group
  rw [e] at h2
  exact h2

theorem trans_right_cancel {a b u : Analytic.Aut H} (h : a.trans u = b.trans u) : a = b := by
  apply Diffeomorph.ext
  intro x
  exact u.injective (congrArg (fun v : Analytic.Aut H => v x) h)

/-- The four automorphisms of `X₀(37)` and their twelve lifts. -/
theorem exists_twelve_lifts :
    ∃ (base : Fin 4 → Analytic.Aut G) (F : Fin 4 × Fin 3 → Analytic.Aut H),
      Function.Injective base ∧ Function.Injective F ∧
        ∀ p x, forgetful (F p x) = base p.1 (forgetful x) := by
  obtain ⟨ι, u, hι1, ⟨S, hS, hfix⟩, hover⟩ := exists_lift_curve
  have hUS : ¬ ∀ x ∈ S, Fricke37.Uw x = x := fun h => by
    have := fricke37_fixed_card_le S h
    omega
  have hU1 : Fricke37.Uw ≠ Diffeomorph.refl _ _ _ := fun h => hUS fun x _ => by rw [h]; rfl
  have hU2 : Fricke37.Uw ≠ ι := fun h => hUS fun x hx => by rw [h]; exact hfix x hx
  let v : Analytic.Aut G := Fricke37.Uw.trans ι
  have hv : ∀ y, v y = ι (Fricke37.Uw y) := fun _ => rfl
  have hv1 : v ≠ Diffeomorph.refl _ _ _ := fun h => hUS fun x hx => by
    have h1 := congrArg (fun w : Analytic.Aut G => w x) h
    simp only [hv] at h1
    have h2 : ι (Fricke37.Uw x) = ι x := h1.trans (hfix x hx).symm
    exact ι.injective h2
  have hv2 : v ≠ Fricke37.Uw := fun h => by
    apply hι1
    apply Diffeomorph.ext
    intro y
    obtain ⟨x, rfl⟩ := Fricke37.Uw.surjective y
    have h1 := congrArg (fun w : Analytic.Aut G => w x) h
    simp only [hv] at h1
    exact h1
  have hv3 : v ≠ ι := fun h => by
    apply hU1
    apply Diffeomorph.ext
    intro y
    have h1 := congrArg (fun w : Analytic.Aut G => w y) h
    simp only [hv] at h1
    exact ι.injective h1
  let base : Fin 4 → Analytic.Aut G := ![Diffeomorph.refl _ _ _, Fricke37.Uw, ι, v]
  have hbase : Function.Injective base := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [base] at hij ⊢ <;>
      first
        | exact hU1 hij.symm | exact hU1 hij | exact hι1 hij.symm | exact hι1 hij
        | exact hv1 hij.symm | exact hv1 hij | exact hU2 hij | exact hU2 hij.symm
        | exact hv2 hij.symm | exact hv2 hij | exact hv3 hij.symm | exact hv3 hij
  let F : Fin 4 × Fin 3 → Analytic.Aut H := fun p =>
    ![diamond (rep p.2), fricke (rep p.2), (diamond (rep p.2)).trans u,
      (fricke (rep p.2)).trans u] p.1
  have hover' : ∀ p x, forgetful (F p x) = base p.1 (forgetful x) := by
    rintro ⟨k, i⟩ x
    fin_cases k
    · exact diamond_over' _ x
    · exact fricke_over _ x
    · show forgetful (u (diamond (rep i) x)) = ι (forgetful x)
      rw [hover, diamond_over']
    · show forgetful (u (fricke (rep i) x)) = ι (Fricke37.Uw (forgetful x))
      rw [hover, fricke_over]
  refine ⟨base, F, hbase, ?_, hover'⟩
  rintro ⟨k, i⟩ ⟨k', j⟩ h
  have hb : base k = base k' :=
    over_unique (hover' (k, i)) (fun x => by rw [h]; exact hover' (k', j) x)
  obtain rfl := hbase hb
  refine Prod.ext rfl ?_
  fin_cases k
  · exact diamond_rep_injective h
  · exact fricke_rep_injective h
  · exact diamond_rep_injective (trans_right_cancel h)
  · exact fricke_rep_injective (trans_right_cancel h)

/-- **Lower bound**: `X_Δ₃₇(37)` has at least twelve automorphisms. -/
theorem twelve_le_card_delta37_aut :
    12 ≤ Nat.card (Analytic.Aut (gammaDelta 37 delta37)) := by
  obtain ⟨-, F, -, hF, -⟩ := exists_twelve_lifts
  simpa using Nat.card_le_card_of_injective F hF

end Level37
end Paper60

#print axioms Paper60.Level37.exists_twelve_lifts
#print axioms Paper60.Level37.twelve_le_card_delta37_aut
