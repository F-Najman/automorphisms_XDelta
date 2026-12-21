import Paper60.CMScanTargets

/-! # The marked modularity criterion (Lemma 5.1, `lem:orbifold`, both directions)

An automorphism of `X_Δ(N)` is modular iff it maps cusps exactly to cusps and preserves the
orders of stabilizers of non-cuspidal points.  The backward direction is
`Paper60.modular_of_preserves_cusps_and_orders` (`OrbifoldLift`).  The forward direction:
a modular automorphism `normalizerAut g` maps `ofQuotient` to `ofQuotient` and `ofCusp` to
`ofCusp`; and if `[g • z] = [w]` then `w = (γ⁻¹ g) • z` with `γ⁻¹ g` normalizing `Γ`, so
conjugation by `γ⁻¹ g` identifies the two stabilizers. -/

noncomputable section

open scoped MatrixGroups UpperHalfPlane

namespace Paper60.CMScanWork.MarkedIff

open MulAction

/-- Conjugation by an element of the normalizer identifies stabilizers. -/
def stabilizerConjEquiv {Γ : Subgroup PSL(2, ℝ)} {h : PSL(2, ℝ)}
    (hh : h ∈ Subgroup.normalizer (Γ : Set PSL(2, ℝ))) (z : ℍ) :
    stabilizer Γ z ≃ stabilizer Γ (h • z) where
  toFun x := ⟨⟨h * (x : PSL(2, ℝ)) * h⁻¹, (hh _).mp x.1.2⟩, by
    have hx := x.2
    rw [mem_stabilizer_iff, Subgroup.smul_def] at hx
    rw [mem_stabilizer_iff, Subgroup.mk_smul, mul_smul, mul_smul, inv_smul_smul, hx]⟩
  invFun y := ⟨⟨h⁻¹ * (y : PSL(2, ℝ)) * h,
      (Subgroup.mem_set_normalizer_iff''.mp hh _).mp y.1.2⟩, by
    have hy := y.2
    rw [mem_stabilizer_iff, Subgroup.smul_def] at hy
    rw [mem_stabilizer_iff, Subgroup.mk_smul, mul_smul, mul_smul, hy, inv_smul_smul]⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    simp [mul_assoc]
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext
    simp [mul_assoc]

theorem card_stabilizer_smul {Γ : Subgroup PSL(2, ℝ)} {h : PSL(2, ℝ)}
    (hh : h ∈ Subgroup.normalizer (Γ : Set PSL(2, ℝ))) (z : ℍ) :
    Nat.card (stabilizer Γ z) = Nat.card (stabilizer Γ (h • z)) :=
  Nat.card_congr (stabilizerConjEquiv hh z)

/-- Forward direction for an arbitrary subgroup of `SL(2, ℤ)`. -/
theorem forward {H : Subgroup SL(2, ℤ)} (u : Analytic.Aut H) (hu : Analytic.IsModular u) :
    (∀ P : Analytic.Curve H, (∃ c, u P = .ofCusp c) ↔ (∃ c, P = .ofCusp c)) ∧
    (∀ z w : ℍ, u (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' w) →
      Nat.card (MulAction.stabilizer (Analytic.projectiveGroup H) z) =
      Nat.card (MulAction.stabilizer (Analytic.projectiveGroup H) w)) := by
  obtain ⟨g, hg⟩ := (Analytic.modular_iff_on_upperHalfPlane u).mp hu
  refine ⟨fun P => ?_, fun z w hzw => ?_⟩
  · cases P with
    | ofCusp c =>
      exact ⟨fun _ => ⟨c, rfl⟩, fun _ => Analytic.modular_preserves_cusps hu c⟩
    | ofQuotient p =>
      constructor
      · rintro ⟨c, hc⟩
        induction p using Quotient.inductionOn with
        | _ z =>
          have h1 := hg z
          have h2 : (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) :
              Analytic.Curve H) = .ofQuotient (Quotient.mk _ z) := rfl
          rw [← h2, h1] at hc
          cases hc
      · rintro ⟨c, hc⟩
        cases hc
  · rw [hg z] at hzw
    have hq : (Quotient.mk'' ((g : PSL(2, ℝ)) • z) :
        MulAction.orbitRel.Quotient (Analytic.projectiveGroup H) ℍ) = Quotient.mk'' w := by
      injection hzw
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hq)
    have hmem : (γ : PSL(2, ℝ))⁻¹ * (g : PSL(2, ℝ)) ∈
        Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.le_normalizer γ.2)) g.2
    have hw : w = ((γ : PSL(2, ℝ))⁻¹ * (g : PSL(2, ℝ))) • z := by
      rw [mul_smul, ← hγ]
      change w = (γ : PSL(2, ℝ))⁻¹ • ((γ : PSL(2, ℝ)) • w)
      rw [inv_smul_smul]
    rw [hw]
    exact card_stabilizer_smul hmem z

theorem result : Paper60.CMScanSpec.Goal.MarkedIff := by
  intro N _ Δ hΔ u
  exact ⟨forward u, fun h => modular_of_preserves_cusps_and_orders N Δ hΔ u h.1 h.2⟩

end Paper60.CMScanWork.MarkedIff
