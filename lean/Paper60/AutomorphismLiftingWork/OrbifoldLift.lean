import Paper60.AutomorphismLiftingWork.LocalLift
import Paper60.CompactCurve
import Paper60.Congruence

/-! # The last lifting argument of §5, with elliptic points

Proof of `lem:orbifold` (Lemma 5.1 of `main.tex`), the last step of `thm:criterion` (Theorem 5.6),
without assuming that `Γ̄_Δ(N)` acts freely: an automorphism `u` of `X_Δ(N)` which maps cusps to
cusps (and non-cusps to non-cusps), and which maps every non-cuspidal point to a point whose
stabilizer has the same order, is modular. Stabilizers of order `2` and `3` (and in fact of any
finite order) are allowed.

The argument, for any countable discrete `Γ ≤ PSL(2, ℝ)`:

1. `u` restricts to a biholomorphism `ψ` of `Γ \ ℍ` (`FreeLiftWork.restrictQuot`,
   `mdifferentiable_restrictQuot`).
2. Near every point of `ℍ`, `ψ ∘ π` has a holomorphic lift (`exists_local_lift`): in the charts
   `u ↦ u ^ m` at an orbit and at its image, which have the same `m` by hypothesis, one extracts
   a holomorphic `m`-th root.
3. Holomorphic lifts are unique up to `Γ` (`exists_eqOn_smul_of_qmk_eq`), so the germs of local
   lifts form a covering space of the simply connected `ℍ`, which has a section: a global
   holomorphic lift `F` (`exists_lift_of_local`).  The same holds for `ψ⁻¹`, with lift `G`.
4. `G ∘ F` and `F ∘ G` lift the identity, hence are elements of `Γ`; so `F` is an automorphism of
   `ℍ`, i.e. `F = (g • ·)` with `g ∈ PSL(2, ℝ)` (`HalfPlaneAut`), and `g` normalizes `Γ` by
   uniqueness of lifts once more.

No lift, normalizer or modularity is assumed. -/

noncomputable section

open scoped MatrixGroups Manifold ContDiff UpperHalfPlane

namespace Paper60

namespace OrbifoldLiftWork

open MulAction UpperHalfPlane Filter Topology Set Subgroup.CompactifiedQuotient
open Paper60.FreeLiftWork

variable {Γ : Subgroup PSL(2, ℝ)} [Countable Γ]

/-- If a holomorphic `F = (g • ·)` maps `Γ`-orbits to `Γ`-orbits, then `g Γ g⁻¹ ⊆ Γ`. -/
theorem conj_mem_of_lift' {F : ℍ → ℍ}
    (hF : ∀ γ : Γ, ∀ τ, qmk Γ (F (γ • τ)) = qmk Γ (F τ)) {g : PSL(2, ℝ)}
    (hg : ∀ τ, F τ = g • τ) {h : PSL(2, ℝ)} (hh : h ∈ Γ) : g * h * g⁻¹ ∈ Γ := by
  obtain ⟨δ, hδ⟩ := exists_eqOn_smul_of_qmk_eq isOpen_univ isPreconnected_univ univ_nonempty
    (f := fun τ ↦ (g * h * g⁻¹) • τ) (g := id)
    (fun z _ ↦ HalfPlaneAut.mdifferentiable_psl_smul _ z) (fun z _ ↦ mdifferentiableAt_id)
    (fun τ _ ↦ by
      have h1 : (g * h * g⁻¹) • τ = F ((⟨h, hh⟩ : Γ) • (g⁻¹ • τ)) := by
        rw [hg, Subgroup.mk_smul, mul_smul, mul_smul]
      rw [h1, hF, hg, smul_inv_smul]
      rfl)
  have : g * h * g⁻¹ = (δ : PSL(2, ℝ)) := FaithfulSMul.eq_of_smul_eq_smul fun τ ↦ by
    rw [hδ τ trivial, Subgroup.smul_def]
    rfl
  rw [this]
  exact δ.property

variable [DiscreteTopology Γ]

/-- **The lifting argument with elliptic points.**  Let `Γ ≤ PSL(2, ℝ)` be discrete and
countable.  Every biholomorphism of `X(Γ)` mapping cusps to cusps and non-cusps to non-cusps, and
preserving the orders of the stabilizers of non-cuspidal points, is induced by an element of the
normalizer of `Γ` in `PSL(2, ℝ)`. -/
theorem exists_normalizer_of_preserves_cusps_and_orders
    (u : Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Γ.CompactifiedQuotient)
    (hu : ∀ P, (∃ c, u P = ofCusp c) ↔ (∃ c, P = ofCusp c))
    (hord : ∀ z w : ℍ, u (ofQuotient (qmk Γ z)) = ofQuotient (qmk Γ w) →
      Nat.card (stabilizer Γ z) = Nat.card (stabilizer Γ w)) :
    ∃ g : Subgroup.normalizer (Γ : Set PSL(2, ℝ)), ∀ z : ℍ,
      u (ofQuotient (qmk Γ z)) = ofQuotient (qmk Γ ((g : PSL(2, ℝ)) • z)) := by
  have hu' := preserves_cusps_symm hu
  set ψ := restrictQuot u with hψdef
  set χ := restrictQuot u.symm with hχdef
  have hψ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ := mdifferentiable_restrictQuot hu
  have hχ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) χ := mdifferentiable_restrictQuot hu'
  have hχψ : ∀ p, χ (ψ p) = p := fun p ↦
    ofQuotient_injective (by
      rw [ofQuotient_restrictQuot hu', ofQuotient_restrictQuot hu, u.symm_apply_apply])
  have hψχ : ∀ p, ψ (χ p) = p := fun p ↦
    ofQuotient_injective (by
      rw [ofQuotient_restrictQuot hu, ofQuotient_restrictQuot hu', u.apply_symm_apply])
  have hordψ : ∀ z w : ℍ, ψ (qmk Γ z) = qmk Γ w →
      Nat.card (stabilizer Γ z) = Nat.card (stabilizer Γ w) := fun z w h ↦
    hord z w (by rw [← ofQuotient_restrictQuot hu, ← hψdef, h])
  have hordχ : ∀ z w : ℍ, χ (qmk Γ z) = qmk Γ w →
      Nat.card (stabilizer Γ z) = Nat.card (stabilizer Γ w) := fun z w h ↦
    (hordψ w z (by rw [← h, hψχ])).symm
  -- Global holomorphic lifts of `ψ` and `χ`.
  obtain ⟨F, hFd, hF⟩ := exists_lift_of_local (φ := fun τ ↦ ψ (qmk Γ τ))
    (exists_local_lift hψ hχ hχψ hordψ)
    (exists_ne_of_injective (Function.LeftInverse.injective hχψ))
  obtain ⟨G, hGd, hG⟩ := exists_lift_of_local (φ := fun τ ↦ χ (qmk Γ τ))
    (exists_local_lift hχ hψ hψχ hordχ)
    (exists_ne_of_injective (Function.LeftInverse.injective hψχ))
  -- `G ∘ F` and `F ∘ G` lift the identity, so they are elements of `Γ`.
  obtain ⟨γ₀, hγ₀⟩ := exists_eqOn_smul_of_qmk_eq isOpen_univ isPreconnected_univ univ_nonempty
    (Γ := Γ) (f := G ∘ F) (g := id) (fun z _ ↦ (hGd (F z)).comp z (hFd z))
    (fun z _ ↦ mdifferentiableAt_id) (fun z _ ↦ by
      simp only [Function.comp_apply, hG, hF, hχψ, id])
  obtain ⟨γ₁, hγ₁⟩ := exists_eqOn_smul_of_qmk_eq isOpen_univ isPreconnected_univ univ_nonempty
    (Γ := Γ) (f := F ∘ G) (g := id) (fun z _ ↦ (hFd (G z)).comp z (hGd z))
    (fun z _ ↦ mdifferentiableAt_id) (fun z _ ↦ by
      simp only [Function.comp_apply, hG, hF, hψχ, id])
  -- Hence `F` and `G` are Möbius transformations.
  obtain ⟨g, hg⟩ := HalfPlaneAut.exists_eq_smul_of_leftInverse hFd
    ((HalfPlaneAut.mdifferentiable_psl_smul ((γ₀⁻¹ : Γ) : PSL(2, ℝ))).comp hGd)
    (fun τ ↦ by
      change γ₀⁻¹ • (G ∘ F) τ = τ
      rw [hγ₀ τ trivial, id, inv_smul_smul])
  obtain ⟨g', hg'⟩ := HalfPlaneAut.exists_eq_smul_of_leftInverse hGd
    ((HalfPlaneAut.mdifferentiable_psl_smul ((γ₁⁻¹ : Γ) : PSL(2, ℝ))).comp hFd)
    (fun τ ↦ by
      change γ₁⁻¹ • (F ∘ G) τ = τ
      rw [hγ₁ τ trivial, id, inv_smul_smul])
  set gP : PSL(2, ℝ) := (g : PSL(2, ℝ)) with hgPdef
  set g'P : PSL(2, ℝ) := (g' : PSL(2, ℝ)) with hg'Pdef
  have hgP : ∀ τ, F τ = gP • τ := fun τ ↦ by rw [hg τ, hgPdef, UpperHalfPlane.pslMk_smul]
  have hg'P : ∀ τ, G τ = g'P • τ := fun τ ↦ by rw [hg' τ, hg'Pdef, UpperHalfPlane.pslMk_smul]
  -- Both lifts map `Γ`-orbits to `Γ`-orbits.
  have hForb : ∀ γ : Γ, ∀ τ, qmk Γ (F (γ • τ)) = qmk Γ (F τ) := fun γ τ ↦ by
    rw [hF, hF, qmk_smul]
  have hGorb : ∀ γ : Γ, ∀ τ, qmk Γ (G (γ • τ)) = qmk Γ (G τ) := fun γ τ ↦ by
    rw [hG, hG, qmk_smul]
  have hrel : gP = g'P⁻¹ * (γ₀ : PSL(2, ℝ)) := by
    rw [eq_inv_mul_iff_mul_eq]
    exact FaithfulSMul.eq_of_smul_eq_smul (α := ℍ) fun τ ↦ by
      rw [mul_smul, ← hgP, ← hg'P]
      exact hγ₀ τ trivial
  refine ⟨⟨gP, fun n ↦ ⟨fun hn ↦ conj_mem_of_lift' hForb hgP hn, fun hn ↦ ?_⟩⟩, fun z ↦ ?_⟩
  · have hk := conj_mem_of_lift' hGorb hg'P hn
    have hn' : n = (γ₀ : PSL(2, ℝ))⁻¹ * (g'P * (gP * n * gP⁻¹) * g'P⁻¹) * γ₀ := by
      rw [hrel]
      group
    rw [hn']
    exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem γ₀.property) hk) γ₀.property
  · rw [← ofQuotient_restrictQuot hu, ← hψdef, ← hF z, hgP z]

end OrbifoldLiftWork

/-- The image in `PSL(2, ℝ)` of a subgroup of `SL(2, ℤ)` is countable. -/
instance countable_projectiveGroup (H : Subgroup SL(2, ℤ)) :
    Countable (Analytic.projectiveGroup H) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := by
    change Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  have : Countable SL(2, ℤ) :=
    (Subtype.coe_injective :
      Function.Injective (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))).countable
  refine Function.Surjective.countable
    (f := fun g : H ↦ (⟨_, Subgroup.mem_map_of_mem _ g.2⟩ : Analytic.projectiveGroup H)) ?_
  rintro ⟨x, hx⟩
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx
  exact ⟨⟨g, hg⟩, rfl⟩

/-- **Lemma 5.1 (`lem:orbifold`), lifting step, with elliptic points.**  An automorphism of
`X_Δ(N)` which maps cusps to cusps and non-cusps to non-cusps, and which maps every non-cuspidal
point to a point whose stabilizer in `Γ̄_Δ(N)` has the same order, is modular. -/
theorem modular_of_preserves_cusps_and_orders :
    ∀ (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ), (-1 : (ZMod N)ˣ) ∈ Δ →
      ∀ u : Analytic.Aut (gammaDelta N Δ),
      (∀ P : Analytic.Curve (gammaDelta N Δ), (∃ c, u P = .ofCusp c) ↔ (∃ c, P = .ofCusp c)) →
      (∀ z w : ℍ, u (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' w) →
        Nat.card (MulAction.stabilizer (Analytic.projectiveGroup (gammaDelta N Δ)) z) =
          Nat.card (MulAction.stabilizer (Analytic.projectiveGroup (gammaDelta N Δ)) w)) →
      Analytic.IsModular u := by
  intro N _ Δ _ u hcusp hord
  obtain ⟨g, hg⟩ := OrbifoldLiftWork.exists_normalizer_of_preserves_cusps_and_orders u hcusp
    (fun z w h ↦ hord z w h)
  exact (Analytic.modular_iff_on_upperHalfPlane u).mpr ⟨g, hg⟩

end Paper60

#print axioms Paper60.modular_of_preserves_cusps_and_orders
#print axioms Paper60.OrbifoldLiftWork.exists_normalizer_of_preserves_cusps_and_orders
