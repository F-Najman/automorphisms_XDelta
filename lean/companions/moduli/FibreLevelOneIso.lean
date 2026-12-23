import FibreIsoClasses
import FibreLevelOneGalois

/-!
# Isomorphism classes of marked pairs at level one, and all levels

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026).

* `levelOne_isoClass_subsingleton`: at level `1` all marked pairs with `j(E) = a` are isomorphic
  (curves with the same `j` are isomorphic over `ℚbar`, and the only marking is the origin).
* **`coarse_fibre_equiv_isoClasses_all`**: for every level `M ≥ 1`, every `H` and every
  `a ∈ ℚbar`, the places of `F_H` over `j = a` are in bijection with the isomorphism classes of
  marked pairs `(E, ±H·Q)` with `j(E) = a`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH)

local notation "ℚbar" => AlgebraicClosure ℚ

open scoped Classical in
theorem xh_one_subsingleton {A : Type*} [AddCommGroup A] (H : Subgroup (ZMod 1)ˣ)
    (s s' : XH A 1 H) : s = s' := by
  obtain ⟨P, hP, hsP⟩ := s.2
  obtain ⟨P', hP', hsP'⟩ := s'.2
  apply Subtype.ext
  rw [hsP, hsP', AddMonoid.addOrderOf_eq_one_iff.1 hP, AddMonoid.addOrderOf_eq_one_iff.1 hP']

open scoped Classical in
/-- At level one all marked pairs with the same `j` are isomorphic. -/
theorem levelOne_isoClass_subsingleton (H : Subgroup (ZMod 1)ˣ) (a : ℚbar)
    (c c' : IsoClass 1 H a) : c = c' := by
  induction c using Quotient.inductionOn with
  | h p =>
    induction c' using Quotient.inductionOn with
    | h q =>
      apply Quotient.sound
      obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq p.E q.E (p.hj.trans q.hj.symm)
      obtain ⟨T, hT⟩ := exists_vc_pointEquiv C hC
      exact ⟨C, hC, T, hT, xh_one_subsingleton H _ _⟩

open scoped Classical in
theorem levelOne_isoClass_nonempty (H : Subgroup (ZMod 1)ˣ) (a : ℚbar) :
    Nonempty (IsoClass 1 H a) :=
  ⟨Quotient.mk _ ⟨(fibreCurve a).baseChange ℚbar, fibreCurve_baseChange_j a,
    ⟨orb H 0, 0, addOrderOf_zero, rfl⟩⟩⟩

open scoped Classical in
/-- **The coarse fibres at every level.** For every `M ≥ 1`, `H ≤ (ℤ/M)ˣ`, `κ` and `a ∈ ℚbar`,
the places of `F_H` over `j = a` are in bijection with the isomorphism classes of marked pairs
`(E, ±H·Q)`, `E/ℚbar` elliptic with `j(E) = a` and `Q` of exact order `M`. -/
theorem coarse_fibre_equiv_isoClasses_all (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) (a : ℚbar) :
    Nonempty (PlaceOver M H a ≃ IsoClass M H a) := by
  by_cases hM2 : 2 ≤ M
  · exact coarse_fibre_equiv_isoClasses M H κ hM2 a
  · have hM1 : M = 1 := by
      have := NeZero.ne M
      omega
    subst hM1
    obtain ⟨⟨v₀, hv₀, huniq⟩, -⟩ := levelOne_fibre H a
    obtain ⟨c₀⟩ := levelOne_isoClass_nonempty H a
    refine ⟨⟨fun _ => c₀, fun _ => ⟨v₀, hv₀⟩, fun v => ?_, fun c => ?_⟩⟩
    · exact Subtype.ext (huniq v.1 v.2).symm
    · exact levelOne_isoClass_subsingleton H a _ _

end Paper60.Descent

#print axioms Paper60.Descent.levelOne_isoClass_subsingleton
#print axioms Paper60.Descent.coarse_fibre_equiv_isoClasses_all
