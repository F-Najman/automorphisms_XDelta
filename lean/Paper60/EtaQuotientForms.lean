import Paper60.Congruence
import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus

/-! Eta quotients on the intermediate congruence subgroups of the paper. -/

namespace Paper60

open CongruenceSubgroup Matrix.SpecialLinearGroup
open TauCeti.ModularForm
open scoped BigOperators ModularForm MatrixGroups UpperHalfPlane Manifold

/-- An eta quotient satisfying the cusp-form criterion belongs to the actual intermediate
subgroup whenever its nebentypus is trivial on the defining subgroup of units. -/
noncomputable def etaQuotientCuspFormGammaDelta
    (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k)
    (h24 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h24' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hord : ∀ d ∈ N.divisors, 0 < etaQuotientOrder N r d)
    (hχ : Δ ≤ (etaQuotientChar N r k hk h24 h24').ker) :
    CuspForm ((gammaDelta N Δ).map (mapGL ℝ)) k where
  toFun τ := etaQuotient N r τ
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hA
    have hgχ := MonoidHom.mem_ker.mp (hχ hg)
    have h := TauCeti.slash_mapGL_eq_smul_of_mem_functionCharSpace
      (etaQuotient_mem_functionCharSpace hk h24 h24') g
    change etaQuotientChar N r k hk h24 h24' ((Gamma0Map N).toHomUnits g) = 1 at hgχ
    simpa [hgχ] using h
  holo' := mdifferentiable_etaQuotient N r
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ (isZeroAtImInfty_etaQuotient_slash_iff N r hk γ).mpr
      ((forall_etaQuotientOrder_iff N r).mpr hord _)

@[simp]
theorem coe_etaQuotientCuspFormGammaDelta
    (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (r : ℕ → ℤ) (k : ℤ)
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k)
    (h24 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h24' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hord : ∀ d ∈ N.divisors, 0 < etaQuotientOrder N r d)
    (hχ : Δ ≤ (etaQuotientChar N r k hk h24 h24').ker) :
    ⇑(etaQuotientCuspFormGammaDelta N Δ r k hk h24 h24' hord hχ) =
      fun τ : ℍ ↦ etaQuotient N r τ :=
  rfl

end Paper60
