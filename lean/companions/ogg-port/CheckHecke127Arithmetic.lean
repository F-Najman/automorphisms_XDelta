import CheckLevel63Hecke
import CheckSpecialFinite
import CheckFrobenius
import Theorems.Thm_ModularCurve_diamondAutHBar_mul_and_diamondAutHBar_one
import Theorems.Thm_ValuationSubring_exists_isFrobeniusAt_of_liesOverPrime_algebraicClosure_rat

/-! Proposition 9.1. The actual rational Tate module at level 63 satisfies
the spectral hypotheses at 127. The square assertion only needs a faithful
action intertwined by the chosen arithmetic Frobenius. -/

set_option autoImplicit false

namespace Paper60.Level63.HeckeTate

open ModularCurve AlgebraicCurve
open scoped TensorProduct
noncomputable section

local notation "Qb" => AlgebraicClosure ℚ

theorem genera (Δ : Subgroup (ZMod 63)ˣ) (hΔ : Δ = delta63 ∨ Δ = ⊤) :
    2 ≤ Analytic.genus (gammaDelta 63 Δ) ∧ 2 * Analytic.genus (gammaDelta 63 Δ) ≤ 127 := by
  rcases hΔ with rfl | rfl
  · rw [gammaDelta63_genus]
    decide
  · have hh : gammaDelta 63 ⊤ = CongruenceSubgroup.Gamma0 63 := by
      rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    simp only [hh, gamma0_63_genus]
    decide

abbrev Frob (Δ : Subgroup (ZMod 63)ˣ) (p : ℕ) [Fact p.Prime] (σ : Qb ≃ₐ[ℚ] Qb) :
    Module.End ℚ_[p] (V Δ p) := (JH.tateGaloisRep 63 Δ p σ).baseChange ℚ_[p]

variable (Δ : Subgroup (ZMod 63)ˣ) (hΔ : Δ = delta63 ∨ Δ = ⊤)
  (p : ℕ) [Fact p.Prime] (hp : p ≠ 127)
  (A : ValuationSubring Qb) (hA : A.LiesOverPrime 127)
  (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ 127)

private abbrev tIndex : CohCarrier.Gen 63 ∅ := .T 127 (by decide) (by simp) (by decide)

theorem frob_commutes : Commute (Frob Δ p σ) (hecke Δ p) := by
  have hc : Commute (JH.tateGaloisRep 63 Δ p σ) (tateGenOpH 63 Δ ∅ p tIndex) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext j
    exact galois_smul_genOpH_comm 63 Δ ∅ σ tIndex ((x : ℕ → JH 63 Δ) j)
  exact hc.map (Module.End.baseChangeHom ℤ_[p] ℚ_[p] (TateModule p (JH 63 Δ)))

include hp hA hσ in
theorem frob_quadratic :
    Frob Δ p σ ^ 2 - hecke Δ p * Frob Δ p σ + 127 = 0 := by
  let f := JH.tateGaloisRep 63 Δ p σ
  have eq : f ^ 2 + 127 = tateGenOpH 63 Δ ∅ p tIndex * f := by
    have h1 : tateGenOpH 63 Δ ∅ p (.dia 1) = 1 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext j
      rw [tateGenOpH_apply_coe, genOpH_dia, diamondHBar_apply,
        (diamondAutHBar_mul_and_diamondAutHBar_one 63 Δ).2, map_one, one_smul]
      rfl
    apply LinearMap.ext
    intro x
    have he := OggPort.frobeniusQuadratic_tateModule_jH 63 p Δ ∅
      (by decide : Nat.Prime 127) (by simp) (by decide) hp.symm A hA σ hσ x
    have hu : ZMod.unitOfCoprime 127 (by decide : Nat.Coprime 127 63) = 1 := by decide
    rw [hu, h1, one_apply_eq_self] at he
    rw [LinearMap.add_apply, Module.End.ofNat_apply, pow_two]
    apply Subtype.ext
    funext j
    have hj := congrArg (fun y : TateModule p (JH 63 Δ) => (y : ℕ → JH 63 Δ) j) he
    change ((f (f x) : ℕ → JH 63 Δ) j) - ((tateGenOpH 63 Δ ∅ p tIndex (f x) : ℕ → JH 63 Δ) j) +
      127 • (x : ℕ → JH 63 Δ) j = 0 at hj
    rw [sub_add_eq_add_sub, sub_eq_zero] at hj
    exact hj
  have he := congrArg (Module.End.baseChangeHom ℤ_[p] ℚ_[p] (TateModule p (JH 63 Δ))) eq
  rw [map_add, map_pow, map_mul, map_ofNat] at he
  rw [sub_add_eq_add_sub, sub_eq_zero]
  exact he

include hΔ hp hA hσ in
theorem square_arithmetic {G : Type} [Group G] [Finite G]
    (ρ : G →* Module.End ℚ_[p] (V Δ p)) (τ : G ≃* G)
    (hfaith : Function.Injective ρ) (heq : ∀ g, Frob Δ p σ * ρ g = ρ (τ g) * Frob Δ p σ)
    (g : G) : τ^[2] g = g := by
  let K := AlgebraicClosure ℚ_[p]
  have : FiniteDimensional ℚ_[p] (V Δ p) :=
    Module.finite_of_finrank_pos (by
      unfold V
      rw [OggPort.finrank_arithmeticJacobianTate_eq_twice_analyticGenus]
      have := (genera Δ hΔ).1
      omega)
  let b := Module.End.baseChangeHom ℚ_[p] K (V Δ p)
  have binj : Function.Injective b := LinearMap.baseChangeHom_injective ℚ_[p] (V Δ p) K
  have hq := congrArg b (frob_quadratic Δ p hp A hA σ hσ)
  rw [map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero] at hq
  have hc : b (hecke Δ p) * (b (hecke Δ p) - 8) * (b (hecke Δ p) + 16) = 0 := by
    suffices h : hecke Δ p * (hecke Δ p - 8) * (hecke Δ p + 16) = 0 by
      simpa only [map_mul, map_zero, map_sub, map_add, map_ofNat] using congrArg b h
    rcases hΔ with rfl | rfl
    · exact cubic p
    · rw [quadratic, zero_mul]
  apply Hecke127Descent.square_of_hecke127 (b (Frob Δ p σ)) (b (hecke Δ p))
    (b.toMonoidHom.comp ρ) τ ((frob_commutes Δ p σ).map b) hq hc (binj.comp hfaith) _ g
  intro u
  exact (map_mul b _ _).symm.trans ((congrArg b (heq u)).trans (map_mul b _ _))

include hp hA hσ in
theorem central_arithmetic {G : Type} [Group G] [Finite G]
    (ρ : G →* Module.End ℚ_[p] (V delta63 p)) (τ : G ≃* G)
    (hfaith : Function.Injective ρ)
    (heq : ∀ g, Frob delta63 p σ * ρ g = ρ (τ g) * Frob delta63 p σ)
    (δ : G) (hδ : ρ δ = diamond p) (g : G) : Commute g δ := by
  have hs := square_arithmetic delta63 (.inl rfl) p hp A hA σ hσ ρ τ hfaith heq g
  have hc := Hecke127Diamond.commute_frobenius_sq_of_equivariant _ _ _ heq g hs
  have hf : IsUnit (Frob delta63 p σ) :=
    (Group.isUnit σ).map (rationalGaloisRep p (JH 63 delta63) (Qb ≃ₐ[ℚ] Qb))
  apply hfaith
  rw [map_mul, map_mul, hδ]
  exact (Hecke127Diamond.commute_of_commute_frobenius_sq hf (frob_commutes delta63 p σ)
    (frob_quadratic delta63 p hp A hA σ hσ) (hecke_square_diamond p) hc).eq

#print axioms genera
#print axioms frob_commutes
#print axioms frob_quadratic
#print axioms square_arithmetic
#print axioms central_arithmetic

end
end Paper60.Level63.HeckeTate
