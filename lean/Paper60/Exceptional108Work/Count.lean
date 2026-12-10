import NormalizerDelta.IndexComputation
import Paper60.NormalizerOrder
import Paper60.Gamma0SixtyThree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Fiber
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import Paper60.CompactCurve
import Paper60.Congruence

/-! # `X₀(108)`: genus and number of modular automorphisms

`Γ₀(108)` has index 216, no elliptic points and 18 cusps, so `g = 10`; the normalizer has index
`ψ(108)/ψ(3) · 2 = 108` over `Γ₀(108)` (`h* = 6`). These are proved here; the non-modular
automorphism of `X₀(108)` is not. -/

namespace Paper60

open NormalizerLean.IndexComputation Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint UpperHalfPlane

private theorem mem_unitResidues_residue' {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    residue u ∈ unitResidues N :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩

private theorem card_BG_gamma0_108 :
    Nat.card (NormalizerLean.BG (NormalizerLean.GammaDeltaR 108 (⊤ : Subgroup (ZMod 108)ˣ))) =
      108 :=
  (indices_of_checks (⊤ : Subgroup (ZMod 108)ˣ) (unitResidues 108) 6 1 108
    (fun u => iff_of_true (Subgroup.mem_top u) (mem_unitResidues_residue' u))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2.2

/-- `X₀(108)` has exactly 108 modular automorphisms. -/
theorem gamma0_108_modularAut_count :
    Nat.card {u : Analytic.Aut (gammaDelta 108 ⊤) // Analytic.IsModular u} = 108 := by
  rw [Analytic.card_modularAut_eq_real_normalizer_relIndex _ _ (Subgroup.mem_top _),
    gammaDeltaReal_eq_normalizerLean]
  exact card_BG_gamma0_108

private theorem gamma0_108_index : (Gamma0 108).index = 216 := by
  have h := Gamma0_index_mul_prod_primeFactors (N := 108)
  have hp : (108 : ℕ).primeFactors = {2, 3} := by decide +kernel
  rw [hp] at h
  simp at h
  omega

theorem gamma0_108_ellipticTwo :
    Nat.card {q : orbitRel.Quotient ((Gamma0 108).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = 0 := by
  rw [card_orderTwoElliptic_Gamma0, Nat.card_eq_fintype_card]
  decide +kernel

theorem gamma0_108_ellipticThree :
    Nat.card {q : orbitRel.Quotient ((Gamma0 108).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = 0 := by
  rw [card_orderThreeElliptic_Gamma0, Nat.card_eq_fintype_card]
  decide +kernel

theorem gamma0_108_cusps : Nat.card ((Gamma0 108).map sl2zToPSL2R).CuspOrbit = 18 := by
  rw [card_cuspOrbit_Gamma0]
  decide +kernel

/-- **X₀(108) has genus 10.** -/
theorem gammaDelta108_genus : Analytic.genus (gammaDelta 108 ⊤) = 10 := by
  suffices ∀ (H : Subgroup SL(2, ℤ)) [H.FiniteIndex], H = Gamma0 108 →
      Analytic.genus H = 10 from this _ (gammaDelta_top 108)
  intro H _ hH
  subst hH
  have heq := (Gamma0 108).twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  have hc : (Gamma0 108).withCenter = Gamma0 108 :=
    Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
      (CongruenceSubgroup.neg_one_mem_Gamma0 (N := 108)))
  rw [gamma0_108_ellipticTwo, gamma0_108_ellipticThree, hc, gamma0_108_index] at heq
  change 12 * Analytic.genus (Gamma0 108) + 3 * 0 + 4 * 0 +
    6 * Nat.card ((Gamma0 108).map sl2zToPSL2R).CuspOrbit = 12 + 216 at heq
  rw [gamma0_108_cusps] at heq
  omega

#print axioms gammaDelta108_genus

#print axioms gamma0_108_modularAut_count

end Paper60
