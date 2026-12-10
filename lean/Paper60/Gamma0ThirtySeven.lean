import Paper60.CompactCurve
import Paper60.Congruence
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Fiber
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus

/-! The genus of X₀(37) is 2: Γ₀(37) has index 38, two elliptic points of order two, two of order
three and two cusps, so `12 g + 3·2 + 4·2 + 6·2 = 12 + 38`. -/

namespace Paper60

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint UpperHalfPlane

private theorem gammaDelta_top_eq (N : ℕ) : gammaDelta N ⊤ = Gamma0 N := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

private theorem gamma0_37_index : (Gamma0 37).index = 38 := by
  rw [Gamma0_prime_index 37 (by decide)]

private theorem gamma0_37_withCenter : (Gamma0 37).withCenter = Gamma0 37 :=
  Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    (CongruenceSubgroup.neg_one_mem_Gamma0 (N := 37)))

theorem gamma0_37_ellipticTwo :
    Nat.card {q : orbitRel.Quotient ((Gamma0 37).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = 2 := by
  rw [card_orderTwoElliptic_Gamma0, Nat.card_eq_fintype_card]
  decide

theorem gamma0_37_ellipticThree :
    Nat.card {q : orbitRel.Quotient ((Gamma0 37).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = 2 := by
  rw [card_orderThreeElliptic_Gamma0, Nat.card_eq_fintype_card]
  decide

theorem gamma0_37_cusps : Nat.card ((Gamma0 37).map sl2zToPSL2R).CuspOrbit = 2 := by
  rw [card_cuspOrbit_Gamma0]
  decide

private theorem genus_gamma0_37 : ∀ (H : Subgroup SL(2, ℤ)) [H.FiniteIndex], H = Gamma0 37 →
    Analytic.genus H = 2 := by
  intro H _ hH
  subst hH
  have heq := (Gamma0 37).twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [gamma0_37_ellipticTwo, gamma0_37_ellipticThree, gamma0_37_withCenter,
    gamma0_37_index] at heq
  change 12 * Analytic.genus (Gamma0 37) + 3 * 2 + 4 * 2 +
    6 * Nat.card ((Gamma0 37).map sl2zToPSL2R).CuspOrbit = 12 + 38 at heq
  rw [gamma0_37_cusps] at heq
  omega

/-- **X₀(37) has genus 2.** -/
theorem gammaDelta37_genus : Analytic.genus (gammaDelta 37 ⊤) = 2 :=
  genus_gamma0_37 _ (gammaDelta_top_eq 37)

end Paper60
