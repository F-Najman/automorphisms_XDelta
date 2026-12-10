import Paper60.CompactCurve
import Paper60.Congruence
import Paper60.ExceptionalLevels
import Mathlib.GroupTheory.IndexNormal
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Fiber
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus

/-! The signatures and unramified forgetful map of the exceptional level-63 complex curve. -/

namespace Paper60

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint UpperHalfPlane

private noncomputable abbrev H63 := gammaDelta 63 delta63
private abbrev G63 := Gamma0 63

private theorem delta63_subgroupOf : H63.subgroupOf G63 = delta63.comap (gamma0UnitMap 63) := by
  ext g
  change (g : SL(2, ℤ)) ∈ H63 ↔ gamma0UnitMap 63 g ∈ delta63
  rw [mem_gammaDelta_iff]
  constructor
  · rintro ⟨_, u, hu, he⟩
    rwa [show gamma0UnitMap 63 g = u from Units.ext he.symm]
  · intro hg
    exact ⟨g.property, gamma0UnitMap 63 g, hg, rfl⟩

theorem gammaDelta63_relIndex : H63.relIndex G63 = 2 := by
  rw [Subgroup.relIndex, delta63_subgroupOf,
    Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 63) from
      Gamma0Map_toHomUnits_surjective (N := 63)),
    delta63_index]

private theorem gamma0_63_index : G63.index = 96 := by
  change (Gamma0 63).index = 96
  rw [show (63 : ℕ) = 3 ^ 2 * 7 by decide, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_power_index 3 (by decide) 2 (by decide), Gamma0_prime_index 7 (by decide)]
  decide

theorem gammaDelta63_index : H63.index = 192 := by
  rw [← Subgroup.relIndex_mul_index (gammaDelta_le_gamma0 63 delta63),
    gammaDelta63_relIndex, gamma0_63_index]

private theorem gammaDelta63_withCenter : H63.withCenter = H63 :=
  Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    ((neg_one_mem_gammaDelta_iff 63 delta63).mpr neg_one_mem_delta63))

private theorem bottom_row_nonzero_mod_three (γ : SL(2, ℤ)) :
    ¬ ((γ 1 0 : ZMod 3) = 0 ∧ (γ 1 1 : ZMod 3) = 0) := by
  rintro ⟨h0, h1⟩
  have hd := congrArg (fun x : ℤ => (x : ZMod 3)) γ.property
  rw [Matrix.det_fin_two] at hd
  push_cast at hd
  change ((γ 0 0 : ZMod 3) * (γ 1 1 : ZMod 3) -
    (γ 0 1 : ZMod 3) * (γ 1 0 : ZMod 3)) = 1 at hd
  simp [h0, h1] at hd

theorem gammaDelta63_ellipticTwo :
    Nat.card {q : orbitRel.Quotient (H63.map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = 0 := by
  apply H63.card_orderTwoElliptic_map_eq_zero
  intro γ h
  have hd := (conj_S_mem_Gamma0_iff γ).mp (gammaDelta_le_gamma0 63 delta63 h)
  have hd' : (3 : ℤ) ∣ γ 1 0 ^ 2 + γ 1 1 ^ 2 := dvd_trans (by decide) hd
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd'
  push_cast at he
  have check : ∀ c d : ZMod 3, c ^ 2 + d ^ 2 = 0 → c = 0 ∧ d = 0 := by decide
  exact bottom_row_nonzero_mod_three γ (check _ _ he)

theorem gammaDelta63_ellipticThree :
    Nat.card {q : orbitRel.Quotient (H63.map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = 0 := by
  apply H63.card_orderThreeElliptic_map_eq_zero
  intro γ h
  have hd := (conj_T_inv_mul_S_mem_Gamma0_iff γ).mp (gammaDelta_le_gamma0 63 delta63 h)
  have hd' : (9 : ℤ) ∣ γ 1 0 ^ 2 - γ 1 0 * γ 1 1 + γ 1 1 ^ 2 := dvd_trans (by decide) hd
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hd'
  push_cast at he
  have check : ∀ c d : ZMod 9, c ^ 2 - c * d + d ^ 2 = 0 →
      ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) c = 0 ∧
        ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) d = 0 := by decide
  exact bottom_row_nonzero_mod_three γ (by simpa using check _ _ he)

theorem gamma0_63_cusps : Nat.card (G63.map sl2zToPSL2R).CuspOrbit = 8 := by
  rw [card_cuspOrbit_Gamma0]
  decide

/-- The level and elliptic counts reduce genus nine to a cusp count of sixteen. -/
theorem gammaDelta63_genus_eq_nine_iff :
    Analytic.genus H63 = 9 ↔ Nat.card (H63.map sl2zToPSL2R).CuspOrbit = 16 := by
  have heq := H63.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [gammaDelta63_ellipticTwo, gammaDelta63_ellipticThree, gammaDelta63_withCenter,
    gammaDelta63_index] at heq
  change 12 * Analytic.genus H63 + 3 * 0 + 4 * 0 +
    6 * Nat.card (H63.map sl2zToPSL2R).CuspOrbit = 12 + 192 at heq
  omega

private noncomputable abbrev H63R := H63.map sl2zToPSL2R
private abbrev G63R := G63.map sl2zToPSL2R

private theorem level63_cover_le : H63R ≤ G63R :=
  Subgroup.map_mono (gammaDelta_le_gamma0 63 delta63)

theorem gammaDelta63_projectiveRelIndex : H63R.relIndex G63R = 2 := by
  have hh := H63.relIndex_map_sl2zToPSL2R
  rw [gammaDelta63_withCenter, gammaDelta63_index] at hh
  have hg := G63.relIndex_map_sl2zToPSL2R
  rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    (CongruenceSubgroup.neg_one_mem_Gamma0 (N := 63))), gamma0_63_index] at hg
  have hm := Subgroup.relIndex_mul_relIndex H63R G63R psl2zToPSL2R.range
    level63_cover_le G63.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [hg, hh] at hm
  omega

private instance : H63R.IsFiniteRelIndex G63R :=
  ⟨by rw [gammaDelta63_projectiveRelIndex]; decide⟩

private instance : (H63R.subgroupOf G63R).Normal :=
  Subgroup.normal_of_index_eq_two gammaDelta63_projectiveRelIndex

/-- The generator of every cusp stabilizer in `Gamma0 63` lies in the exceptional subgroup. -/
theorem gammaDelta63_cuspGenerator_mem (γ : SL(2, ℤ)) :
    (cuspGeneratorGamma0 63 γ : SL(2, ℤ)) ∈ H63 := by
  let g := cuspGeneratorGamma0 63 γ
  let u := gamma0UnitMap 63 g
  apply mem_gammaDelta_iff.mpr
  refine ⟨g.property, u, ?_, rfl⟩
  let w : ℤ := cuspWidthGamma0 63 γ
  let c : ℤ := γ 1 0
  have hd : (21 : ℤ) ∣ w * c ^ 2 := dvd_trans (by decide)
    (natCast_dvd_cuspWidthGamma0_mul_sq 63 γ)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 21).mpr hd
  push_cast at he
  have check : ∀ a b : ZMod 21, a * b ^ 2 = 0 → a * b = 0 := by decide
  have hwc := check _ _ he
  have hmap : ZMod.unitsMap (by decide : 21 ∣ 63) u = 1 := by
    apply Units.ext
    change ZMod.castHom (by decide : 21 ∣ 63) (ZMod 21) (Gamma0Map 63 g) = 1
    rw [Gamma0Map_cuspGeneratorGamma0, map_intCast]
    change ((1 + w * γ 0 0 * c : ℤ) : ZMod 21) = 1
    push_cast
    rw [mul_right_comm, hwc, zero_mul, add_zero]
  have hf := exceptionalCharacter63.factorsThrough_conductor
  rw [exceptionalCharacter63_conductor] at hf
  exact (DirichletCharacter.factorsThrough_iff_ker_unitsMap (by decide : 21 ∣ 63)).mp hf hmap

private theorem cusp_stabilizer_le (γ : SL(2, ℤ)) :
    stabilizer G63R (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) ≤ H63R.subgroupOf G63R := by
  let D := cuspDatumGamma0 63 γ
  change stabilizer G63R D.cusp ≤ H63R.subgroupOf G63R
  rw [← D.zpowers_generator, Subgroup.zpowers_le]
  change ((D.generator : G63R) : PSL(2, ℝ)) ∈ H63R
  rw [cuspDatumGamma0_generator]
  exact Subgroup.mem_map_of_mem _ (gammaDelta63_cuspGenerator_mem γ)

theorem gammaDelta63_cuspFiber_card (C : G63R.CuspOrbit) :
    Nat.card {D : H63R.CuspOrbit // Subgroup.cuspOrbitMap level63_cover_le D = C} = 2 := by
  obtain ⟨γ, rfl⟩ := G63.cuspOrbitOfSL2Z_surjective C
  let x : OnePoint ℝ := sl2zToPSL2R γ • ∞
  let K := H63R.subgroupOf G63R
  have e := Subgroup.cuspOrbitFiberEquivBoundaryOrbitFiber level63_cover_le
    (G63.cuspOrbitOfSL2Z γ)
  have eqBoundary : (G63.cuspOrbitOfSL2Z γ : G63R.BoundaryOrbit) = Quotient.mk'' x :=
    G63.cuspOrbitOfSL2Z_val γ
  rw [Nat.card_congr e, eqBoundary,
    ← Nat.card_congr (stabilizerOrbitRelQuotientEquivOrbitRelMapFiber level63_cover_le x)]
  have htriv (g : stabilizer G63R x) (q : G63R ⧸ K) : g • q = q := by
    have hg : (g : G63R) ∈ K := cusp_stabilizer_le γ g.property
    induction q using QuotientGroup.induction_on with
    | H a =>
      change (QuotientGroup.mk ((g : G63R) * a) : G63R ⧸ K) = QuotientGroup.mk a
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hg, one_mul]
  have hi : Function.Injective (Quotient.mk'' :
      G63R ⧸ K → orbitRel.Quotient (stabilizer G63R x) (G63R ⧸ K)) := by
    intro a b hab
    obtain ⟨g, hg⟩ := Quotient.exact hab
    exact hg.symm.trans (htriv g b)
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hi, Quotient.mk''_surjective⟩)]
  exact gammaDelta63_projectiveRelIndex

theorem gammaDelta63_cusps : Nat.card H63R.CuspOrbit = 16 := by
  classical
  let _ := Fintype.ofFinite G63R.CuspOrbit
  let _ (C : G63R.CuspOrbit) :=
    Subgroup.finite_fiber_cuspOrbitMap level63_cover_le C
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Subgroup.cuspOrbitMap level63_cover_le)),
    Nat.card_sigma]
  simp_rw [gammaDelta63_cuspFiber_card]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    gamma0_63_cusps]
  rfl

/-- The exceptional complex modular curve `X_Δ(63)` has genus nine. -/
theorem gammaDelta63_genus : Analytic.genus (gammaDelta 63 delta63) = 9 :=
  gammaDelta63_genus_eq_nine_iff.mpr gammaDelta63_cusps

/-- The base complex modular curve `X₀(63)` has genus five. -/
theorem gamma0_63_genus : Analytic.genus (Gamma0 63) = 5 := by
  have h2 : Nat.card {x : ZMod 63 // x ^ 2 + 1 = 0} = 0 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have h3 : Nat.card {x : ZMod 63 // x ^ 2 - x + 1 = 0} = 0 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have heq := twelve_mul_genus_compactifiedQuotient_Gamma0_add 63
  rw [h2, h3, ← card_cuspOrbit_Gamma0, gamma0_63_cusps, gamma0_63_index] at heq
  change 12 * Analytic.genus (Gamma0 63) + 3 * 0 + 4 * 0 + 6 * 8 = 12 + 96 at heq
  omega

open TauCeti.RiemannSurface

/-- The canonical forgetful map of compactified analytic quotients at level 63. -/
noncomputable def level63Forgetful :
    FiniteHolomorphicMap (Analytic.Curve (gammaDelta 63 delta63))
      (Analytic.Curve (Gamma0 63)) :=
  Fuchsian.compactifiedQuotientFiniteHolomorphicMap level63_cover_le

theorem level63Forgetful_degree : degree level63Forgetful = 2 := by
  change degree (Subgroup.compactifiedQuotientMap level63_cover_le) = 2
  rw [Subgroup.degree_compactifiedQuotientMap]
  exact gammaDelta63_projectiveRelIndex

theorem level63Forgetful_ramificationDegree : ramificationDegree level63Forgetful = 0 := by
  have heq := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    level63_cover_le G63.isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus H63 : ℤ) - 2 =
    (H63R.relIndex G63R : ℤ) * (2 * (Analytic.genus G63 : ℤ) - 2) +
      (ramificationDegree level63Forgetful : ℤ) at heq
  rw [gammaDelta63_genus, gamma0_63_genus, gammaDelta63_projectiveRelIndex] at heq
  omega

/-- The forgetful map has local multiplicity one at every point, including at the cusps. -/
theorem level63Forgetful_unramified (x : Analytic.Curve (gammaDelta 63 delta63)) :
    localMultiplicity level63Forgetful x = 1 := by
  let _ := H63.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  exact (ramificationDegree_eq_zero_iff level63Forgetful).mp
    level63Forgetful_ramificationDegree x

theorem level63Forgetful_isCoveringMap : IsCoveringMap level63Forgetful := by
  let _ := H63.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  exact level63Forgetful.isCoveringMap_iff_ramificationDegree_eq_zero.mpr
    level63Forgetful_ramificationDegree

theorem level63Forgetful_card_fiber (y : Analytic.Curve (Gamma0 63)) :
    Nat.card {x // level63Forgetful x = y} = 2 := by
  let _ := H63.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have h := (level63Forgetful.card_fiber_eq_degree_iff y).mpr
    ((level63Forgetful.notMem_branchValues_iff y).mpr
      (fun x _ => level63Forgetful_unramified x))
  rw [level63Forgetful_degree] at h
  change Nat.card ↥(level63Forgetful ⁻¹' ({y} : Set (Analytic.Curve (Gamma0 63)))) = 2
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (level63Forgetful.finite_fiber y)]
  exact h

end Paper60
