import Paper60.NextCountsWork.L21Genus
import Paper60.AutomorphismTables
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 25 (zero based): `X_Δ(49)`, `Δ = ⟨-1, 27⟩`, genus three, exactly `168`
automorphisms, all modular

`Δ = ⟨-1, 27⟩` is the subgroup of order `14` (index `3`) of the cyclic group `(ℤ/49)ˣ`, so every
`d ∈ Δ` satisfies `d¹⁴ = 1`.

* **Genus.** `Γ_Δ(49)` has index `3 · ψ(49) = 3 · 56 = 168`.  It has no elliptic points: an
  elliptic element of order two or three with lower-right entry `d ∈ Δ` gives `d² = -1` or
  `d² + d + 1 = 0` modulo `49`, which together with `d¹⁴ = 1` is impossible.  Every cusp
  stabilizer of `Γ₀(49)` lies in `Γ_Δ(49)`: its image in `(ℤ/49)ˣ` is `1 + w a c` with
  `49 ∣ w c²`, hence `7 ∣ w c`, so it lies in the subgroup of order `7`, which is contained in
  `Δ`.  So each of the `8` cusps of `X₀(49)` has `3` preimages and `12 g + 6 · 24 = 12 + 168`,
  `g = 3`.
* **Upper bound.** Hurwitz in characteristic zero: `#Aut ≤ 84 (3 - 1) = 168`.
* **Lower bound.** `table1_modularAutomorphisms 25`: `168` modular automorphisms.

Hence `#Aut = 168` and, the modular automorphisms forming a subset of the same cardinality,
every automorphism is modular. -/

namespace Paper60.L49

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint UpperHalfPlane

/-- The subgroup of Table 1, row 25. -/
abbrev D49 : Subgroup (ZMod 49)ˣ := (NormalizerLean.Table1.entries 25).subgroup

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 49 D49

theorem D49_index : D49.index = 3 := (NormalizerLean.Table1.indices 25).1

theorem neg_one_mem_D49 : (-1 : (ZMod 49)ˣ) ∈ D49 := by
  apply (show Subgroup.zpowers (-1 : (ZMod 49)ˣ) ≤ D49 from
    le_trans le_sup_left (le_trans le_sup_left le_sup_left))
  exact Subgroup.mem_zpowers _

/-- Every element of `Δ` has order dividing `14`. -/
theorem pow14_of_mem_D49 {u : (ZMod 49)ˣ} (hu : u ∈ D49) : u ^ 14 = 1 := by
  have hle : (NormalizerLean.Table1.entries 25).subgroup ≤
      (powMonoidHom 14 : (ZMod (NormalizerLean.Table1.entries 25).level)ˣ →* _).ker := by
    change NormalizerLean.Table1.delta _ _ _ ≤ _
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
      exact (Subgroup.zpowers_le).mpr (by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]; decide +kernel)
  exact hle hu

/-- The subgroup of order `7` of `(ℤ/49)ˣ` (the units `≡ 1 mod 7`) lies in `Δ`; it is generated
by `27² = 43`. -/
theorem mem_D49_of_pow_seven {u : (ZMod 49)ˣ} (hu : (u : ZMod 49) ^ 7 = 1) : u ∈ D49 := by
  let v : (ZMod 49)ˣ := (NormalizerLean.Table1.entries 25).unit₁
  have hz : Subgroup.zpowers v ≤ D49 :=
    le_trans le_sup_right (le_trans le_sup_left le_sup_left)
  have h27 : (v : ZMod 49) = 27 := by
    decide +kernel
  have check : ∀ x : ZMod 49, x ^ 7 = 1 → ∃ j, j < 14 ∧ (27 : ZMod 49) ^ j = x := by
    decide +kernel
  obtain ⟨j, -, hj⟩ := check _ hu
  have hu' : u = v ^ j :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, h27, hj])
  rw [hu']
  exact hz (Subgroup.npow_mem_zpowers _ j)

theorem trace_conj (γ X : SL(2, ℤ)) :
    (γ * X * γ⁻¹) 0 0 + (γ * X * γ⁻¹) 1 1 = X 0 0 + X 1 1 :=
  L21.trace_conj γ X

/-- An element of `Γ_Δ(49)` with trace `t` satisfies `d¹⁴ = 1`, `(t - d) d = 1` mod `49`. -/
theorem residues_of_mem {g : SL(2, ℤ)} (hg : g ∈ H) :
    ((g 1 1 : ℤ) : ZMod 49) ^ 14 = 1 ∧
      (((g 0 0 + g 1 1 : ℤ) : ZMod 49) - ((g 1 1 : ℤ) : ZMod 49)) * ((g 1 1 : ℤ) : ZMod 49) =
        1 := by
  obtain ⟨hg0, u, hu, he⟩ := mem_gammaDelta_iff.mp hg
  have h1 : (((g 1 0 : ℤ) : ZMod 49)) = 0 := CongruenceSubgroup.Gamma0_mem.mp hg0
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 49) hdetZ
  push_cast at hdet ⊢
  rw [h1, mul_zero, sub_zero] at hdet
  refine ⟨?_, by rw [add_sub_cancel_right]; exact hdet⟩
  have := congrArg (fun v : (ZMod 49)ˣ => (v : ZMod 49)) (pow14_of_mem_D49 hu)
  simp only [Units.val_pow_eq_pow_val, Units.val_one] at this
  rw [← he]; exact this

theorem ellipticTwo :
    Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} = 0 := by
  apply H.card_orderTwoElliptic_map_eq_zero
  intro γ h
  obtain ⟨h1, h2⟩ := residues_of_mem h
  rw [trace_conj] at h2
  have hS : (ModularGroup.S 0 0 + ModularGroup.S 1 1 : ℤ) = 0 := by
    simp [ModularGroup.coe_S]
  rw [hS] at h2
  push_cast at h2
  have check : ∀ d : ZMod 49, d ^ 14 = 1 → (0 - d) * d = 1 → False := by decide +kernel
  exact check _ h1 h2

theorem ellipticThree :
    Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} = 0 := by
  apply H.card_orderThreeElliptic_map_eq_zero
  intro γ h
  obtain ⟨h1, h2⟩ := residues_of_mem h
  rw [trace_conj] at h2
  have hS : ((ModularGroup.T⁻¹ * ModularGroup.S) 0 0 +
      (ModularGroup.T⁻¹ * ModularGroup.S) 1 1 : ℤ) = -1 := by
    simp only [coe_mul, ModularGroup.coe_T_inv, ModularGroup.coe_S]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hS] at h2
  push_cast at h2
  have check : ∀ d : ZMod 49, d ^ 14 = 1 → (-1 - d) * d = 1 → False := by decide +kernel
  exact check _ h1 h2

theorem subgroupOf_eq : H.subgroupOf (Gamma0 49) = D49.comap (gamma0UnitMap 49) :=
  Level37.gammaDelta_subgroupOf 49 D49

theorem relIndex_H : H.relIndex (Gamma0 49) = 3 := by
  rw [Subgroup.relIndex, subgroupOf_eq,
    Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 49) from
      Gamma0Map_toHomUnits_surjective (N := 49)),
    D49_index]

theorem gamma0_index : (Gamma0 49).index = 56 := by
  have h := Gamma0_index_mul_prod_primeFactors (N := 49)
  have hp : (49 : ℕ).primeFactors = {7} := by decide +kernel
  rw [hp] at h
  simp at h
  omega

theorem H_le : H ≤ Gamma0 49 := gammaDelta_le_gamma0 49 D49

theorem H_index : H.index = 168 := by
  rw [← Subgroup.relIndex_mul_index H_le, relIndex_H, gamma0_index]

theorem H_withCenter : H.withCenter = H :=
  Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    ((neg_one_mem_gammaDelta_iff 49 D49).mpr neg_one_mem_D49))

theorem gamma0_cusps : Nat.card ((Gamma0 49).map sl2zToPSL2R).CuspOrbit = 8 := by
  rw [card_cuspOrbit_Gamma0]
  decide +kernel

noncomputable abbrev HR : Subgroup PSL(2, ℝ) := H.map sl2zToPSL2R
abbrev GR : Subgroup PSL(2, ℝ) := (Gamma0 49).map sl2zToPSL2R

theorem cover_le : HR ≤ GR := Subgroup.map_mono H_le

theorem projectiveRelIndex : HR.relIndex GR = 3 := by
  have hh := H.relIndex_map_sl2zToPSL2R
  rw [H_withCenter, H_index] at hh
  have hg := (Gamma0 49).relIndex_map_sl2zToPSL2R
  rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    (CongruenceSubgroup.neg_one_mem_Gamma0 (N := 49))), gamma0_index] at hg
  have hm := Subgroup.relIndex_mul_relIndex HR GR psl2zToPSL2R.range
    cover_le (Gamma0 49).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [hg, hh] at hm
  omega

instance : HR.IsFiniteRelIndex GR := ⟨by rw [projectiveRelIndex]; decide⟩

instance : (HR.subgroupOf GR).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer cover_le).mpr (Level37.map_le_normalizer 49 D49)

/-- The image of a cusp generator of `Γ₀(49)` in `(ℤ/49)ˣ` is `1 + w a c` with `49 ∣ w c²`;
it has order dividing `7`, hence lies in `Δ`. -/
theorem cuspGenerator_mem (γ : SL(2, ℤ)) : (cuspGeneratorGamma0 49 γ : SL(2, ℤ)) ∈ H := by
  let g := cuspGeneratorGamma0 49 γ
  let u := gamma0UnitMap 49 g
  apply mem_gammaDelta_iff.mpr
  refine ⟨g.property, u, ?_, rfl⟩
  let w : ℤ := cuspWidthGamma0 49 γ
  let c : ℤ := γ 1 0
  have hd : (49 : ℤ) ∣ w * c ^ 2 := natCast_dvd_cuspWidthGamma0_mul_sq 49 γ
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr hd
  push_cast at he
  have check : ∀ a b : ZMod 49, a * b ^ 2 = 0 → 7 * (a * b) = 0 := by decide +kernel
  have check2 : ∀ x : ZMod 49, 7 * x = 0 → (1 + x) ^ 7 = 1 := by decide +kernel
  have hwc := check _ _ he
  apply mem_D49_of_pow_seven
  change (Gamma0Map 49 g) ^ 7 = 1
  rw [Gamma0Map_cuspGeneratorGamma0]
  change ((1 + w * γ 0 0 * c : ℤ) : ZMod 49) ^ 7 = 1
  push_cast
  apply check2
  linear_combination ((γ 0 0 : ℤ) : ZMod 49) * hwc

theorem cusp_stabilizer_le (γ : SL(2, ℤ)) :
    stabilizer GR (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) ≤ HR.subgroupOf GR := by
  let D := cuspDatumGamma0 49 γ
  change stabilizer GR D.cusp ≤ HR.subgroupOf GR
  rw [← D.zpowers_generator, Subgroup.zpowers_le]
  change ((D.generator : GR) : PSL(2, ℝ)) ∈ HR
  rw [cuspDatumGamma0_generator]
  exact Subgroup.mem_map_of_mem _ (cuspGenerator_mem γ)

theorem cuspFiber_card (C : GR.CuspOrbit) :
    Nat.card {D : HR.CuspOrbit // Subgroup.cuspOrbitMap cover_le D = C} = 3 := by
  obtain ⟨γ, rfl⟩ := (Gamma0 49).cuspOrbitOfSL2Z_surjective C
  let x : OnePoint ℝ := sl2zToPSL2R γ • ∞
  let K := HR.subgroupOf GR
  have e := Subgroup.cuspOrbitFiberEquivBoundaryOrbitFiber cover_le
    ((Gamma0 49).cuspOrbitOfSL2Z γ)
  have eqBoundary : ((Gamma0 49).cuspOrbitOfSL2Z γ : GR.BoundaryOrbit) = Quotient.mk'' x :=
    (Gamma0 49).cuspOrbitOfSL2Z_val γ
  rw [Nat.card_congr e, eqBoundary,
    ← Nat.card_congr (stabilizerOrbitRelQuotientEquivOrbitRelMapFiber cover_le x)]
  have htriv (g : stabilizer GR x) (q : GR ⧸ K) : g • q = q := by
    have hg : (g : GR) ∈ K := cusp_stabilizer_le γ g.property
    induction q using QuotientGroup.induction_on with
    | H a =>
      change (QuotientGroup.mk ((g : GR) * a) : GR ⧸ K) = QuotientGroup.mk a
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hg, one_mul]
  have hi : Function.Injective (Quotient.mk'' :
      GR ⧸ K → orbitRel.Quotient (stabilizer GR x) (GR ⧸ K)) := by
    intro a b hab
    obtain ⟨g, hg⟩ := Quotient.exact hab
    exact hg.symm.trans (htriv g b)
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hi, Quotient.mk''_surjective⟩)]
  exact projectiveRelIndex

theorem cusps : Nat.card HR.CuspOrbit = 24 := by
  classical
  let _ := Fintype.ofFinite GR.CuspOrbit
  let _ (C : GR.CuspOrbit) := Subgroup.finite_fiber_cuspOrbitMap cover_le C
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Subgroup.cuspOrbitMap cover_le)),
    Nat.card_sigma]
  simp_rw [cuspFiber_card]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    gamma0_cusps]

/-- **`X_Δ(49)` has genus three.** -/
theorem genus_H : Analytic.genus H = 3 := by
  have heq := H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [ellipticTwo, ellipticThree, H_withCenter, H_index] at heq
  change 12 * Analytic.genus H + 3 * 0 + 4 * 0 +
    6 * Nat.card HR.CuspOrbit = 12 + 168 at heq
  rw [cusps] at heq
  omega

/-! ### The function field and the Hurwitz bound -/

open TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

abbrev X49 := Analytic.Curve H

noncomputable instance : CompactSpace X49 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X49 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(49)`. -/
abbrev K49 := MeromorphicFunction X49

theorem k49_genus : TauCeti.genus ℂ K49 = 3 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X49)).trans genus_H)

theorem k49_isFunctionField : IsFunctionField ℂ K49 := MeromorphicFunction.isFunctionField

instance finiteFieldAut : Finite (K49 ≃ₐ[ℂ] K49) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k49_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X49) (Y := X49)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K49 ≃ₐ[ℂ] K49) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X49) (Y := X49))

/-- **Hurwitz**: `#Aut(X_Δ(49)) ≤ 84 (3 - 1) = 168`. -/
theorem card_aut_le : Nat.card (Analytic.Aut H) ≤ 168 := by
  rw [card_aut_eq_card_fieldAut]
  have h := card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero
    (F := K49) k49_isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k49_genus]; decide)
  simpa only [k49_genus] using h

end Paper60.L49

namespace Paper60

/-- **Table 1, row 25**: `X_Δ(49)` with `Δ = ⟨−1, 27⟩` has genus `3` and exactly `168`
automorphisms, all of them modular. -/
theorem table1_row25_genus_full_aut :
    let r := NormalizerLean.Table1.entries (25 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 3 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 168 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod := table1_modularAutomorphisms (25 : Fin 42)
  have h168 : r.modularCount = 168 := by decide
  change Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} =
    r.modularCount at hmod
  rw [h168] at hmod
  have hle : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ≤ 168 := L49.card_aut_le
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L49.finiteAut
  have hge : 168 ≤ Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) := by
    rw [← hmod]
    exact Finite.card_subtype_le _
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 168 :=
    le_antisymm hle hge
  refine ⟨L49.genus_H, heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60

#print axioms Paper60.L49.genus_H
#print axioms Paper60.L49.card_aut_le
#print axioms Paper60.table1_row25_genus_full_aut
