import Paper60.NextCountsWork.L21Genus
import Paper60.AutomorphismTables
import Paper60.Level63ModularIndex
import Paper60.AutomorphismLiftingWork.HurwitzGap

/-! # Table 1, row 26 (zero based): `X_Δ(50)`, `Δ = ⟨-1, 29⟩`, genus four, exactly `120`
automorphisms, all modular

`(ℤ/50)ˣ` is cyclic of order `20`, and `29` has order `10` (`29⁵ ≡ -1`), so
`Δ = ⟨29⟩ = {u : u¹⁰ = 1}` is the subgroup of index `2`.

* **Genus.** `Γ_Δ(50)` has index `2 · ψ(50) = 2 · 90 = 180`.  It has no elliptic points of order
  two: these need `d² ≡ -1 mod 50`, i.e. `d ≡ ±7`, and `7¹⁰ ≡ -1`, so `±7 ∉ Δ`.  It has none of
  order three: `d² + d + 1` is odd.  Every cusp stabilizer of `Γ₀(50)` lies in `Γ_Δ(50)`: its
  image in `(ℤ/50)ˣ` is `1 + w a c` with `50 ∣ w c²`, hence `10 ∣ w c`, so `(1 + w a c)¹⁰ = 1`.
  So each of the `12` cusps of `X₀(50)` has `2` preimages, and `12 g + 6 · 24 = 12 + 180`, `g = 4`.
* **Divisibility.** `table1_modularAutomorphisms 26`: the `120` modular automorphisms form a
  subgroup, so `120 ∣ #Aut`.
* **Hurwitz gap.** In characteristic zero `#Aut = 84 (4 - 1) = 252` or `#Aut ≤ 48 (4 - 1) = 144`
  (`Paper60.HurwitzGap.card_algEquiv_eq_or_le_of_charZero`: a positive Riemann–Hurwitz deficit
  is `1/42`, from the signature `(0; 2, 3, 7)`, or at least `1/24`).  This excludes `240`.

So `#Aut` is a positive multiple of `120` that is at most `144` or equal to `252`; hence
`#Aut = 120` and every automorphism is modular. -/

namespace Paper60.L50

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint UpperHalfPlane

/-- The subgroup of Table 1, row 26. -/
abbrev D50 : Subgroup (ZMod 50)ˣ := (NormalizerLean.Table1.entries 26).subgroup

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 50 D50

theorem D50_index : D50.index = 2 := (NormalizerLean.Table1.indices 26).1

theorem neg_one_mem_D50 : (-1 : (ZMod 50)ˣ) ∈ D50 := by
  apply (show Subgroup.zpowers (-1 : (ZMod 50)ˣ) ≤ D50 from
    le_trans le_sup_left (le_trans le_sup_left le_sup_left))
  exact Subgroup.mem_zpowers _

/-- Every element of `Δ` has order dividing `10`. -/
theorem pow10_of_mem_D50 {u : (ZMod 50)ˣ} (hu : u ∈ D50) : u ^ 10 = 1 := by
  have hle : (NormalizerLean.Table1.entries 26).subgroup ≤
      (powMonoidHom 10 : (ZMod (NormalizerLean.Table1.entries 26).level)ˣ →* _).ker := by
    change NormalizerLean.Table1.delta _ _ _ ≤ _
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
      exact (Subgroup.zpowers_le).mpr (by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]; decide +kernel)
  exact hle hu

/-- Conversely every unit with `u¹⁰ = 1` lies in `Δ = ⟨29⟩`. -/
theorem mem_D50_of_pow_ten {u : (ZMod 50)ˣ} (hu : (u : ZMod 50) ^ 10 = 1) : u ∈ D50 := by
  let v : (ZMod 50)ˣ := (NormalizerLean.Table1.entries 26).unit₁
  have hz : Subgroup.zpowers v ≤ D50 :=
    le_trans le_sup_right (le_trans le_sup_left le_sup_left)
  have h29 : (v : ZMod 50) = 29 := by
    decide +kernel
  have check : ∀ x : ZMod 50, x ^ 10 = 1 → ∃ j, j < 10 ∧ (29 : ZMod 50) ^ j = x := by
    decide +kernel
  obtain ⟨j, -, hj⟩ := check _ hu
  have hu' : u = v ^ j :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, h29, hj])
  rw [hu']
  exact hz (Subgroup.npow_mem_zpowers _ j)

theorem trace_conj (γ X : SL(2, ℤ)) :
    (γ * X * γ⁻¹) 0 0 + (γ * X * γ⁻¹) 1 1 = X 0 0 + X 1 1 :=
  L21.trace_conj γ X

/-- An element of `Γ_Δ(50)` with trace `t` satisfies `d¹⁰ = 1`, `(t - d) d = 1` mod `50`. -/
theorem residues_of_mem {g : SL(2, ℤ)} (hg : g ∈ H) :
    ((g 1 1 : ℤ) : ZMod 50) ^ 10 = 1 ∧
      (((g 0 0 + g 1 1 : ℤ) : ZMod 50) - ((g 1 1 : ℤ) : ZMod 50)) * ((g 1 1 : ℤ) : ZMod 50) =
        1 := by
  obtain ⟨hg0, u, hu, he⟩ := mem_gammaDelta_iff.mp hg
  have h1 : (((g 1 0 : ℤ) : ZMod 50)) = 0 := CongruenceSubgroup.Gamma0_mem.mp hg0
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 50) hdetZ
  push_cast at hdet ⊢
  rw [h1, mul_zero, sub_zero] at hdet
  refine ⟨?_, by rw [add_sub_cancel_right]; exact hdet⟩
  have := congrArg (fun v : (ZMod 50)ˣ => (v : ZMod 50)) (pow10_of_mem_D50 hu)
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
  have check : ∀ d : ZMod 50, d ^ 10 = 1 → (0 - d) * d = 1 → False := by decide +kernel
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
  have check : ∀ d : ZMod 50, d ^ 10 = 1 → (-1 - d) * d = 1 → False := by decide +kernel
  exact check _ h1 h2

theorem subgroupOf_eq : H.subgroupOf (Gamma0 50) = D50.comap (gamma0UnitMap 50) :=
  Level37.gammaDelta_subgroupOf 50 D50

theorem relIndex_H : H.relIndex (Gamma0 50) = 2 := by
  rw [Subgroup.relIndex, subgroupOf_eq,
    Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 50) from
      Gamma0Map_toHomUnits_surjective (N := 50)),
    D50_index]

theorem gamma0_index : (Gamma0 50).index = 90 := by
  have h := Gamma0_index_mul_prod_primeFactors (N := 50)
  have hp : (50 : ℕ).primeFactors = {2, 5} := by decide +kernel
  rw [hp] at h
  simp at h
  omega

theorem H_le : H ≤ Gamma0 50 := gammaDelta_le_gamma0 50 D50

theorem H_index : H.index = 180 := by
  rw [← Subgroup.relIndex_mul_index H_le, relIndex_H, gamma0_index]

theorem H_withCenter : H.withCenter = H :=
  Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    ((neg_one_mem_gammaDelta_iff 50 D50).mpr neg_one_mem_D50))

theorem gamma0_cusps : Nat.card ((Gamma0 50).map sl2zToPSL2R).CuspOrbit = 12 := by
  rw [card_cuspOrbit_Gamma0]
  decide +kernel

noncomputable abbrev HR : Subgroup PSL(2, ℝ) := H.map sl2zToPSL2R
abbrev GR : Subgroup PSL(2, ℝ) := (Gamma0 50).map sl2zToPSL2R

theorem cover_le : HR ≤ GR := Subgroup.map_mono H_le

theorem projectiveRelIndex : HR.relIndex GR = 2 := by
  have hh := H.relIndex_map_sl2zToPSL2R
  rw [H_withCenter, H_index] at hh
  have hg := (Gamma0 50).relIndex_map_sl2zToPSL2R
  rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    (CongruenceSubgroup.neg_one_mem_Gamma0 (N := 50))), gamma0_index] at hg
  have hm := Subgroup.relIndex_mul_relIndex HR GR psl2zToPSL2R.range
    cover_le (Gamma0 50).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [hg, hh] at hm
  omega

instance : HR.IsFiniteRelIndex GR := ⟨by rw [projectiveRelIndex]; decide⟩

instance : (HR.subgroupOf GR).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer cover_le).mpr (Level37.map_le_normalizer 50 D50)

/-- The image of a cusp generator of `Γ₀(50)` in `(ℤ/50)ˣ` is `1 + w a c` with `50 ∣ w c²`;
then `10 ∣ w c`, so it has order dividing `10`, hence lies in `Δ`. -/
theorem cuspGenerator_mem (γ : SL(2, ℤ)) : (cuspGeneratorGamma0 50 γ : SL(2, ℤ)) ∈ H := by
  let g := cuspGeneratorGamma0 50 γ
  let u := gamma0UnitMap 50 g
  apply mem_gammaDelta_iff.mpr
  refine ⟨g.property, u, ?_, rfl⟩
  let w : ℤ := cuspWidthGamma0 50 γ
  let c : ℤ := γ 1 0
  have hd : (50 : ℤ) ∣ w * c ^ 2 := natCast_dvd_cuspWidthGamma0_mul_sq 50 γ
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 50).mpr hd
  push_cast at he
  have check : ∀ a b : ZMod 50, a * b ^ 2 = 0 → 5 * (a * b) = 0 := by decide +kernel
  have check2 : ∀ x : ZMod 50, 5 * x = 0 → (1 + x) ^ 10 = 1 := by decide +kernel
  have hwc := check _ _ he
  apply mem_D50_of_pow_ten
  change (Gamma0Map 50 g) ^ 10 = 1
  rw [Gamma0Map_cuspGeneratorGamma0]
  change ((1 + w * γ 0 0 * c : ℤ) : ZMod 50) ^ 10 = 1
  push_cast
  apply check2
  linear_combination ((γ 0 0 : ℤ) : ZMod 50) * hwc

theorem cusp_stabilizer_le (γ : SL(2, ℤ)) :
    stabilizer GR (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) ≤ HR.subgroupOf GR := by
  let D := cuspDatumGamma0 50 γ
  change stabilizer GR D.cusp ≤ HR.subgroupOf GR
  rw [← D.zpowers_generator, Subgroup.zpowers_le]
  change ((D.generator : GR) : PSL(2, ℝ)) ∈ HR
  rw [cuspDatumGamma0_generator]
  exact Subgroup.mem_map_of_mem _ (cuspGenerator_mem γ)

theorem cuspFiber_card (C : GR.CuspOrbit) :
    Nat.card {D : HR.CuspOrbit // Subgroup.cuspOrbitMap cover_le D = C} = 2 := by
  obtain ⟨γ, rfl⟩ := (Gamma0 50).cuspOrbitOfSL2Z_surjective C
  let x : OnePoint ℝ := sl2zToPSL2R γ • ∞
  let K := HR.subgroupOf GR
  have e := Subgroup.cuspOrbitFiberEquivBoundaryOrbitFiber cover_le
    ((Gamma0 50).cuspOrbitOfSL2Z γ)
  have eqBoundary : ((Gamma0 50).cuspOrbitOfSL2Z γ : GR.BoundaryOrbit) = Quotient.mk'' x :=
    (Gamma0 50).cuspOrbitOfSL2Z_val γ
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

/-- **`X_Δ(50)` has genus four.** -/
theorem genus_H : Analytic.genus H = 4 := by
  have heq := H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [ellipticTwo, ellipticThree, H_withCenter, H_index] at heq
  change 12 * Analytic.genus H + 3 * 0 + 4 * 0 +
    6 * Nat.card HR.CuspOrbit = 12 + 180 at heq
  rw [cusps] at heq
  omega

/-! ### The function field and the Hurwitz gap -/

open TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

abbrev X50 := Analytic.Curve H

noncomputable instance : CompactSpace X50 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X50 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(50)`. -/
abbrev K50 := MeromorphicFunction X50

theorem k50_genus : TauCeti.genus ℂ K50 = 4 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X50)).trans genus_H)

theorem k50_isFunctionField : IsFunctionField ℂ K50 := MeromorphicFunction.isFunctionField

instance finiteFieldAut : Finite (K50 ≃ₐ[ℂ] K50) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k50_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X50) (Y := X50)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K50 ≃ₐ[ℂ] K50) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X50) (Y := X50))

/-- **Hurwitz gap**: `#Aut(X_Δ(50)) = 252` or `#Aut(X_Δ(50)) ≤ 144`. -/
theorem card_aut_eq_or_le : Nat.card (Analytic.Aut H) = 252 ∨ Nat.card (Analytic.Aut H) ≤ 144 := by
  rw [card_aut_eq_card_fieldAut]
  have h := HurwitzGap.card_algEquiv_eq_or_le_of_charZero
    (F := K50) k50_isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k50_genus]; decide)
  simpa only [k50_genus] using h

/-- The `120` modular automorphisms (Table 1) form a subgroup, so `120 ∣ #Aut`. -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 120 := by
  have h := table1_modularAutomorphisms (26 : Fin 42)
  exact h

theorem dvd_card_aut : 120 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

/-- **`#Aut(X_Δ(50)) = 120`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 120 := by
  have hgap := card_aut_eq_or_le
  have hge : 120 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

end Paper60.L50

namespace Paper60

/-- **Table 1, row 26**: `X_Δ(50)` with `Δ = ⟨−1, 29⟩` has genus `4` and exactly `120`
automorphisms, all of them modular. -/
theorem table1_row26_genus_full_aut :
    let r := NormalizerLean.Table1.entries (26 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 4 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 120 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) //
      Analytic.IsModular u} = 120 := L50.modular_card
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 120 := L50.card_aut
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L50.finiteAut
  refine ⟨L50.genus_H, heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60

#print axioms Paper60.L50.genus_H
#print axioms Paper60.L50.card_aut
#print axioms Paper60.table1_row26_genus_full_aut
