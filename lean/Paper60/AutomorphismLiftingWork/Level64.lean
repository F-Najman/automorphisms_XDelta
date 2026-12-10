import Paper60.NextCountsWork.L21Genus
import Paper60.AutomorphismTables
import Paper60.Level63ModularIndex
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! # Table 1, row 31 (zero based): `X_Δ(64)`, `Δ = ⟨-1, 25, 63⟩`, genus five, exactly `192`
automorphisms, all modular

Since `63 = -1`, `Δ = ⟨-1, 25⟩ = {±25ʲ}` has order `16` (index `2`) in
`(ℤ/64)ˣ ≅ C₂ × C₁₆`; it is exactly the set of units with `u⁸ = 1`, i.e. the units `≡ ±1 mod 8`.

* **Genus.** `Γ_Δ(64)` has index `2 · ψ(64) = 2 · 96 = 192`.  It has no elliptic points
  (already `Γ₀(64)` has none: `d² ≡ -1` and `d² + d + 1 ≡ 0 mod 64` are impossible).  Every cusp
  stabilizer of `Γ₀(64)` lies in `Γ_Δ(64)`: its image in `(ℤ/64)ˣ` is `1 + w a c` with
  `64 ∣ w c²`, hence `8 ∣ w c`, so `(1 + w a c)⁸ = 1` and it lies in `Δ`.  So each of the `12`
  cusps of `X₀(64)` has `2` preimages and `12 g + 6 · 24 = 12 + 192`, `g = 5`.
* **Upper bound.** Hurwitz in characteristic zero: `#Aut ≤ 84 (5 - 1) = 336`.
* **Divisibility.** `table1_modularAutomorphisms 31`: the modular automorphisms form a subgroup
  (`Analytic.modularAutSubgroup`) of order `192`, so `192 ∣ #Aut` by Lagrange.

Since `#Aut` is a positive multiple of `192` that is at most `336`, `#Aut = 192`; the modular
subgroup then has full cardinality, so every automorphism is modular. -/

namespace Paper60.L64

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint UpperHalfPlane

/-- The subgroup of Table 1, row 31. -/
abbrev D64 : Subgroup (ZMod 64)ˣ := (NormalizerLean.Table1.entries 31).subgroup

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 64 D64

theorem D64_index : D64.index = 2 := (NormalizerLean.Table1.indices 31).1

theorem neg_one_mem_D64 : (-1 : (ZMod 64)ˣ) ∈ D64 := by
  apply (show Subgroup.zpowers (-1 : (ZMod 64)ˣ) ≤ D64 from
    le_trans le_sup_left (le_trans le_sup_left le_sup_left))
  exact Subgroup.mem_zpowers _

/-- Every element of `Δ` has order dividing `8`. -/
theorem pow8_of_mem_D64 {u : (ZMod 64)ˣ} (hu : u ∈ D64) : u ^ 8 = 1 := by
  have hle : (NormalizerLean.Table1.entries 31).subgroup ≤
      (powMonoidHom 8 : (ZMod (NormalizerLean.Table1.entries 31).level)ˣ →* _).ker := by
    change NormalizerLean.Table1.delta _ _ _ ≤ _
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
      exact (Subgroup.zpowers_le).mpr (by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]; decide +kernel)
  exact hle hu

/-- Conversely every unit with `u⁸ = 1` lies in `Δ = {±25ʲ}`. -/
theorem mem_D64_of_pow_eight {u : (ZMod 64)ˣ} (hu : (u : ZMod 64) ^ 8 = 1) : u ∈ D64 := by
  let v : (ZMod 64)ˣ := (NormalizerLean.Table1.entries 31).unit₁
  have hz : Subgroup.zpowers v ≤ D64 :=
    le_trans le_sup_right (le_trans le_sup_left le_sup_left)
  have hm : Subgroup.zpowers (-1 : (ZMod 64)ˣ) ≤ D64 :=
    le_trans le_sup_left (le_trans le_sup_left le_sup_left)
  have h25 : (v : ZMod 64) = 25 := by
    decide +kernel
  have check : ∀ x : ZMod 64, x ^ 8 = 1 →
      ∃ s, s < 2 ∧ ∃ j, j < 8 ∧ (-1 : ZMod 64) ^ s * (25 : ZMod 64) ^ j = x := by
    decide +kernel
  obtain ⟨s, -, j, -, hj⟩ := check _ hu
  have hu' : u = (-1) ^ s * v ^ j :=
    Units.ext (by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, h25,
        Units.val_neg, Units.val_one, hj])
  rw [hu']
  exact D64.mul_mem (hm (Subgroup.npow_mem_zpowers _ s)) (hz (Subgroup.npow_mem_zpowers _ j))

theorem trace_conj (γ X : SL(2, ℤ)) :
    (γ * X * γ⁻¹) 0 0 + (γ * X * γ⁻¹) 1 1 = X 0 0 + X 1 1 :=
  L21.trace_conj γ X

/-- An element of `Γ_Δ(64)` with trace `t` satisfies `d⁸ = 1`, `(t - d) d = 1` mod `64`. -/
theorem residues_of_mem {g : SL(2, ℤ)} (hg : g ∈ H) :
    ((g 1 1 : ℤ) : ZMod 64) ^ 8 = 1 ∧
      (((g 0 0 + g 1 1 : ℤ) : ZMod 64) - ((g 1 1 : ℤ) : ZMod 64)) * ((g 1 1 : ℤ) : ZMod 64) =
        1 := by
  obtain ⟨hg0, u, hu, he⟩ := mem_gammaDelta_iff.mp hg
  have h1 : (((g 1 0 : ℤ) : ZMod 64)) = 0 := CongruenceSubgroup.Gamma0_mem.mp hg0
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 64) hdetZ
  push_cast at hdet ⊢
  rw [h1, mul_zero, sub_zero] at hdet
  refine ⟨?_, by rw [add_sub_cancel_right]; exact hdet⟩
  have := congrArg (fun v : (ZMod 64)ˣ => (v : ZMod 64)) (pow8_of_mem_D64 hu)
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
  have check : ∀ d : ZMod 64, d ^ 8 = 1 → (0 - d) * d = 1 → False := by decide +kernel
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
  have check : ∀ d : ZMod 64, d ^ 8 = 1 → (-1 - d) * d = 1 → False := by decide +kernel
  exact check _ h1 h2

theorem subgroupOf_eq : H.subgroupOf (Gamma0 64) = D64.comap (gamma0UnitMap 64) :=
  Level37.gammaDelta_subgroupOf 64 D64

theorem relIndex_H : H.relIndex (Gamma0 64) = 2 := by
  rw [Subgroup.relIndex, subgroupOf_eq,
    Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 64) from
      Gamma0Map_toHomUnits_surjective (N := 64)),
    D64_index]

theorem gamma0_index : (Gamma0 64).index = 96 := by
  have h := Gamma0_index_mul_prod_primeFactors (N := 64)
  have hp : (64 : ℕ).primeFactors = {2} := by decide +kernel
  rw [hp] at h
  simp at h
  omega

theorem H_le : H ≤ Gamma0 64 := gammaDelta_le_gamma0 64 D64

theorem H_index : H.index = 192 := by
  rw [← Subgroup.relIndex_mul_index H_le, relIndex_H, gamma0_index]

theorem H_withCenter : H.withCenter = H :=
  Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    ((neg_one_mem_gammaDelta_iff 64 D64).mpr neg_one_mem_D64))

theorem gamma0_cusps : Nat.card ((Gamma0 64).map sl2zToPSL2R).CuspOrbit = 12 := by
  rw [card_cuspOrbit_Gamma0]
  decide +kernel

noncomputable abbrev HR : Subgroup PSL(2, ℝ) := H.map sl2zToPSL2R
abbrev GR : Subgroup PSL(2, ℝ) := (Gamma0 64).map sl2zToPSL2R

theorem cover_le : HR ≤ GR := Subgroup.map_mono H_le

theorem projectiveRelIndex : HR.relIndex GR = 2 := by
  have hh := H.relIndex_map_sl2zToPSL2R
  rw [H_withCenter, H_index] at hh
  have hg := (Gamma0 64).relIndex_map_sl2zToPSL2R
  rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    (CongruenceSubgroup.neg_one_mem_Gamma0 (N := 64))), gamma0_index] at hg
  have hm := Subgroup.relIndex_mul_relIndex HR GR psl2zToPSL2R.range
    cover_le (Gamma0 64).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [hg, hh] at hm
  omega

instance : HR.IsFiniteRelIndex GR := ⟨by rw [projectiveRelIndex]; decide⟩

instance : (HR.subgroupOf GR).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer cover_le).mpr (Level37.map_le_normalizer 64 D64)

/-- The image of a cusp generator of `Γ₀(64)` in `(ℤ/64)ˣ` is `1 + w a c` with `64 ∣ w c²`;
then `8 ∣ w c`, so it has order dividing `8`, hence lies in `Δ`. -/
theorem cuspGenerator_mem (γ : SL(2, ℤ)) : (cuspGeneratorGamma0 64 γ : SL(2, ℤ)) ∈ H := by
  let g := cuspGeneratorGamma0 64 γ
  let u := gamma0UnitMap 64 g
  apply mem_gammaDelta_iff.mpr
  refine ⟨g.property, u, ?_, rfl⟩
  let w : ℤ := cuspWidthGamma0 64 γ
  let c : ℤ := γ 1 0
  have hd : (64 : ℤ) ∣ w * c ^ 2 := natCast_dvd_cuspWidthGamma0_mul_sq 64 γ
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 64).mpr hd
  push_cast at he
  have check : ∀ a b : ZMod 64, a * b ^ 2 = 0 → 8 * (a * b) = 0 := by decide +kernel
  have check2 : ∀ x : ZMod 64, 8 * x = 0 → (1 + x) ^ 8 = 1 := by decide +kernel
  have hwc := check _ _ he
  apply mem_D64_of_pow_eight
  change (Gamma0Map 64 g) ^ 8 = 1
  rw [Gamma0Map_cuspGeneratorGamma0]
  change ((1 + w * γ 0 0 * c : ℤ) : ZMod 64) ^ 8 = 1
  push_cast
  apply check2
  linear_combination ((γ 0 0 : ℤ) : ZMod 64) * hwc

theorem cusp_stabilizer_le (γ : SL(2, ℤ)) :
    stabilizer GR (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) ≤ HR.subgroupOf GR := by
  let D := cuspDatumGamma0 64 γ
  change stabilizer GR D.cusp ≤ HR.subgroupOf GR
  rw [← D.zpowers_generator, Subgroup.zpowers_le]
  change ((D.generator : GR) : PSL(2, ℝ)) ∈ HR
  rw [cuspDatumGamma0_generator]
  exact Subgroup.mem_map_of_mem _ (cuspGenerator_mem γ)

theorem cuspFiber_card (C : GR.CuspOrbit) :
    Nat.card {D : HR.CuspOrbit // Subgroup.cuspOrbitMap cover_le D = C} = 2 := by
  obtain ⟨γ, rfl⟩ := (Gamma0 64).cuspOrbitOfSL2Z_surjective C
  let x : OnePoint ℝ := sl2zToPSL2R γ • ∞
  let K := HR.subgroupOf GR
  have e := Subgroup.cuspOrbitFiberEquivBoundaryOrbitFiber cover_le
    ((Gamma0 64).cuspOrbitOfSL2Z γ)
  have eqBoundary : ((Gamma0 64).cuspOrbitOfSL2Z γ : GR.BoundaryOrbit) = Quotient.mk'' x :=
    (Gamma0 64).cuspOrbitOfSL2Z_val γ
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

/-- **`X_Δ(64)` has genus five.** -/
theorem genus_H : Analytic.genus H = 5 := by
  have heq := H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [ellipticTwo, ellipticThree, H_withCenter, H_index] at heq
  change 12 * Analytic.genus H + 3 * 0 + 4 * 0 +
    6 * Nat.card HR.CuspOrbit = 12 + 192 at heq
  rw [cusps] at heq
  omega

/-! ### The function field and the Hurwitz bound -/

open TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

abbrev X64 := Analytic.Curve H

noncomputable instance : CompactSpace X64 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X64 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(64)`. -/
abbrev K64 := MeromorphicFunction X64

theorem k64_genus : TauCeti.genus ℂ K64 = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X64)).trans genus_H)

theorem k64_isFunctionField : IsFunctionField ℂ K64 := MeromorphicFunction.isFunctionField

instance finiteFieldAut : Finite (K64 ≃ₐ[ℂ] K64) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k64_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X64) (Y := X64)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K64 ≃ₐ[ℂ] K64) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X64) (Y := X64))

/-- **Hurwitz**: `#Aut(X_Δ(64)) ≤ 84 (5 - 1) = 336`. -/
theorem card_aut_le : Nat.card (Analytic.Aut H) ≤ 336 := by
  rw [card_aut_eq_card_fieldAut]
  have h := card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero
    (F := K64) k64_isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k64_genus]; decide)
  simpa only [k64_genus] using h

/-- The `192` modular automorphisms (Table 1) form a subgroup, so `192 ∣ #Aut`. -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 192 := by
  have h := table1_modularAutomorphisms (31 : Fin 42)
  exact h

theorem dvd_card_aut : 192 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

/-- **`#Aut(X_Δ(64)) = 192`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 192 := by
  have hle := card_aut_le
  have hge : 192 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

end Paper60.L64

namespace Paper60

/-- **Table 1, row 31**: `X_Δ(64)` with `Δ = ⟨−1, 25, 63⟩` has genus `5` and exactly `192`
automorphisms, all of them modular. -/
theorem table1_row31_genus_full_aut :
    let r := NormalizerLean.Table1.entries (31 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 5 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 192 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) //
      Analytic.IsModular u} = 192 := L64.modular_card
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 192 := L64.card_aut
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L64.finiteAut
  refine ⟨L64.genus_H, heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60

#print axioms Paper60.L64.genus_H
#print axioms Paper60.L64.card_aut
#print axioms Paper60.table1_row31_genus_full_aut
