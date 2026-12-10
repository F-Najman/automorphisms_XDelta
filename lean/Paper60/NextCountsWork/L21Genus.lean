import Paper60.Exceptional37Work.Cover
import Paper60.Level63FiniteAutomorphisms
import Paper60.Level63LiftComparison
import NormalizerDelta.Table1

/-! # `X_Δ(21)`, `Δ = ⟨-1, 8, 13⟩ = {±1, ±8}`: genus three and a finite automorphism group

`Γ_Δ(21)` has index `3 · 32 = 96`.  It has no elliptic points: an elliptic element of order two
or three has trace `0` or `-1`, and for `g ∈ Γ₀(21)` with `d = g₁₁ ∈ Δ` we have `d² = 1` and
`(t - d) d = 1` modulo `21`, which is impossible for `t ∈ {0, -1}`.  Every cusp stabilizer of
`Γ₀(21)` lies in `Γ_Δ(21)` (`21` is squarefree), so each of the four cusps of `X₀(21)` has three
preimages.  Hence `12 g + 6 · 12 = 12 + 96`, `g = 3`. -/

namespace Paper60.L21

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint UpperHalfPlane

/-- The subgroup of Table 1, row 0. -/
abbrev D21 : Subgroup (ZMod 21)ˣ := (NormalizerLean.Table1.entries 0).subgroup

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 21 D21

theorem D21_index : D21.index = 3 := (NormalizerLean.Table1.indices 0).1

theorem neg_one_mem_D21 : (-1 : (ZMod 21)ˣ) ∈ D21 := by
  apply (show Subgroup.zpowers (-1 : (ZMod 21)ˣ) ≤ D21 from
    le_trans le_sup_left (le_trans le_sup_left le_sup_left))
  exact Subgroup.mem_zpowers _

/-- Every element of `Δ` squares to one. -/
theorem sq_of_mem_D21 {u : (ZMod 21)ˣ} (hu : u ∈ D21) : u ^ 2 = 1 := by
  have hle : (NormalizerLean.Table1.entries 0).subgroup ≤
      (powMonoidHom 2 : (ZMod (NormalizerLean.Table1.entries 0).level)ˣ →* _).ker := by
    change NormalizerLean.Table1.delta _ _ _ ≤ _
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
      exact (Subgroup.zpowers_le).mpr (by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]; decide +kernel)
  exact hle hu

theorem trace_conj (γ X : SL(2, ℤ)) :
    (γ * X * γ⁻¹) 0 0 + (γ * X * γ⁻¹) 1 1 = X 0 0 + X 1 1 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  simp only [coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination (X 0 0 + X 1 1) * hdet

/-- An element of `Γ_Δ(21)` with trace `t` satisfies `d² = 1`, `(t - d) d = 1` mod `21`. -/
theorem residues_of_mem {g : SL(2, ℤ)} (hg : g ∈ H) :
    ((g 1 1 : ℤ) : ZMod 21) ^ 2 = 1 ∧
      (((g 0 0 + g 1 1 : ℤ) : ZMod 21) - ((g 1 1 : ℤ) : ZMod 21)) * ((g 1 1 : ℤ) : ZMod 21) = 1 := by
  obtain ⟨hg0, u, hu, he⟩ := mem_gammaDelta_iff.mp hg
  have h1 : (((g 1 0 : ℤ) : ZMod 21)) = 0 := CongruenceSubgroup.Gamma0_mem.mp hg0
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 21) hdetZ
  push_cast at hdet ⊢
  rw [h1, mul_zero, sub_zero] at hdet
  refine ⟨?_, by rw [add_sub_cancel_right]; exact hdet⟩
  have := congrArg (fun v : (ZMod 21)ˣ => (v : ZMod 21)) (sq_of_mem_D21 hu)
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
  have check : ∀ d : ZMod 21, d ^ 2 = 1 → (0 - d) * d = 1 → False := by decide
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
  have check : ∀ d : ZMod 21, d ^ 2 = 1 → (-1 - d) * d = 1 → False := by decide
  exact check _ h1 h2

theorem subgroupOf_eq : H.subgroupOf (Gamma0 21) = D21.comap (gamma0UnitMap 21) :=
  Level37.gammaDelta_subgroupOf 21 D21

theorem relIndex_H : H.relIndex (Gamma0 21) = 3 := by
  rw [Subgroup.relIndex, subgroupOf_eq,
    Subgroup.index_comap_of_surjective _ (show Function.Surjective (gamma0UnitMap 21) from
      Gamma0Map_toHomUnits_surjective (N := 21)),
    D21_index]

theorem gamma0_index : (Gamma0 21).index = 32 := by
  rw [show (21 : ℕ) = 3 * 7 by decide, Gamma0_index_mul_of_coprime (by decide),
    Gamma0_prime_index 3 (by decide), Gamma0_prime_index 7 (by decide)]

theorem H_le : H ≤ Gamma0 21 := gammaDelta_le_gamma0 21 D21

theorem H_index : H.index = 96 := by
  rw [← Subgroup.relIndex_mul_index H_le, relIndex_H, gamma0_index]

theorem H_withCenter : H.withCenter = H :=
  Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    ((neg_one_mem_gammaDelta_iff 21 D21).mpr neg_one_mem_D21))

theorem gamma0_cusps : Nat.card ((Gamma0 21).map sl2zToPSL2R).CuspOrbit = 4 := by
  rw [card_cuspOrbit_Gamma0]
  decide

noncomputable abbrev HR : Subgroup PSL(2, ℝ) := H.map sl2zToPSL2R
abbrev GR : Subgroup PSL(2, ℝ) := (Gamma0 21).map sl2zToPSL2R

theorem cover_le : HR ≤ GR := Subgroup.map_mono H_le

theorem projectiveRelIndex : HR.relIndex GR = 3 := by
  have hh := H.relIndex_map_sl2zToPSL2R
  rw [H_withCenter, H_index] at hh
  have hg := (Gamma0 21).relIndex_map_sl2zToPSL2R
  rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
    (CongruenceSubgroup.neg_one_mem_Gamma0 (N := 21))), gamma0_index] at hg
  have hm := Subgroup.relIndex_mul_relIndex HR GR psl2zToPSL2R.range
    cover_le (Gamma0 21).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [hg, hh] at hm
  omega

instance : HR.IsFiniteRelIndex GR := ⟨by rw [projectiveRelIndex]; decide⟩

instance : (HR.subgroupOf GR).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer cover_le).mpr (Level37.map_le_normalizer 21 D21)

theorem cuspGenerator_mem (γ : SL(2, ℤ)) : (cuspGeneratorGamma0 21 γ : SL(2, ℤ)) ∈ H := by
  let g := cuspGeneratorGamma0 21 γ
  let u := gamma0UnitMap 21 g
  apply mem_gammaDelta_iff.mpr
  refine ⟨g.property, u, ?_, rfl⟩
  let w : ℤ := cuspWidthGamma0 21 γ
  let c : ℤ := γ 1 0
  have hd : (21 : ℤ) ∣ w * c ^ 2 := natCast_dvd_cuspWidthGamma0_mul_sq 21 γ
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 21).mpr hd
  push_cast at he
  have check : ∀ a b : ZMod 21, a * b ^ 2 = 0 → a * b = 0 := by decide
  have hwc := check _ _ he
  have hu1 : u = 1 := by
    apply Units.ext
    change Gamma0Map 21 g = 1
    rw [Gamma0Map_cuspGeneratorGamma0]
    change ((1 + w * γ 0 0 * c : ℤ) : ZMod 21) = 1
    push_cast
    rw [mul_right_comm, hwc, zero_mul, add_zero]
  rw [hu1]
  exact one_mem _

theorem cusp_stabilizer_le (γ : SL(2, ℤ)) :
    stabilizer GR (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) ≤ HR.subgroupOf GR := by
  let D := cuspDatumGamma0 21 γ
  change stabilizer GR D.cusp ≤ HR.subgroupOf GR
  rw [← D.zpowers_generator, Subgroup.zpowers_le]
  change ((D.generator : GR) : PSL(2, ℝ)) ∈ HR
  rw [cuspDatumGamma0_generator]
  exact Subgroup.mem_map_of_mem _ (cuspGenerator_mem γ)

theorem cuspFiber_card (C : GR.CuspOrbit) :
    Nat.card {D : HR.CuspOrbit // Subgroup.cuspOrbitMap cover_le D = C} = 3 := by
  obtain ⟨γ, rfl⟩ := (Gamma0 21).cuspOrbitOfSL2Z_surjective C
  let x : OnePoint ℝ := sl2zToPSL2R γ • ∞
  let K := HR.subgroupOf GR
  have e := Subgroup.cuspOrbitFiberEquivBoundaryOrbitFiber cover_le
    ((Gamma0 21).cuspOrbitOfSL2Z γ)
  have eqBoundary : ((Gamma0 21).cuspOrbitOfSL2Z γ : GR.BoundaryOrbit) = Quotient.mk'' x :=
    (Gamma0 21).cuspOrbitOfSL2Z_val γ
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

theorem cusps : Nat.card HR.CuspOrbit = 12 := by
  classical
  let _ := Fintype.ofFinite GR.CuspOrbit
  let _ (C : GR.CuspOrbit) := Subgroup.finite_fiber_cuspOrbitMap cover_le C
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Subgroup.cuspOrbitMap cover_le)),
    Nat.card_sigma]
  simp_rw [cuspFiber_card]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    gamma0_cusps]

/-- **`X_Δ(21)` has genus three.** -/
theorem genus_H : Analytic.genus H = 3 := by
  have heq := H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [ellipticTwo, ellipticThree, H_withCenter, H_index] at heq
  change 12 * Analytic.genus H + 3 * 0 + 4 * 0 +
    6 * Nat.card HR.CuspOrbit = 12 + 96 at heq
  rw [cusps] at heq
  omega

/-! ### The function field -/

open TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

abbrev X21 := Analytic.Curve H

noncomputable instance : CompactSpace X21 :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X21 :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X_Δ(21)`. -/
abbrev K21 := MeromorphicFunction X21

theorem k21_genus : TauCeti.genus ℂ K21 = 3 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X21)).trans genus_H)

theorem k21_isFunctionField : IsFunctionField ℂ K21 := MeromorphicFunction.isFunctionField

instance finiteAut : Finite (Analytic.Aut H) := by
  have : Finite (K21 ≃ₐ[ℂ] K21) := finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k21_genus]; decide)
  exact Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X21) (Y := X21)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (K21 ≃ₐ[ℂ] K21) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X21) (Y := X21))

end Paper60.L21

#print axioms Paper60.L21.genus_H
#print axioms Paper60.L21.k21_genus
#print axioms Paper60.L21.card_aut_eq_card_fieldAut
