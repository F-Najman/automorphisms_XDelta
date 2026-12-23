import Paper60.FullLevel.FixedPoint
import Paper60.AutomorphismLiftingWork.L36Six
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! Full-level modular curves in the remark following the normalizer formula.

For every M ≥ 7 the cusp rotation T has order M. The principal genus formula
makes the fixed-point bound equal to the index of the principal group with
the centre adjoined. Hence the integral modular action is already surjective.
-/

namespace Paper60.FullLevel

open Matrix Matrix.SpecialLinearGroup TauCeti CongruenceSubgroup
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint Manifold ContDiff

noncomputable section

variable (M : ℕ)

private theorem normalizes (g : SL(2, ℤ)) :
    sl2zToPSL2R g ∈ Subgroup.normalizer (Analytic.projectiveGroup (Gamma M) : Set PSL(2, ℝ)) := by
  apply Subgroup.le_normalizer_map (H := Gamma M) sl2zToPSL2R
  exact ⟨g, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩

/-- The left action on the compact curve, including its cusps. -/
def action : SL(2, ℤ) →* Analytic.Aut (Gamma M) where
  toFun g := Analytic.normalizerAut ⟨sl2zToPSL2R g, normalizes M g⟩
  map_one' := by
    convert L36.normalizerAut_one (Γ := Gamma M) using 2
    exact Subtype.ext (map_one sl2zToPSL2R)
  map_mul' g h := by
    rw [← L36.normalizerAut_mul]
    exact congrArg Analytic.normalizerAut (Subtype.ext (map_mul sl2zToPSL2R g h))

theorem ker_action : (action M).ker = (Gamma M).withCenter := by
  ext g
  rw [MonoidHom.mem_ker]
  change Analytic.normalizerAut ⟨sl2zToPSL2R g, normalizes M g⟩ = 1 ↔ _
  rw [← L36.normalizerAut_one, Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  change g ∈ ((Gamma M).map sl2zToPSL2R).comap sl2zToPSL2R ↔ _
  rw [Subgroup.comap_map_eq, sl2zToPSL2R_ker]
  rfl

theorem card_range : Nat.card (action M).range = (Gamma M).withCenter.index := by
  rw [← Subgroup.index_ker, ker_action]

theorem T_pow (k : ℕ) : action M ModularGroup.T ^ k = 1 ↔ M ∣ k := by
  rw [← map_pow, ← MonoidHom.mem_ker, ker_action]
  have hT : ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, (k : ℤ); 0, 1] := by
    simpa using ModularGroup.coe_T_zpow (k : ℤ)
  constructor
  · intro h
    obtain ⟨g, hg, c, hc, he⟩ := Subgroup.mem_withCenter_iff.mp h
    have hg' := (Gamma_mem.mp hg).2.1
    have h01 : (g 0 1 : ℤ) = k ∨ -(g 0 1 : ℤ) = k := by
      have hh := congrArg (fun x : SL(2, ℤ) => x 0 1) he
      rcases mem_center_iff_eq_one_or_eq_neg_one.mp hc with rfl | rfl
      · left; simpa [hT] using hh
      · right; simpa [hT] using hh
    rw [← ZMod.natCast_eq_zero_iff]
    rcases h01 with h | h <;> simpa [hg'] using congrArg (Int.cast : ℤ → ZMod M) h.symm
  · intro h
    apply (Gamma M).le_withCenter
    simp [Gamma_mem, hT, (ZMod.natCast_eq_zero_iff k M).mpr h]

theorem order_T : orderOf (action M ModularGroup.T) = M :=
  Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((T_pow M M).mpr dvd_rfl))
    ((T_pow M _).mp (pow_orderOf_eq_one _))

variable [NeZero M]

abbrev infinity : Analytic.Curve (Gamma M) :=
  Subgroup.CompactifiedQuotient.ofCusp ((Gamma M).cuspOrbitOfSL2Z 1)

theorem T_fixes_infinity : action M ModularGroup.T (infinity M) = infinity M := by
  change Subgroup.compactifiedQuotientConj (Subgroup.conjAct_pointwise_smul_eq_self
    (normalizes M ModularGroup.T)) (Subgroup.CompactifiedQuotient.ofCusp _) = _
  rw [Subgroup.compactifiedQuotientConj_ofCusp]
  unfold infinity Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  change sl2zToPSL2R ModularGroup.T • (sl2zToPSL2R 1 • (OnePoint.infty : OnePoint ℝ)) =
    sl2zToPSL2R 1 • OnePoint.infty
  simp only [map_one, one_smul]
  exact (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.T)).mpr (by simp [ModularGroup.coe_T])

abbrev X := Analytic.Curve (Gamma M)
abbrev K := MeromorphicFunction (X M)

local instance : CompactSpace (X M) :=
  (Gamma M).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : FiniteCWType (X M) :=
  (Gamma M).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : genus ℂ (K M) = Analytic.genus (Gamma M) :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    (analyticGenus_eq_genus (X := X M))


/-- The order of the integral action times the triangle deficit is 2g − 2. -/
theorem genus_formula (hM : 7 ≤ M) :
    ((Gamma M).withCenter.index : ℚ) * (1 / 6 - 1 / (M : ℚ)) =
      2 * (genus ℂ (K M) : ℚ) - 2 := by
  rw [genus_field, ← mul_card_cuspOrbit_Gamma]
  let c := Nat.card ((Gamma M).map sl2zToPSL2R).CuspOrbit
  have he : 12 * Analytic.genus (Gamma M) + 6 * c = 12 + M * c :=
    twelve_mul_genus_compactifiedQuotient_Gamma_add M (by omega)
  have he' : 12 * (Analytic.genus (Gamma M) : ℚ) + 6 * c = 12 + (M : ℚ) * c := by
    exact_mod_cast he
  change ((M * c : ℕ) : ℚ) * _ = _
  push_cast
  have h0 : (M : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination -he'

omit [NeZero M] in
private theorem deficit_pos (hM : 7 ≤ M) : (0 : ℚ) < 1 / 6 - 1 / (M : ℚ) := by
  apply sub_pos.mpr
  apply one_div_lt_one_div_of_lt (by norm_num)
  exact_mod_cast (show 6 < M from hM)

theorem genus_ge_two (hM : 7 ≤ M) : 2 ≤ Analytic.genus (Gamma M) := by
  have hi : (Gamma M).withCenter.index ≠ 0 := fun h =>
    Subgroup.FiniteIndex.index_ne_zero (H := Gamma M)
      (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le (Gamma M).le_withCenter))
  have h := mul_pos (show (0 : ℚ) < (Gamma M).withCenter.index by positivity) (deficit_pos M hM)
  rw [genus_formula M hM, genus_field] at h
  by_contra! hlt
  have : (Analytic.genus (Gamma M) : ℚ) ≤ 1 := by exact_mod_cast (show Analytic.genus (Gamma M) ≤ 1 by omega)
  linarith

theorem finite_field_aut (hM : 7 ≤ M) : Finite (K M ≃ₐ[ℂ] K M) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [genus_field]; exact genus_ge_two M hM)

theorem finite_aut (hM : 7 ≤ M) : Finite (Analytic.Aut (Gamma M)) := by
  let := finite_field_aut M hM
  exact Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X M) (Y := X M)).injective

theorem card_aut_le (hM : 7 ≤ M) :
    Nat.card (Analytic.Aut (Gamma M)) ≤ (Gamma M).withCenter.index := by
  let := finite_field_aut M hM
  have hu := fixed_point_bound (X := X M) (by rw [genus_field]; exact genus_ge_two M hM)
    (action M ModularGroup.T) (infinity M) (T_fixes_infinity M)
    (by rw [order_T]; omega)
  rw [order_T, ← genus_formula M hM] at hu
  rw [Nat.card_congr (MeromorphicComparison.comapEquiv (X := X M) (Y := X M))]
  exact_mod_cast (le_of_mul_le_mul_right hu (deficit_pos M hM))

/-- The full analytic automorphism order of X(M) is the projective index. -/
theorem card_aut (hM : 7 ≤ M) :
    Nat.card (Analytic.Aut (Gamma M)) = (Gamma M).withCenter.index := by
  let := finite_aut M hM
  refine le_antisymm (card_aut_le M hM) ?_
  rw [← card_range]
  exact Nat.card_le_card_of_injective _ (action M).range.subtype_injective

/-- Every biholomorphism of X(M) is induced by an integral matrix. -/
theorem action_surjective (hM : 7 ≤ M) : Function.Surjective (action M) := by
  let := finite_aut M hM
  exact MonoidHom.range_eq_top.mp ((action M).range.eq_top_of_card_eq
    ((card_range M).trans (card_aut M hM).symm))

theorem all_modular (hM : 7 ≤ M) (a : Analytic.Aut (Gamma M)) : Analytic.IsModular a := by
  obtain ⟨g, rfl⟩ := action_surjective M hM a
  exact ⟨⟨_, normalizes M g⟩, rfl⟩

/-- At composite levels we divide by the two signs only. -/
theorem twice_card_aut (hM : 7 ≤ M) :
    2 * Nat.card (Analytic.Aut (Gamma M)) = Nat.card SL(2, ZMod M) := by
  rw [card_aut M hM, ← mul_card_cuspOrbit_Gamma, ← mul_assoc]
  exact two_mul_mul_card_cuspOrbit_Gamma (by omega)


/-- The projective quotient used for full level is SL₂ modulo the two
signs, including when the ring has other scalar square roots of one. -/
abbrev SignedQuotient := SL(2, ZMod M) ⧸ Subgroup.zpowers (-1 : SL(2, ZMod M))

def reduction : SL(2, ℤ) →* SignedQuotient M :=
  (QuotientGroup.mk' _).comp (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)))

omit [NeZero M] in
theorem ker_reduction : (reduction M).ker = (action M).ker := by
  rw [ker_action, Subgroup.withCenter, center_eq_zpowers_neg_one]
  exact ker_mk'_comp_map_intCast_zmod

/-- The full group identification, compatible with the integral action. -/
def autEquiv (hM : 7 ≤ M) : Analytic.Aut (Gamma M) ≃* SignedQuotient M :=
  (QuotientGroup.quotientKerEquivOfSurjective (action M) (action_surjective M hM)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (ker_reduction M).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (reduction M)
        mk'_comp_map_intCast_zmod_surjective))

theorem autEquiv_action (hM : 7 ≤ M) (g : SL(2, ℤ)) :
    autEquiv M hM (action M g) = reduction M g := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (action M) (action_surjective M hM)
  change autEquiv M hM (e (QuotientGroup.mk g)) = _
  change ((QuotientGroup.quotientMulEquivOfEq (ker_reduction M).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (reduction M)
      mk'_comp_map_intCast_zmod_surjective)) (e.symm (e (QuotientGroup.mk g))) = _
  rw [e.symm_apply_apply, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

end
end Paper60.FullLevel
