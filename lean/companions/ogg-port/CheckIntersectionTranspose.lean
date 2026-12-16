import CheckAnalyticFrobenius

/-! # The transpose of the analytic Hecke correspondence

The source automorphism given by γ diag(ℓ, 1) exchanges the two projections
up to a diamond. The lower-right entry of γ is ℓ. Its action cancels the
inverse diamond in the analytic-to-arithmetic Picard comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Paper60.OggPort
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup NormalizerLean
open Paper60.Hecke Paper60.GonalityBridge Subgroup Subgroup.CompactifiedQuotient
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface Paper60.OggHecke
open scoped Manifold MatrixGroups Pointwise UpperHalfPlane ContDiff
noncomputable section

private theorem swap_normalizes {G : Type*} [Group G] {H : Subgroup G} {γ d : G}
    (hγ : γ ∈ Subgroup.normalizer H) (hδ : d * γ * d ∈ H) :
    γ * d ∈ Subgroup.normalizer (H ⊓ (ConjAct.toConjAct d)⁻¹ • H : Subgroup G) := by
  have hn := Subgroup.mem_normalizer_iff.mp (H.le_normalizer hδ)
  have hg := Subgroup.mem_normalizer_iff.mp hγ
  rw [Subgroup.mem_normalizer_iff]
  intro x
  simp only [Subgroup.mem_inf, Subgroup.mem_inv_pointwise_smul_iff,
    ConjAct.toConjAct_smul_eq_mulAut_conj, MulAut.conj_apply]
  rw [show γ * d * x * (γ * d)⁻¹ = γ * (d * x * d⁻¹) * γ⁻¹ by group,
    show d * (γ * (d * x * d⁻¹) * γ⁻¹) * d⁻¹ =
      d * γ * d * x * (d * γ * d)⁻¹ by group,
    ← hg, ← hn, and_comm]

section Source
variable (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (Δ : Subgroup (ZMod N)ˣ)
local notation "Γbase" => gammaDelta N Δ
local notation "GΔ" => Analytic.projectiveGroup Γbase
local notation "XΔ" => Analytic.Curve Γbase
local notation "S" => sourceGroup N ℓ Δ
local notation "GS" => Analytic.projectiveGroup S
local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : (S).FiniteIndex := by unfold sourceGroup; infer_instance
local instance : CompactSpace (Analytic.Curve S) :=
  (S).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Picard action with the projection used for pullback and the projection
used for pushforward exchanged. -/
abbrev transposePicardAction (hg : ¬ ℓ ∣ N) :=
  analyticCorrespondencePicZero (secondProjection N ℓ Δ hg) (firstProjection N ℓ Δ)

omit [NeZero N] in
private theorem exists_swap_matrix (hg : ¬ ℓ ∣ N) :
    ∃ γ : Gamma0 N, gamma0UnitMap N γ = primeDiamond hg ∧
      diagonalScale ℓ * sl2zToPSL2R γ * diagonalScale ℓ ∈ GΔ := by
  have hc : IsCoprime (ℓ : ℤ) (N : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg)
  obtain ⟨a, k, hk⟩ := hc
  have hγ : a * (ℓ : ℤ) - (-k) * (N : ℤ) = 1 := by linear_combination hk
  have hδ : (ℓ * a : ℤ) * 1 - (-k) * (N : ℤ) = 1 := by linear_combination hk
  let γ := mkSL a (-k) N ℓ hγ
  let δ := mkSL (ℓ * a) (-k) N 1 hδ
  refine ⟨⟨γ, CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr (dvd_refl _)⟩, ?_, ?_⟩
  · apply Units.ext
    change ((ℓ : ℤ) : ZMod N) = (ℓ : ZMod N)
    simp
  · have hδ' : δ ∈ Γbase := mem_gammaDelta_iff.mpr
      ⟨CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr (dvd_refl _), 1, Δ.one_mem, by
        change ((1 : (ZMod N)ˣ) : ZMod N) = ((1 : ℤ) : ZMod N)
        simp⟩
    refine Subgroup.mem_map.mpr ⟨δ, hδ', ?_⟩
    have hp := (Fact.out : ℓ.Prime).pos
    have hs : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne'
    have hmat : Dm ℓ * ofZ γ * Dm ℓ = ofZ δ := by
      apply Subtype.ext
      unfold γ δ
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        coe_Dm hp, coe_ofZ_mkSL, coe_ofZ_mkSL]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp <;> rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    let π := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
    change π (ofZ δ) = π (Dm ℓ) * π (ofZ γ) * π (Dm ℓ)
    rw [← map_mul, ← map_mul, hmat]

omit [NeZero N] in
/-- On the compactified source the projections are exchanged by an
automorphism up to the diamond with lower-right label ℓ. -/
theorem heckeSource_swap (hg : ¬ ℓ ∣ N) :
    ∃ (γ : Gamma0 N) (w : Analytic.Aut S), gamma0UnitMap N γ = primeDiamond hg ∧
      (∀ z, secondProjection N ℓ Δ hg (w z) = firstProjection N ℓ Δ z) ∧
      (∀ z, firstProjection N ℓ Δ (w z) = analyticDiamond N Δ γ (secondProjection N ℓ Δ hg z)) := by
  obtain ⟨γ, hγ, hδ⟩ := exists_swap_matrix N ℓ Δ hg
  have hn : sl2zToPSL2R γ ∈ Subgroup.normalizer GΔ := by
    have hn' : ((Γbase).subgroupOf (Gamma0 N)).Normal := by
      rw [← gammaH_eq_gammaDelta]
      exact CohCarrier.GammaH_normal_in_Gamma0 N Δ
    have hl := (Subgroup.normal_subgroupOf_iff_le_normalizer (gammaDelta_le_gamma0 N Δ)).mp hn'
    exact Subgroup.le_normalizer_map sl2zToPSL2R
      (Subgroup.mem_map_of_mem sl2zToPSL2R (hl γ.property))
  have hw : sl2zToPSL2R γ * diagonalScale ℓ ∈ Subgroup.normalizer GS := by
    rw [projective_source_eq_intersection N ℓ Δ (Fact.out : ℓ.Prime).pos
      ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hg)]
    exact swap_normalizes hn hδ
  let w := Analytic.normalizerAut (H := S) ⟨_, hw⟩
  let a := firstProjection N ℓ Δ
  let b := secondProjection N ℓ Δ hg
  let u := analyticDiamond N Δ γ
  refine ⟨γ, w, hγ, ?_, ?_⟩
  · suffices b ∘ w = a from congrFun this
    apply (b.holomorphic.continuous.comp w.continuous).ext_on dense_range_ofQuotient
      a.holomorphic.continuous
    rintro _ ⟨q, rfl⟩
    induction q using Quotient.inductionOn' with
    | h z =>
      change ofQuotient (Γ := GΔ) (Quotient.mk''
        (diagonalScale ℓ • ((sl2zToPSL2R γ * diagonalScale ℓ) • z))) =
          ofQuotient (Quotient.mk'' z)
      rw [← mul_smul, ← mul_assoc]
      exact congrArg ofQuotient (Quotient.sound ⟨⟨_, hδ⟩, rfl⟩)
  · suffices a ∘ w = u ∘ b from congrFun this
    apply (a.holomorphic.continuous.comp w.continuous).ext_on dense_range_ofQuotient
      (u.continuous.comp b.holomorphic.continuous)
    rintro _ ⟨q, rfl⟩
    induction q using Quotient.inductionOn' with
    | h z =>
      change ofQuotient (Γ := GΔ) (Quotient.mk'' ((sl2zToPSL2R γ * diagonalScale ℓ) • z)) =
        ofQuotient (Quotient.mk'' (sl2zToPSL2R γ • (diagonalScale ℓ • z)))
      rw [mul_smul]

#print axioms heckeSource_swap

section General

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- A swap of projections on the source exchanges the weighted divisor
correspondences. This identity includes ramified fibres. -/
theorem swap_divisor (a b : FiniteHolomorphicMap Y X)
    (w : Y ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (u : X → X)
    (hb : ∀ z, b (w z) = a z) (ha : ∀ z, a (w z) = u (b z)) (E : WeilDivisor X) :
    WeilDivisor.pushforward a (divisorPullback b E) =
      WeilDivisor.pushforward u (WeilDivisor.pushforward b (divisorPullback a E)) := by
  let f : FiniteHolomorphicMap Y Y :=
    FiniteHolomorphicMap.ofMDifferentiable (w.mdifferentiable (by simp)) (by
      obtain ⟨x, y, hxy⟩ := a.nonconstant
      exact ⟨x, y, fun h => hxy (congrArg a (w.injective h))⟩)
  have he : b.comp f = a := FiniteHolomorphicMap.ext hb
  have hp : divisorPullback b E = WeilDivisor.pushforward w (divisorPullback a E) := by
    apply WeilDivisor.ext
    intro x
    obtain ⟨z, rfl⟩ := w.surjective x
    have hm : localMultiplicity f z = 1 :=
      (localMultiplicity_eq_one_iff (.of_forall fun y => f.holomorphic y)).mpr
        ⟨Set.univ, Filter.univ_mem, w.injective.injOn⟩
    rw [← he, divisorPullback_comp, AddMonoidHom.comp_apply]
    have hcoeff : (WeilDivisor.pushforward w (divisorPullback f (divisorPullback b E))).coeff
        (w z) = (divisorPullback f (divisorPullback b E)).coeff z :=
      Finsupp.mapDomain_apply_of_injective w.injective _ _
    refine Eq.trans ?_ hcoeff.symm
    rw [coeff_divisorPullback f, hm, Nat.cast_one, one_mul]
    rfl
  rw [hp, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply (WeilDivisor.pushforward u),
    ← WeilDivisor.pushforward_comp, ← WeilDivisor.pushforward_comp,
    show (a ∘ w : Y → X) = u ∘ b from funext ha]

local notation "Sys" => MeromorphicFunction.orderSystem X
private theorem analyticCorrespondencePicZero_mk
    (a b : FiniteHolomorphicMap Y X) (D : WeilDivisor X) (hD : WeilDivisor.degree D = 0) :
    analyticCorrespondencePicZero a b (analyticPicZeroMk D hD) =
      analyticPicZeroMk (WeilDivisor.pushforward b (divisorPullback a D))
        (by rw [WeilDivisor.degree_pushforward, degree_divisorPullback, hD, mul_zero]) := by
  have ha : WeilDivisor.degree (divisorPullback a D) = 0 := by
    rw [degree_divisorPullback, hD, mul_zero]
  have h := show analyticPicZeroPullback a (analyticPicZeroMk D hD) =
      analyticPicZeroMk (divisorPullback a D) ha by
    apply Subtype.ext
    unfold analyticPicZeroPullback
    let S' := MeromorphicFunction.orderSystem Y
    let T := S'.divisorClass.comp (divisorPullback a)
    have hT (u) : T ((Sys).principalDivisor u) = 0 :=
      S'.divisorClass_eq_zero_iff.mpr (S'.mem_principalSubgroup.mpr
        ⟨_, MeromorphicFunction.principalDivisor_comap a u.toMul⟩)
    exact WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass (Sys) T hT D
  change analyticPicZeroPushforward b (analyticPicZeroPullback a (analyticPicZeroMk D hD)) = _
  rw [h]
  apply Subtype.ext
  unfold analyticPicZeroPushforward
  let S' := MeromorphicFunction.orderSystem Y
  let T := (Sys).divisorClass.comp (WeilDivisor.pushforward b)
  have hT (u) : T (S'.principalDivisor u) = 0 :=
    (Sys).divisorClass_eq_zero_iff.mpr (pushforward_principal b u)
  exact WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass S' T hT (divisorPullback a D)

private theorem analyticBiholomorphPicZero_mk_swap (u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    (E : WeilDivisor X) (hE : WeilDivisor.degree E = 0) :
    analyticBiholomorphPicZero u (analyticPicZeroMk E hE) =
      analyticPicZeroMk (WeilDivisor.pushforward u E)
        (by rwa [WeilDivisor.degree_pushforward]) := by
  apply Subtype.ext
  unfold analyticBiholomorphPicZero analyticPicZeroPushforward
  let f : FiniteHolomorphicMap X X :=
    FiniteHolomorphicMap.ofMDifferentiable (u.mdifferentiable (by simp)) (by
      obtain ⟨β, -⟩ := exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one (X := X)
      obtain ⟨x, y, hxy⟩ := β.nonconstant
      exact ⟨x, y, fun h => hxy (congrArg β (u.injective h))⟩)
  let system := MeromorphicFunction.orderSystem X
  let T := system.divisorClass.comp (WeilDivisor.pushforward f)
  change _ = T E
  exact WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass system T
    (fun u => system.divisorClass_eq_zero_iff.mpr (pushforward_principal f u)) E

theorem swap_picard (a b : FiniteHolomorphicMap Y X)
    (w : Y ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (u : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    (hb : ∀ z, b (w z) = a z) (ha : ∀ z, a (w z) = u (b z)) (C : AnalyticPicZero X) :
    analyticCorrespondencePicZero b a C =
      analyticBiholomorphPicZero u (analyticCorrespondencePicZero a b C) := by
  obtain ⟨D, hD, _, rfl⟩ := analyticPicZero_exists_disjoint C ∅
  rw [analyticCorrespondencePicZero_mk, analyticCorrespondencePicZero_mk,
    analyticBiholomorphPicZero_mk_swap]
  exact Subtype.ext (congrArg (Sys).divisorClass (swap_divisor a b w u hb ha D))

end General

#print axioms swap_picard

open AlgebraicCurve ModularCurve

local notation "ℚbar" => AlgebraicClosure ℚ

theorem analyticDiamond_on_arithmetic (γ : Gamma0 N) (d : (ZMod N)ˣ)
    (hγ : gamma0UnitMap N γ = d) (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ) (x : JH N Δ) :
    analyticBiholomorphPicZero (analyticDiamond N Δ γ) (analyticArithmeticPicard N Δ ι x₀ x) =
      analyticArithmeticPicard N Δ ι x₀ (diamondHBar N Δ d x) := by
  let e := analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀
  let c := complexFourierPicardConorm ι (xHFunctionField N Δ)
    (intermediateFourierFieldGenerators N Δ)
  obtain ⟨τ, hτ, hD, _⟩ := analyticDiamond_matches_arithmetic N Δ ι γ d hγ x₀
  apply e.injective
  change e (analyticBiholomorphPicZero (analyticDiamond N Δ γ) (e.symm (c x))) =
    e (e.symm (c (diamondHBar N Δ d x)))
  rw [e.apply_symm_apply]
  trans τ • c x
  · have h := DFunLike.congr_fun hD (e.symm (c x))
    change e (analyticBiholomorphPicZero (analyticDiamond N Δ γ) (e.symm (c x))) =
      τ • e (e.symm (c x)) at h
    simpa only [e.apply_symm_apply] using h
  · rw [diamondHBar_apply]
    exact (complexFourierPicardConorm_smul ι (xHFunctionField N Δ)
      (intermediateFourierFieldGenerators N Δ) (diamondAutHBar N Δ d) τ hτ x).symm

end Source

open AlgebraicCurve ModularCurve
local notation "ℚbar" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "XΔ" => Analytic.Curve (gammaDelta N Δ)
local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The arithmetic Hecke endomorphism with its native order of projections
acts on analytic Picard classes by the actual transpose correspondence. -/
theorem analyticHeckeTranspose_on_arithmetic (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ) (x : JH N Δ) :
    transposePicardAction N ℓ Δ hg (analyticArithmeticPicard N Δ ι x₀ x) =
      analyticArithmeticPicard N Δ ι x₀ (heckeOperatorHAlong ℚbar N Δ ℓ x) := by
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  let : CompactSpace (Analytic.Curve (sourceGroup N ℓ Δ)) :=
    (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  obtain ⟨γ, w, hγ, hb, ha⟩ := heckeSource_swap N ℓ Δ hg
  have he := swap_picard (firstProjection N ℓ Δ) (secondProjection N ℓ Δ hg) w
    (analyticDiamond N Δ γ) hb ha (analyticArithmeticPicard N Δ ι x₀ x)
  change transposePicardAction N ℓ Δ hg (analyticArithmeticPicard N Δ ι x₀ x) =
    analyticBiholomorphPicZero (analyticDiamond N Δ γ)
      (picardAction N ℓ Δ hg (analyticArithmeticPicard N Δ ι x₀ x)) at he
  rw [he, analyticHecke_on_arithmetic N Δ ℓ hg hs,
    analyticDiamond_on_arithmetic N Δ γ _ hγ]
  unfold inverseDiamondHecke
  rw [AddMonoidHom.comp_apply, ← diamondHBar_mul, mul_inv_cancel,
    diamondHBar_apply, (diamondAutHBar_mul_and_diamondAutHBar_one N Δ).2, map_one, one_smul]

#print axioms analyticDiamond_on_arithmetic
#print axioms analyticHeckeTranspose_on_arithmetic

end
end Paper60.OggPort
