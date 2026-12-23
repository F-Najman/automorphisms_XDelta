import Paper60.OpusBases.Forms40
import Paper60.OpusBases.Branch
import Paper60.OpusBases.Lift
import Paper60.OpusBases.Octic40
import Paper60.X0Batch.Genera
import Paper60.X0Batch.Modular
import Paper60.NextCountsWork.L21Genus
import Paper60.Exceptional37Work.BaseModelDegree

/-! # X₀(40) has exactly sixteen automorphisms, all modular

On the compact analytic curve `X₀(40) = X_⊤(40)` put `s = f/b` and `Y = f·W/b⁴` with the forms of
`Forms40` (`f = b + c`, `W = f·Dg − g·Df`, `g = b`). Both are ratios of forms of equal weight by
powers of the nonvanishing eta quotient `b`. The weight-sixteen identity gives
`Y² = P(s)` with `P = X⁸ + 8X⁶ − 2X⁴ + 8X² + 1` (`model_relation`); `P` is palindromic, so this is
the octic of `model40.py` in the coordinate `1/x`. The function `s` has a pole at `∞` (`f = q + …`,
`b = q² + …`), so it is transcendental. The octic splits into distinct linear factors modulo `29`;
lifting the roots (`Lift`) shows that `P` has eight distinct complex roots and that at most
`stabCount = 8` Möbius maps permute them (`Octic40.count`). The genus of `ℂ(s, Y)` is three, as is
the genus of the function field of `X₀(40)`, so Riemann–Hurwitz gives `ℂ(s, Y) = ℂ(X₀(40))`
(`adjoin_eq_top_of_genus`). `Branch.card_algEquiv_le` bounds the automorphisms by `2 · 8 = 16`.
The sixteen modular automorphisms (`X0Batch.modular40`) exhaust them (`X0_40_full_aut`). -/

namespace Paper60.OpusBases.Level40

open TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient UpperHalfPlane Polynomial
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open Paper60.IndependentWork.QuadraticMobius (Model)
open scoped IntermediateField Manifold MatrixGroups ModularForm UpperHalfPlane

noncomputable section

abbrev X40 := Analytic.Curve H40

noncomputable instance : CompactSpace X40 :=
  H40.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X40 :=
  H40.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The meromorphic function field of `X₀(40)`. -/
abbrev K40 := MeromorphicFunction X40

theorem k40_genus : TauCeti.genus ℂ K40 = 3 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X40)).trans X0Batch.genus40)

/-! ### Ratios of forms on the curve -/

private theorem weakRatioMF {k : ℤ} (f g : ModularForm G40 k) (hg : ∀ τ, g τ ≠ 0) :
    IsWeakForm H40 0 ((f : ℍ → ℂ) / (g : ℍ → ℂ)) := by
  have hsl (s : SL(2, ℤ)) : ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] s =
      ((f : ℍ → ℂ) ∣[k] s) / ((g : ℍ → ℂ) ∣[k] s) := by
    simpa only [sub_self] using _root_.ModularForm.div_slash_SL2 k k s (f : ℍ → ℂ) (g : ℍ → ℂ)
  have hins : ∀ s ∈ H40,
      ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] s = (f : ℍ → ℂ) / (g : ℍ → ℂ) := by
    intro s hs
    rw [hsl, (ModularFormClass.isWeakForm (Γ := H40) f).slash_eq _ hs,
      (ModularFormClass.isWeakForm (Γ := H40) g).slash_eq _ hs]
  refine TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨(ModularFormClass.holo f).div (ModularFormClass.holo g) hg, hins, ?_⟩
  intro s
  refine ⟨H40.strictLevel, H40.strictLevel_pos, TauCeti.periodic_slash_comp_ofComplex hins s, ?_⟩
  rw [hsl]
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := H40) f s).meromorphicAt
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := H40) g s).meromorphicAt

/-- The descended ratio `f / g` on `X₀(40)`. -/
def ratioMF {k : ℤ} (f g : ModularForm G40 k) (hg : ∀ τ, g τ ≠ 0) : K40 :=
  (Analytic.exists_meromorphicFunction_of_weakForm (weakRatioMF f g hg)).choose

abbrev pt (τ : ℍ) : X40 := ofQuotient (Quotient.mk _ τ)

theorem ratioMF_apply {k : ℤ} (f g : ModularForm G40 k) (hg : ∀ τ, g τ ≠ 0) (τ : ℍ) :
    ratioMF f g hg (pt τ) = ((f τ / g τ : ℂ) : OnePoint ℂ) :=
  (Analytic.exists_meromorphicFunction_of_weakForm (weakRatioMF f g hg)).choose_spec τ

theorem ext_onInterior {F G : K40} (he : ∀ τ : ℍ, F (pt τ) = G (pt τ)) : F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

theorem alg_apply (c : ℂ) (z : X40) : algebraMap ℂ K40 c z = (c : OnePoint ℂ) :=
  congrFun (MeromorphicFunction.coe_algebraMap c) z

/-! ### The coordinates -/

theorem gF_ne_zero (τ : ℍ) : gF τ ≠ 0 := cusp_ne_zero 1 τ

def gF4 : ModularForm G40 8 := (gF.mul gF).mul (gF.mul gF)
def fW : ModularForm G40 8 := fF.mul WF

theorem gF4_apply (τ : ℍ) : gF4 τ = gF τ ^ 4 := by
  change (gF τ * gF τ) * (gF τ * gF τ) = _
  ring

theorem gF4_ne_zero (τ : ℍ) : gF4 τ ≠ 0 := by
  rw [gF4_apply]
  exact pow_ne_zero _ (gF_ne_zero τ)

/-- `s = f / b`. -/
def sX : K40 := ratioMF fF gF gF_ne_zero
/-- `Y = f W / b⁴`. -/
def sY : K40 := ratioMF fW gF4 gF4_ne_zero

theorem sX_apply (τ : ℍ) : sX (pt τ) = ((fF τ / gF τ : ℂ) : OnePoint ℂ) := ratioMF_apply _ _ _ τ

theorem sY_apply (τ : ℍ) : sY (pt τ) = ((fF τ * WF τ / gF τ ^ 4 : ℂ) : OnePoint ℂ) := by
  rw [sY, ratioMF_apply, gF4_apply]
  rfl

/-- The octic `X⁸ + 8X⁶ − 2X⁴ + 8X² + 1` over `ℤ`. -/
def octZ : ℤ[X] := X ^ 8 + C 8 * X ^ 6 - C 2 * X ^ 4 + C 8 * X ^ 2 + 1

/-- The octic over `ℂ`. -/
def octC : ℂ[X] := octZ.map (Int.castRingHom ℂ)

theorem octZ_monic : octZ.Monic := by
  unfold octZ
  monicity!

theorem octZ_natDegree : octZ.natDegree = 8 := by
  unfold octZ
  compute_degree!

theorem aeval_octC {L : Type*} [CommRing L] [Algebra ℂ L] (z : L) :
    aeval z octC = z ^ 8 + algebraMap ℂ L 8 * z ^ 6 - algebraMap ℂ L 2 * z ^ 4 +
      algebraMap ℂ L 8 * z ^ 2 + 1 := by
  simp [octC, octZ, map_ofNat]

/-- **The model on the actual curve:** `Y² = P(s)`. -/
theorem model_relation : sY ^ 2 = aeval sX octC := by
  rw [aeval_octC]
  apply ext_onInterior
  intro τ
  have hb := gF_ne_zero τ
  have hr := relation_values τ
  have hs := sX_apply τ
  have hy := sY_apply τ
  have h1 : (1 : K40) = algebraMap ℂ K40 1 := (map_one _).symm
  rw [h1]
  rw [MeromorphicFunction.pow_apply_of_eq_coe hy 2,
    MeromorphicFunction.add_apply_of_eq_coe (MeromorphicFunction.add_apply_of_eq_coe
      (MeromorphicFunction.sub_apply_of_eq_coe (MeromorphicFunction.add_apply_of_eq_coe
        (MeromorphicFunction.pow_apply_of_eq_coe hs 8)
        (MeromorphicFunction.mul_apply_of_eq_coe (alg_apply _ _)
          (MeromorphicFunction.pow_apply_of_eq_coe hs 6)))
        (MeromorphicFunction.mul_apply_of_eq_coe (alg_apply _ _)
          (MeromorphicFunction.pow_apply_of_eq_coe hs 4)))
      (MeromorphicFunction.mul_apply_of_eq_coe (alg_apply _ _)
        (MeromorphicFunction.pow_apply_of_eq_coe hs 2))) (alg_apply _ _),
    OnePoint.coe_eq_coe]
  field_simp
  linear_combination hr

/-- `s` is not constant: `f = q + …` while `b = q² + …`. -/
theorem sX_nonconst : sX ∉ Set.range (algebraMap ℂ K40) := by
  rintro ⟨κ, hκ⟩
  have hfun : ⇑fF = ⇑(κ • gF) := by
    funext τ
    have h : algebraMap ℂ K40 κ (pt τ) = sX (pt τ) := by rw [hκ]
    rw [alg_apply, sX_apply, OnePoint.coe_eq_coe] at h
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h, div_mul_cancel₀ _ (gF_ne_zero τ)]
  have h1 : L21.Q1 ⇑fF 1 = L21.Q1 ⇑(κ • gF) 1 := by rw [hfun]
  rw [Q1_smul', tab_f 1 (by norm_num), tab_g 1 (by norm_num)] at h1
  have hl := leading_check
  rw [hl.2.2.2.2.1, hl.2.1] at h1
  norm_num at h1

theorem sX_transcendental : Transcendental ℂ sX :=
  X13ModelWork.SexticExtension.transcendental_of_notMem_range sX_nonconst

/-! ### Generation by genus -/

/-- **In a genus-three function field over `ℂ`, a squarefree octic model generates.** -/
theorem adjoin_eq_top_of_genus {F : Type*} [Field F] [Algebra ℂ F] (hF : IsFunctionField ℂ F)
    (hex : IsIntegrallyClosedIn ℂ F) (hg : genus ℂ F = 3) {p : ℂ[X]} (hp : Squarefree p)
    (hdeg : p.natDegree = 8) {x y : F} (hx : Transcendental ℂ x)
    (hy : y ^ 2 = aeval x p) : ℂ⟮x, y⟯ = ⊤ := by
  set L : IntermediateField ℂ F := ℂ⟮x, y⟯ with hL
  have hxL : x ∈ L := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin ℂ _ (by simp)
  let x' : L := ⟨x, hxL⟩
  let y' : L := ⟨y, hyL⟩
  have hx' : Transcendental ℂ x' := fun h ↦ hx (h.algHom L.val)
  have hgen' : ℂ⟮x', y'⟯ = ⊤ := by
    rw [eq_top_iff]
    intro t _
    have hmap : (ℂ⟮x', y'⟯).map L.val = L := by
      rw [IntermediateField.adjoin_map]
      change _ = ℂ⟮x, y⟯
      congr 1
      simp [Set.image_insert_eq, x', y']
    have ht : (t : F) ∈ (ℂ⟮x', y'⟯).map L.val := by rw [hmap]; exact t.2
    rw [IntermediateField.mem_map] at ht
    obtain ⟨s, hs, hst⟩ := ht
    have : s = t := Subtype.ext hst
    rwa [← this]
  have hy' : y' ^ 2 = aeval x' p := by
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, x', y']
    rw [hy]
    exact Polynomial.aeval_algHom_apply L.val x' p
  have m : Model p x' y' := ⟨hx', hy', hgen'⟩
  have hpos : 0 < p.natDegree := by omega
  have hgL : genus ℂ L = 3 := by
    rw [m.genus hp hpos, hdeg]
  have h2 := m.finrank hp hpos
  have hFL : IsFunctionField ℂ L := by
    have : FiniteDimensional ℂ⟮x'⟯ L := FiniteDimensional.of_finrank_pos (by omega)
    exact IsFunctionField.of_finiteDimensional_adjoin hx'
  have hexL : IsIntegrallyClosedIn ℂ L := isIntegrallyClosedIn_of_isAlgClosed
  have hfinx : FiniteDimensional ℂ⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have hle : ℂ⟮x⟯ ≤ L := by
    rw [hL, IntermediateField.adjoin_simple_le_iff]; exact hxL
  letI := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ⟮x⟯ L F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℂ⟮x⟯ L F
  have h := hurwitz_genus_formula (k := ℂ) (k' := ℂ) (F := L) (F' := F) hFL hF hexL hex
  rw [hgL, hg, Module.finrank_self] at h
  have hd := Divisor.degree_different_nonneg ℂ F hFL
  have hpos' : 0 < Module.finrank L F := Module.finrank_pos
  have h1 : Module.finrank L F = 1 := by
    push_cast at h
    nlinarith
  exact IntermediateField.eq_of_le_of_finrank_eq' (le_top : L ≤ ⊤) (by rw [h1]; simp)

/-! ### The bound -/

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

theorem octZ_roots_mod29 :
    ∀ s ∈ Octic40.roots, (octZ.map (Int.castRingHom (ZMod 29))).IsRoot s := by
  intro s hs
  have h := Octic40.roots_ok.2 s hs
  simp only [IsRoot, eval_map, octZ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_C, eval₂_one, eval₂_ofNat, map_ofNat]
  exact h

/-- **The function field of `X₀(40)` has at most sixteen automorphisms.** -/
theorem card_fieldAut_le : Nat.card (K40 ≃ₐ[ℂ] K40) ≤ 16 := by
  obtain ⟨R, hRnd, hRiff, hrnd, h3, hcount⟩ :=
    Lift.ncard_images_le_of_split octZ 29 octZ_monic 5 6 9 [13, 16, 20, 23, 24]
      Octic40.roots_ok.1 (by rw [octZ_natDegree]; rfl) octZ_roots_mod29
  have hcount8 : (OpusFour.Mobius.images R).ncard ≤ 8 := hcount.trans Octic40.count.le
  have hdegC : octC.natDegree = 8 := by
    rw [octC, octZ_monic.natDegree_map, octZ_natDegree]
  have hne : octC ≠ 0 := (octZ_monic.map (Int.castRingHom ℂ)).ne_zero
  have hsq : Squarefree octC :=
    ((nodup_roots_iff_of_splits hne (IsAlgClosed.splits octC)).mp hrnd).squarefree
  have hgen := adjoin_eq_top_of_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed k40_genus hsq hdegC sX_transcendental model_relation
  have m : Model octC sX sY := ⟨sX_transcendental, model_relation, hgen⟩
  have h := Branch.card_algEquiv_le m hsq (by omega) (by rw [hdegC]; decide) R hRnd hRiff h3
  omega

theorem finite_aut : Finite (Analytic.Aut H40) := by
  have : Finite (K40 ≃ₐ[ℂ] K40) := finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k40_genus]; decide)
  exact Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X40) (Y := X40)).injective

theorem card_aut_le : Nat.card (Analytic.Aut H40) ≤ 16 := by
  rw [Nat.card_congr (MeromorphicComparison.comapEquiv (X := X40) (Y := X40))]
  exact card_fieldAut_le

/-- **`X₀(40)` has genus three and exactly sixteen automorphisms, all modular.** -/
theorem X0_40_full_aut : X0Batch.Full 40 3 16 := by
  let : Finite (Analytic.Aut (gammaDelta 40 ⊤)) := finite_aut
  have hmod := X0Batch.modular40
  have hle := card_aut_le
  have hall : ∀ a : Analytic.Aut (gammaDelta 40 ⊤), Analytic.IsModular a := by
    intro a
    by_contra ha
    have h := Finite.card_subtype_lt (p := Analytic.IsModular) ha
    rw [hmod] at h
    exact (not_lt_of_ge hle) h
  refine ⟨X0Batch.genus40, le_antisymm hle ?_, hall⟩
  rw [← hmod]
  exact Finite.card_subtype_le _

/-- The base-modularity hypothesis of the Table 1 row 15 companion theorem. -/
theorem X0_40_all_modular (a : Analytic.Aut (gammaDelta 40 ⊤)) : Analytic.IsModular a :=
  X0_40_full_aut.2.2 a

end

end Paper60.OpusBases.Level40

#print axioms Paper60.OpusBases.Level40.model_relation
#print axioms Paper60.OpusBases.Level40.adjoin_eq_top_of_genus
#print axioms Paper60.OpusBases.Level40.card_fieldAut_le
#print axioms Paper60.OpusBases.Level40.X0_40_full_aut
#print axioms Paper60.OpusBases.Level40.X0_40_all_modular
