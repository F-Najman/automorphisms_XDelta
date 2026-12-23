import Paper60.SectionSeven.Genus
import Paper60.CharacterHeckeWork.CMNext.Result
import Paper60.CharacterHeckeWork.CMUniformFour.Result
import Paper60.IndependentWork.HeckeInclusion.Result
import Paper60.NormalizerOrder
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! The numerical CM condition of Proposition 4.1 on weight-two cusp spaces. -/

namespace Paper60.SectionSeven

open CongruenceSubgroup CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups BigOperators

/-- At squarefree level above 200, the CM cusp space of the trivial character
vanishes and the compact analytic curve `X₀(N)` satisfies the CM inequality. -/
theorem cm_inequality_gamma0_of_squarefree (N : ℕ) [NeZero N] (hN : 200 < N)
    (hs : Squarefree N) :
    2 * Module.finrank ℂ (cmSubspace N 1) + 1 < Analytic.genus (Gamma0 N) := by
  rw [CharacterHeckeWork.CMNext.finrank_cmSubspace_eq_zero_of_squarefree N hs]
  have hg := two_le_genus_gamma0_of_gt_200 N hN
  omega

/-- At every level above 200 outside the Proposition 6.9 list, the CM inequality
for `X₀(N)` follows from the named Hecke-character count. -/
theorem cm_inequality_gamma0_of_ribetHeckeCount (hR : RibetHeckeCount)
    (N : ℕ) [NeZero N] (hN : 200 < N) (hex : N ∉ Levels.exactLevels) :
    2 * Module.finrank ℂ (cmSubspace N 1) + 1 < Analytic.genus (Gamma0 N) :=
  CharacterHeckeWork.CMUniformFour.trivial_bound hR N hN hex

/-- Characters of the level unit group that are trivial on the intermediate subgroup. -/
noncomputable abbrev deltaCharacters {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :=
  (CommGroup.subgroupOrderIsoSubgroupMonoidHom (ZMod N)ˣ ℂ Δ).ofDual

private noncomputable def cmImageDelta (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    Submodule ℂ (S1 N) :=
  ⨆ χ : deltaCharacters Δ, cmSubspace N χ.val

/-- The CM part of the actual weight-two cusp space of `Γ_Δ(N)`. Its image in the
`Γ₁(N)` cusp space is the sum of the CM spaces with nebentypus trivial on `Δ`. -/
noncomputable def cmSubspaceDelta (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    Submodule ℂ (SDelta N Δ) :=
  (cmImageDelta N Δ).comap (resH (gamma1_le_gammaDelta N Δ))

private theorem cmImageDelta_le_range (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    cmImageDelta N Δ ≤ LinearMap.range (resH (gamma1_le_gammaDelta N Δ)) := by
  apply iSup_le
  intro χ f hf
  apply (mem_range_resH_iff (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) f).mpr
  intro b hb
  obtain ⟨_, u, hu, he⟩ := mem_gammaDelta_iff.mp hb
  have hunit : gamma0UnitMap N b = u := Units.ext he.symm
  have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  change diamondOpCusp 2 (gamma0UnitMap N b) f = f
  rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 χ.val _
    (cmSubspace_le_actualSpace χ.val hf), hunit, hχ u hu]
  simp

private theorem finrank_cmSubspaceDelta_eq_image (N : ℕ) [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) :
    Module.finrank ℂ (cmSubspaceDelta N Δ) = Module.finrank ℂ (cmImageDelta N Δ) := by
  let r := resH (gamma1_le_gammaDelta N Δ)
  have heq : (cmSubspaceDelta N Δ).map r = cmImageDelta N Δ := by
    ext f
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hf
      obtain ⟨x, rfl⟩ := cmImageDelta_le_range N Δ hf
      exact ⟨x, hf, rfl⟩
  rw [(Submodule.equivMapOfInjective r (resH_injective (gamma1_le_gammaDelta N Δ))
    (cmSubspaceDelta N Δ)).finrank_eq, heq]

private theorem finrank_cmSubspaceDelta_le_sum (N : ℕ) [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) [Fintype (deltaCharacters Δ)] :
    Module.finrank ℂ (cmSubspaceDelta N Δ) ≤
      ∑ χ : deltaCharacters Δ, Module.finrank ℂ (cmSubspace N χ.val) := by
  rw [finrank_cmSubspaceDelta_eq_image, cmImageDelta, Submodule.iSup_eq_range_dfinsupp_lsum]
  exact (LinearMap.finrank_range_le _).trans
    (Module.finrank_directSum ℂ (fun χ : deltaCharacters Δ => ↥(cmSubspace N χ.val))).le

/-- For the full diamond quotient, the CM dimension is the trivial-character CM dimension. -/
theorem finrank_cmSubspaceDelta_top (N : ℕ) [NeZero N] :
    Module.finrank ℂ (cmSubspaceDelta N ⊤) = Module.finrank ℂ (cmSubspace N 1) := by
  have heq : cmImageDelta N ⊤ = cmSubspace N 1 := by
    unfold cmImageDelta
    refine le_antisymm (iSup_le fun χ => ?_) ?_
    · have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ ⊤ χ.val).mp χ.property
      rw [show χ.val = 1 from MonoidHom.ext fun d => hχ d (Subgroup.mem_top d)]
    · let χ : deltaCharacters (⊤ : Subgroup (ZMod N)ˣ) := 1
      exact le_iSup_of_le χ le_rfl
  rw [finrank_cmSubspaceDelta_eq_image, heq]

/-- The Riemann–Hurwitz lower bound with the actual degree `[Γ₀(N) : Γ_Δ(N)]`. -/
theorem genus_gammaDelta_ge_index (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) (hg : 1 ≤ Analytic.genus (Gamma0 N)) :
    Δ.index * (Analytic.genus (Gamma0 N) - 1) + 1 ≤ Analytic.genus (gammaDelta N Δ) := by
  let H := gammaDelta N Δ
  let K := Gamma0 N
  have hle : Analytic.projectiveGroup H ≤ Analytic.projectiveGroup K :=
    Subgroup.map_mono (gammaDelta_le_gamma0 N Δ)
  have hH : Subgroup.center SL(2, ℤ) ≤ H :=
    center_le_iff_neg_one_mem.mpr ((neg_one_mem_gammaDelta_iff N Δ).mpr hneg)
  have hK : Subgroup.center SL(2, ℤ) ≤ K :=
    hH.trans (gammaDelta_le_gamma0 N Δ)
  have hrel : (Analytic.projectiveGroup H).relIndex (Analytic.projectiveGroup K) = Δ.index := by
    change (H.map sl2zToPSL2R).relIndex (K.map sl2zToPSL2R) = _
    rw [Subgroup.relIndex_map_map, sl2zToPSL2R_ker, sup_eq_left.mpr hH, sup_eq_left.mpr hK]
    change (gammaDelta N Δ).relIndex (Gamma0 N) = _
    rw [gammaDelta_eq_normalizerLean, NormalizerLean.relindex_GammaDelta']
  have : (Analytic.projectiveGroup H).IsFiniteRelIndex (Analytic.projectiveGroup K) :=
    ⟨by rw [hrel]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hr := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    hle K.isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus H : ℤ) - 2 =
    ((Analytic.projectiveGroup H).relIndex (Analytic.projectiveGroup K) : ℤ) *
      (2 * (Analytic.genus K : ℤ) - 2) +
      (RiemannSurface.ramificationDegree (Subgroup.compactifiedQuotientMap hle) : ℤ) at hr
  rw [hrel] at hr
  have hr0 : (0 : ℤ) ≤ RiemannSurface.ramificationDegree (Subgroup.compactifiedQuotientMap hle) :=
    Nat.cast_nonneg _
  have hi : ((Δ.index * (Analytic.genus K - 1) + 1 : ℕ) : ℤ) ≤ (Analytic.genus H : ℤ) := by
    push_cast [Nat.cast_sub (show 1 ≤ Analytic.genus K from hg)]
    nlinarith
  exact_mod_cast hi

/-- The numerical deduction of Lemma 6.6 on the actual intermediate CM cusp space. -/
theorem cm_inequality_gammaDelta_of_character_bounds (N : ℕ) [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) (hneg : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hchars : ∀ χ : deltaCharacters Δ,
      2 * Module.finrank ℂ (cmSubspace N χ.val) + 1 < Analytic.genus (Gamma0 N)) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  classical
  let _ : Fintype (deltaCharacters Δ) := Fintype.ofFinite _
  have hcard : Fintype.card (deltaCharacters Δ) = Δ.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index]
    exact CommGroup.card_subgroupOrderIsoSubgroupMonoidHom ℂ Δ
  have hgen : 2 ≤ Analytic.genus (Gamma0 N) := by
    have hc := hchars 1
    omega
  have hsum : 2 * (∑ χ : deltaCharacters Δ, Module.finrank ℂ (cmSubspace N χ.val)) ≤
      Δ.index * (Analytic.genus (Gamma0 N) - 2) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _ : deltaCharacters Δ, (Analytic.genus (Gamma0 N) - 2) := by
        refine Finset.sum_le_sum fun χ _ => ?_
        have hc := hchars χ
        omega
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_id]
  have hidx : 0 < Δ.index := Subgroup.index_pos
  have hlt : Δ.index * (Analytic.genus (Gamma0 N) - 2) <
      Δ.index * (Analytic.genus (Gamma0 N) - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hidx
  have hfin := Nat.mul_le_mul_left 2 (finrank_cmSubspaceDelta_le_sum N Δ)
  have hbound := genus_gammaDelta_ge_index N Δ hneg (by omega)
  omega

/-- At every level above 200 outside the Proposition 6.9 list the numerical CM
condition holds on each signed intermediate cusp space, given the Hecke-character count. -/
theorem cm_inequality_gammaDelta_of_ribetHeckeCount (hR : RibetHeckeCount)
    (N : ℕ) [NeZero N] (hN : 200 < N) (hex : N ∉ Levels.exactLevels)
    (Δ : Subgroup (ZMod N)ˣ) (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  apply cm_inequality_gammaDelta_of_character_bounds N Δ hneg
  intro χ
  have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  have hc := CharacterHeckeWork.EpsLocalId.cm_genus_bound_of_even
    FullScanWork.Global69Bound.result hR N hN hex χ.val (hχ _ hneg)
  exact_mod_cast hc

end Paper60.SectionSeven
