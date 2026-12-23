import MFInclusion
import Theorems.Thm_ModularCurve_exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff
import Theorems.Thm_ModularCurve_IsDiamondPullbackModL_apply_eq_one_iff_gamma0Units_mem

/-! The deck group of the forgetful inclusion of geometric Fourier fields. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Forget.Deck

open ModularCurve Paper60.Arithmetic Paper60.OggPort Paper60.Descent
open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (exists_gamma0_diag gamma0Units_eq_of_entry gamma0Units_mem_of_mem mem_GammaH_of_gamma0Units_mem)
open scoped MatrixGroups

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "L" n:max d:max => ↥(xHFunctionFieldBar n d)

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}

/-- The action of the larger level subgroup by diamonds on the smaller level field. -/
def action (N : ℕ) [NeZero N] (Δ Δ' : Subgroup (ZMod N)ˣ) :
    Δ' →* (L N Δ ≃ₐ[Qbar] L N Δ) :=
  (arithmeticDiamond N Δ).comp Δ'.subtype

/-- The subgroup of automorphisms given by diamond operators from the larger level subgroup. -/
def group (N : ℕ) [NeZero N] (Δ Δ' : Subgroup (ZMod N)ˣ) :
    Subgroup (L N Δ ≃ₐ[Qbar] L N Δ) :=
  (action N Δ Δ').range

theorem mem_group (Δ' : Subgroup (ZMod N)ˣ) (a : L N Δ ≃ₐ[Qbar] L N Δ) :
    a ∈ group N Δ Δ' ↔ ∃ d ∈ Δ', diamondAutHBar N Δ d = a := by
  change (∃ d : Δ', diamondAutHBar N Δ d = a) ↔ _
  exact ⟨fun ⟨d,hd⟩ => ⟨d,d.property,hd⟩, fun ⟨d,h,hd⟩ => ⟨⟨d,h⟩,hd⟩⟩

/-- The fixed field of these diamond operators is the image of the Fourier pullback. -/
theorem fixedField_eq (h : Δ ≤ Δ') :
    IntermediateField.fixedField (group N Δ Δ') = (fourierForget N h).fieldRange := by
  obtain ⟨ρ, hρ, hfix⟩ :=
    exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff Qbar N
      (Nat.cast_ne_zero.mpr (NeZero.ne N))
  ext x
  rw [IntermediateField.mem_fixedField_iff]
  constructor
  · intro hx
    have hc : (inclBar N Δ x : LaurentSeries Qbar) ∈
        qExpFunctionFieldC Qbar (CohCarrier.GammaH N Δ') := by
      apply (hfix Δ' (inclBar N Δ x)).mpr
      intro γ hγ
      rw [rho_inclBar N Δ ρ hρ]
      congr 1
      apply hx
      exact (mem_group Δ' _).mpr ⟨_, gamma0Units_mem_of_mem N γ hγ, rfl⟩
    rw [← xHFunctionFieldBar_eq] at hc
    exact ⟨⟨x.val, hc⟩, rfl⟩
  · rintro ⟨x, rfl⟩ a ha
    obtain ⟨d, hd, rfl⟩ := (mem_group Δ' a).mp ha
    change diamondAutHBar N Δ d (fourierForget N h x) = fourierForget N h x
    rw [← forget_diamond h, diamondAutHBar_eq_one_of_mem N Δ' hd, AlgEquiv.one_apply]

private theorem fixingSubgroup_fixedField_of_finite {K F : Type*} [Field K] [Field F]
    [Algebra K F] (H : Subgroup (F ≃ₐ[K] F)) [Finite H] :
    (IntermediateField.fixedField H).fixingSubgroup = H := by
  let E := IntermediateField.fixedField H
  let e : H ≃ E.fixingSubgroup :=
    (FixedPoints.toAlgHomEquiv H F).trans
      ((algEquivEquivAlgHom E F).toEquiv.symm.trans E.fixingSubgroupEquiv.toEquiv.symm)
  have he (σ : H) : (e σ).val = σ.val := by
    ext x
    rfl
  ext σ
  constructor
  · intro hσ
    obtain ⟨τ,hτ⟩ := e.surjective ⟨σ,hσ⟩
    have heq : τ.val = σ := (he τ).symm.trans (congrArg Subtype.val hτ)
    rw [← heq]
    exact τ.property
  · intro hσ
    exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup H E).mp le_rfl hσ

instance group_finite : Finite (group N Δ Δ') :=
  Finite.of_surjective (fun d : Δ' => ⟨action N Δ Δ' d, ⟨d,rfl⟩⟩)
    (fun ⟨_,⟨d,rfl⟩⟩ => ⟨d,rfl⟩)

theorem fixingSubgroup_eq (h : Δ ≤ Δ') :
    (fourierForget N h).fieldRange.fixingSubgroup = group N Δ Δ' := by
  rw [← fixedField_eq h, fixingSubgroup_fixedField_of_finite]

private theorem diamond_bot_eq_one_iff (d : (ZMod N)ˣ) :
    diamondAutHBar N ⊥ d = 1 ↔ d ∈ Subgroup.zpowers (-1 : (ZMod N)ˣ) := by
  obtain ⟨ρ, hρ, -⟩ :=
    exists_isDiamondPullbackModL_bot_forall_coe_mem_gammaH_iff Qbar N
      (Nat.cast_ne_zero.mpr (NeZero.ne N))
  obtain ⟨γ, -, hγ⟩ := exists_gamma0_diag N d⁻¹
  rw [inv_inv] at hγ
  have hd := gamma0Units_eq_of_entry N γ d hγ
  have hinc : Function.Surjective (inclBar N (⊥ : Subgroup (ZMod N)ˣ)) := by
    intro x
    have hx : x.val ∈ xHFunctionFieldBar N ⊥ := by
      rw [xHFunctionFieldBar_eq]
      exact x.property
    exact ⟨⟨x.val, hx⟩, rfl⟩
  have he : diamondAutHBar N ⊥ d = 1 ↔ ρ γ = 1 := by
    simp only [DFunLike.ext_iff, AlgEquiv.one_apply]
    have hc (x : L N ⊥) := rho_inclBar N ⊥ ρ hρ γ x
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := hinc y
      rw [hc, hd, h]
    · intro h x
      have hh := hc x
      rw [h, hd] at hh
      exact (inclBar N ⊥).injective hh.symm
  rw [he, hρ.apply_eq_one_iff_gamma0Units_mem, hd, bot_sup_eq]

/-- At a signed level the diamond homomorphism has kernel precisely the level subgroup. -/
theorem diamond_eq_one_iff (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (d : (ZMod N)ˣ) :
    diamondAutHBar N Δ d = 1 ↔ d ∈ Δ := by
  refine ⟨fun hd => ?_, diamondAutHBar_eq_one_of_mem N Δ⟩
  have hf : diamondAutHBar N ⊥ d ∈ (fourierForget N (Δ := ⊥) (Δ' := Δ) bot_le).fieldRange.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x,rfl⟩
    change diamondAutHBar N ⊥ d (fourierForget N bot_le x) = fourierForget N bot_le x
    rw [← forget_diamond bot_le, hd, AlgEquiv.one_apply]
  rw [fixingSubgroup_eq bot_le] at hf
  obtain ⟨u,hu,he⟩ := (mem_group Δ _).mp hf
  have hdu : arithmeticDiamond N ⊥ (d * u⁻¹) = 1 := by
    rw [map_mul, map_inv]
    change diamondAutHBar N ⊥ d * (diamondAutHBar N ⊥ u)⁻¹ = 1
    rw [he, mul_inv_cancel]
  have hmem := (diamond_bot_eq_one_iff (d * u⁻¹)).mp hdu
  have hm := Δ.mul_mem ((Subgroup.zpowers_le.mpr hs) hmem) hu
  rwa [inv_mul_cancel_right] at hm

theorem ker_action (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    (action N Δ Δ').ker = Δ.subgroupOf Δ' := by
  ext d
  rw [MonoidHom.mem_ker]
  exact diamond_eq_one_iff hs d

/-- The deck group is isomorphic via the diamond action to the quotient of the level subgroups. -/
def quotientEquiv (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    (Δ' ⧸ Δ.subgroupOf Δ') ≃* group N Δ Δ' :=
  (QuotientGroup.quotientMulEquivOfEq (ker_action (Δ' := Δ') hs).symm).trans
    (QuotientGroup.quotientKerEquivRange (action N Δ Δ'))

theorem quotientEquiv_mk (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (d : Δ') :
    (quotientEquiv hs (QuotientGroup.mk d)).val = diamondAutHBar N Δ d := rfl

theorem card_group (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    Nat.card (group N Δ Δ') = Δ.relIndex Δ' :=
  (Nat.card_congr (quotientEquiv hs).symm.toEquiv).trans (Subgroup.index_eq_card _).symm

#print axioms fixedField_eq
#print axioms fixingSubgroup_eq
#print axioms quotientEquiv_mk
#print axioms card_group

end
end Paper60.Forget.Deck
