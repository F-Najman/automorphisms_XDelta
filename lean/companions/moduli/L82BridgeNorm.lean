import L82Bridge

/-! # Bridge through the deck NORM (Worker 2)

Lemma 8.2(a) needs `Hom(J^H, A) = 0`. The proof of `Factor.noMaps_of_central` only uses that
every geometric endomorphism `v` of `J_Δ(N)` commutes with the deck norm
`Images.norm N Δ Δ' = ∑_{a ∈ H} move a⁻¹` (its third hypothesis). Worker 1's bridge asks for more,
namely that `v` commutes with every deck automorphism, which follows from `PowerSeparates` for
generators. When `H` is not an elementary abelian 2-group this can fail: at level 40,
`Δ = ⟨−1, 39, 21⟩`, `H ≅ ℤ/4`, `PowerSeparates 40 Δ ⟨7⟩` is false for every `σ` (see `REPORT.md`).
So here we separate only the norm.

Choice of predicate: `NormPowerSeparates` is stated with the norm operator itself,
`extendedAction Δ 2 ℚ₂ (Images.norm N Δ Δ')`, so that the geometric step is the same faithfulness
argument as `commute_move_of_powerSeparates` (with `Images.norm_algebraic` in place of
`move_algebraic`). The involution `δ = 2N/|H| − 1` is used only at the Tate level (in
`L82Level40Norm`), where the index-two separation lemmas apply to it. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Lemma82

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.OggPort Paper60.OggPort.TateRealization
open Paper60.CMComparison Paper60.SectionThree Paper60.Forget Paper60.Descent
open scoped TensorProduct

local notation "Qb" => AlgebraicClosure ℚ
local notation "Gal" => (Qb ≃ₐ[ℚ] Qb)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "EndJ" => AddMonoid.End (JH N Δ)

/-- A single Galois element `σ` such that every `ℚ₂`-linear endomorphism of `V₂(J_Δ(N))`
commuting with a positive power of `Frob(σ)` commutes with the deck norm for `Δ ≤ Δ'`. -/
def NormPowerSeparates (N : ℕ) [NeZero N] (Δ Δ' : Subgroup (ZMod N)ˣ) : Prop :=
  ∃ σ : Qb ≃ₐ[ℚ] Qb,
    ∀ (u : Module.End ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH N Δ))) (n : ℕ), 0 < n →
      Commute (frob N Δ 2 σ ^ n) u →
        Commute (extendedAction Δ 2 ℚ_[2] (Images.norm N Δ Δ')) u

/-- Every geometric endomorphism commutes with the deck norm. -/
theorem commute_norm_of_normPowerSeparates (I : PicModel (B Δ)) {Δ' : Subgroup (ZMod N)ˣ}
    (hsep : NormPowerSeparates N Δ Δ') {v : EndJ} (hv : I.fourier.Algebraic v) :
    Commute v (Images.norm N Δ Δ') := by
  obtain ⟨σ, hσ⟩ := hsep
  obtain ⟨D, hD, hcomm⟩ := open_action I v hv
  obtain ⟨n, hn, hmem⟩ := exists_pow_mem_of_isOpen D hD σ
  let F := Module.End.baseChangeHom ℤ_[2] ℚ_[2] (TateModule 2 (JH N Δ))
  have hT : Commute (tateAction Δ 2 v) (JH.tateGaloisRep N Δ 2 (σ ^ n)) :=
    tate_commute_of_equivariant 2 v _ (hcomm ⟨σ ^ n, hmem⟩)
  have hF : Commute (frob N Δ 2 σ ^ n) (extendedAction Δ 2 ℚ_[2] v) := by
    have h := (hT.map F).symm
    rw [map_pow, map_pow] at h
    exact h
  have hop : Commute (extendedAction Δ 2 ℚ_[2] (Images.norm N Δ Δ'))
      (extendedAction Δ 2 ℚ_[2] v) := hσ _ n hn hF
  have hm := Images.norm_algebraic I Δ'
  have hfree : Module.Free ℤ_[2] (TateModule 2 (JH N Δ)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N 2 Δ).2
  apply I.fourier.tate_faithful 2 (hv.mul hm) (hm.mul hv)
  apply LinearMap.baseChangeHom_injective ℤ_[2] (TateModule 2 (JH N Δ)) ℚ_[2]
  change extendedAction Δ 2 ℚ_[2] (v * _) = extendedAction Δ 2 ℚ_[2] (_ * v)
  rw [map_mul, map_mul]
  exact hop.symm.eq

/-- **Lemma 8.2(a) from commutation with the deck norm.** -/
theorem crossVanishes_of_norm_central {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve N Δ κ) (Δ' : Subgroup (ZMod N)ˣ)
    (hcen : ∀ I : PicModel (B Δ), ∀ v : EndJ, I.fourier.Algebraic v →
      Commute v (Images.norm N Δ Δ')) :
    CrossVanishes R Δ' := by
  obtain ⟨I, hI, ⟨C⟩, ⟨D⟩⟩ := exists_factors R Δ'
  refine ⟨I, hI, C, D, ?_⟩
  have hm : ((Nat.card (Deck.group N Δ Δ') : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  refine C.noMaps_of_central D _ hm ?_ ?_ ?_
  · intro x
    rw [complement_apply, natCast_zsmul]
    abel
  · intro x
    rw [complement_apply, map_sub, map_nsmul, norm_norm, sub_self]
  · intro v hv x
    exact DFunLike.congr_fun (hcen I v hv).eq x

/-- **Bridge (norm form).** -/
theorem crossVanishes_of_normPowerSeparates {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve N Δ κ) {Δ' : Subgroup (ZMod N)ˣ} (hsep : NormPowerSeparates N Δ Δ') :
    CrossVanishes R Δ' :=
  crossVanishes_of_norm_central R Δ' fun I _ hv => commute_norm_of_normPowerSeparates I hsep hv

end Paper60.Lemma82

#print axioms Paper60.Lemma82.commute_norm_of_normPowerSeparates
#print axioms Paper60.Lemma82.crossVanishes_of_norm_central
#print axioms Paper60.Lemma82.crossVanishes_of_normPowerSeparates
