import MF82Factors
import MF82Fixed

/-! Normality from the vanishing of the complementary component. -/

set_option autoImplicit false

namespace Paper60.Forget.Images

open AlgebraicCurve ModularCurve Paper60.OggHecke Paper60.CMComparison

local notation "Qbar" => AlgebraicClosure ℚ
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}

local notation "B" => xHFunctionFieldBar N Δ
local notation "G" => B ≃ₐ[Qbar] B
local notation "V" => RationalTateModule 2 (JH N Δ)
local notation "ρ" => rationalGaloisRep 2 (JH N Δ) (G)
local notation "E" => extendedAction Δ 2 ℚ_[2]
local notation "H" => Deck.group N Δ Δ'
local notation "ν" => norm N Δ Δ'
local notation "c" => complement N Δ Δ'

omit [NeZero N] in
private theorem action_move_inv (a : G) : E (SectionThree.move a⁻¹) = ρ a := by
  rw [extendedAction_apply, rationalGaloisRep_apply]
  congr 1

private theorem action_norm_apply (v : V) :
    let := Fintype.ofFinite H
    E ν v = ∑ a : H, ρ a.val v := by
  let : Fintype H := Fintype.ofFinite _
  unfold norm
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a _ => DFunLike.congr_fun (action_move_inv a.val) v

private theorem action_norm_fixed (g : H) (v : V) : ρ g.val (E ν v) = E ν v := by
  let : Fintype H := Fintype.ofFinite _
  rw [action_norm_apply, map_sum]
  calc
    ∑ a : H, ρ g.val (ρ a.val v) = ∑ a : H, ρ (g * a).val v := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
    _ = ∑ a : H, ρ a.val v := Equiv.sum_comp (Equiv.mulLeft g) (fun a : H => ρ a.val v)

private theorem action_norm_of_fixed (v : V) (hv : ∀ a ∈ H, ρ a v = v) :
    E ν v = Nat.card H • v := by
  let : Fintype H := Fintype.ofFinite _
  rw [action_norm_apply, Nat.card_eq_fintype_card]
  simp only [hv _ (Subtype.property _), Finset.sum_const, Finset.card_univ]

private theorem card_nsmul_injective : Function.Injective (fun v : V => Nat.card H • v) := by
  have hn : (Nat.card H : ℚ_[2]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  intro x y hxy
  change Nat.card H • x = Nat.card H • y at hxy
  rw [← Nat.cast_smul_eq_nsmul ℚ_[2], ← Nat.cast_smul_eq_nsmul ℚ_[2]] at hxy
  simpa only [inv_smul_smul₀ hn] using congrArg (fun z : V => (Nat.card H : ℚ_[2])⁻¹ • z) hxy

private theorem automorphism_preserves_fixedTateSubmodule
    (hv : ∀ (a : G) (x : JH N Δ), c (SectionThree.move a (ν x)) = 0)
    (a : G) (v : V) (hfix : ∀ g ∈ H, ρ g v = v) (g : G) (hg : g ∈ H) :
    ρ g (ρ a v) = ρ a v := by
  have hzero : c * SectionThree.move a⁻¹ * ν = 0 := by
    ext x
    exact hv a⁻¹ x
  have hzeroV := congrArg (fun u : AddMonoid.End (JH N Δ) => E u v) hzero
  simp only [map_mul, map_zero, action_move_inv, mul_apply_eq_comp, LinearMap.zero_apply,
    action_norm_of_fixed v hfix, map_nsmul] at hzeroV
  have hc : E c (ρ a v) = 0 :=
    card_nsmul_injective (hzeroV.trans (nsmul_zero _).symm)
  have happ : (Nat.card H • (1 : Module.End ℚ_[2] V)) (ρ a v) = Nat.card H • ρ a v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[2], LinearMap.smul_apply, one_apply_eq_self, Nat.cast_smul_eq_nsmul]
  rw [complement, map_sub, map_nsmul, map_one, LinearMap.sub_apply, happ] at hc
  have he := (sub_eq_zero.mp hc).symm
  apply card_nsmul_injective
  calc
    Nat.card H • ρ g (ρ a v) = ρ g (Nat.card H • ρ a v) := (map_nsmul _ _ _).symm
    _ = ρ g (E ν (ρ a v)) := congrArg (ρ g) he.symm
    _ = E ν (ρ a v) := action_norm_fixed ⟨g, hg⟩ (ρ a v)
    _ = Nat.card H • ρ a v := he

/-- If every automorphism maps the deck norm image into the kernel of its
complement and the fixed field has genus at least two, the deck group is normal. -/
theorem normal_of_vanish
    (hg : 2 ≤ genusFF Qbar (IntermediateField.fixedField H))
    (hv : ∀ (a : G) (x : JH N Δ), c (SectionThree.move a (ν x)) = 0) :
    (Deck.group N Δ Δ').Normal := by
  have hF : TauCeti.IsFunctionField Qbar B := (intermediateFourierFieldGenerators N Δ).1
  have hFixed : TauCeti.IsFunctionField Qbar (IntermediateField.fixedField H) := hF.fixedField H
  have : IsGalois (IntermediateField.fixedField H) B := IntermediateField.isGalois_fixedField H
  have : Algebra.IsSeparable (IntermediateField.fixedField H) B := IsGalois.to_isSeparable
  have hgen : 2 ≤ TauCeti.genus Qbar B := by
    rw [Specialization.genusFF_eq_genus hFixed] at hg
    exact hg.trans (TauCeti.genus_le_genus hFixed hF TauCeti.isIntegrallyClosedIn_of_isAlgClosed
      TauCeti.isIntegrallyClosedIn_of_isAlgClosed)
  have : Finite G := TauCeti.finite_algEquiv_of_two_le_genus hF
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed (fun _ => Nat.cast_injective.injOn) hgen
  refine ⟨fun g hgH a => Rigidity.mem_of_fixes_fixedTateSubmodule 2 hF H hg (a * g * a⁻¹) ?_⟩
  intro v hvfix
  calc
    ρ (a * g * a⁻¹) v = ρ a (ρ g (ρ a⁻¹ v)) := by
      simp only [map_mul, mul_apply_eq_comp]
    _ = ρ a (ρ a⁻¹ v) := congrArg (ρ a)
      (automorphism_preserves_fixedTateSubmodule hv a⁻¹ v hvfix g hgH)
    _ = v := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

#print axioms normal_of_vanish

end Paper60.Forget.Images
