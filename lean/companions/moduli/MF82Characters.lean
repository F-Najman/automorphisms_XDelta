import MF82Factors
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! The deck complement selects precisely the diamond characters nontrivial
on the larger level subgroup. -/

set_option autoImplicit false

namespace Paper60.Forget.Images

open AlgebraicCurve ModularCurve Paper60.OggPort Paper60.CMComparison
open scoped TensorProduct

noncomputable section

section CharacterDecomposition

variable {A k W : Type} [CommGroup A] [Finite A] [Field k] [CharZero k]
  [AddCommGroup W] [Module k W]

omit [CharZero k] in
private theorem sum_char_eq_zero_of_apply_ne_one {D : Type*} [Group D] [Fintype D]
    (χ : D →* kˣ) (a : D) (ha : χ a ≠ 1) :
    ∑ d : D, (χ d : k) = 0 := by
  apply eq_zero_of_mul_eq_self_left (Units.val_eq_one.not.mpr ha)
  rw [Finset.mul_sum]
  calc
    ∑ d : D, (χ a : k) * (χ d : k) = ∑ d : D, (χ (a * d) : k) := by
      simp only [map_mul, Units.val_mul]
    _ = ∑ d : D, (χ d : k) := Equiv.sum_comp (Equiv.mulLeft a) (fun d => (χ d : k))

private def characterSum [Fintype A] (T : A →* Module.End k W)
    (χ : A →* kˣ) (w : W) : W :=
  ∑ a : A, (χ a⁻¹ : k) • T a w

omit [Finite A] [CharZero k] in
private theorem characterSum_eigen [Fintype A] (T : A →* Module.End k W)
    (χ : A →* kˣ) (w : W) (d : A) :
    T d (characterSum T χ w) = (χ d : k) • characterSum T χ w := by
  unfold characterSum
  rw [map_sum, Finset.smul_sum]
  calc
    ∑ a : A, T d ((χ a⁻¹ : k) • T a w) =
        ∑ a : A, (χ d : k) • ((χ (d * a)⁻¹ : k) • T (d * a) w) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul, map_mul T, mul_apply_eq_comp, ← mul_smul,
        mul_inv_rev, map_mul χ, Units.val_mul, mul_left_comm,
        ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
    _ = ∑ a : A, (χ d : k) • ((χ a⁻¹ : k) • T a w) :=
      Equiv.sum_comp (Equiv.mulLeft d) (fun a => (χ d : k) • ((χ a⁻¹ : k) • T a w))

/-- Characters span every representation of a finite abelian group over a
characteristic-zero field with enough roots of unity. -/
theorem span_character_eigenvectors_eq_top
    [HasEnoughRootsOfUnity k (Monoid.exponent A)] (T : A →* Module.End k W) :
    Submodule.span k {w : W | ∃ χ : A →* kˣ, ∀ a, T a w = (χ a : k) • w} = ⊤ := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let D := A →* kˣ
  have : Finite D := Finite.of_equiv A
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A k).some.toEquiv.symm
  let : Fintype D := Fintype.ofFinite D
  let S : Submodule k W := Submodule.span k
    {w : W | ∃ χ : A →* kˣ, ∀ a, T a w = (χ a : k) • w}
  have hsum (a : A) : ∑ χ : D, (χ a⁻¹ : k) = if a = 1 then (Fintype.card D : k) else 0 := by
    split_ifs with ha
    · simp [ha]
    · obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A k
        (a := a⁻¹) (by simpa using ha)
      exact sum_char_eq_zero_of_apply_ne_one (MonoidHom.eval a⁻¹) χ hχ
  change S = ⊤
  refine top_unique (fun w _ => ?_)
  have hm : (∑ χ : D, characterSum T χ w) ∈ S := by
    apply Submodule.sum_mem
    intro χ _
    exact Submodule.subset_span ⟨χ, characterSum_eigen T χ w⟩
  have htotal : ∑ χ : D, characterSum T χ w = (Fintype.card D : k) • w := by
    unfold characterSum
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hsum, ite_smul, zero_smul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_one, one_apply_eq_self]
  rw [htotal] at hm
  have hc : (Fintype.card D : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmem := S.smul_mem (Fintype.card D : k)⁻¹ hm
  simpa only [inv_smul_smul₀ hc] using hmem

end CharacterDecomposition

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℤ_[p] K]

local notation "U" => (ZMod N)ˣ
local notation "B" => xHFunctionFieldBar N Δ
local notation "G" => B ≃ₐ[Qbar] B
local notation "V" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "E" => extendedAction Δ p K
local notation "H" => Deck.group N Δ Δ'
local notation "ν" => norm N Δ Δ'
local notation "C" => complement N Δ Δ'

omit [NeZero N] in
private def autTate : G →* Module.End K (V) :=
  (Module.End.baseChangeHom ℤ_[p] K (TateModule p (JH N Δ)) :
      Module.End ℤ_[p] (TateModule p (JH N Δ)) →* Module.End K (V)).comp
    (TateModule.rep p (JH N Δ) G)

local notation "ρ" => autTate (Δ := Δ) p K

omit [NeZero N] in
private theorem action_move_inv (a : G) : E (SectionThree.move a⁻¹) = ρ a := by
  rw [extendedAction_apply]
  change (JH.tateEnd N Δ p (SectionThree.move a⁻¹)).baseChange K =
    (TateModule.rep p (JH N Δ) G a).baseChange K
  congr 1

private theorem diamondTate_eq (d : U) :
    intermediateDiamondTate N Δ p K d = ρ (arithmeticDiamond N Δ d) := rfl

private theorem action_norm_apply (v : V) :
    let := Fintype.ofFinite H
    E ν v = ∑ a : H, ρ a.val v := by
  let : Fintype H := Fintype.ofFinite _
  unfold norm
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a _ => DFunLike.congr_fun (action_move_inv p K a.val) v

private theorem action_norm_comp (g : H) (v : V) : E ν (ρ g.val v) = E ν v := by
  let : Fintype H := Fintype.ofFinite _
  rw [action_norm_apply, action_norm_apply]
  calc
    ∑ a : H, ρ a.val (ρ g.val v) = ∑ a : H, ρ (a * g).val v := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
    _ = ∑ a : H, ρ a.val v := Equiv.sum_comp (Equiv.mulRight g) (fun a : H => ρ a.val v)

private theorem complement_apply (v : V) :
    E C v = (Nat.card H : K) • v - E ν v := by
  rw [complement, map_sub, map_nsmul, map_one, LinearMap.sub_apply,
    ← Nat.cast_smul_eq_nsmul K, LinearMap.smul_apply, one_apply_eq_self]

/-- On a simultaneous diamond eigenvector the complement kills a character
trivial on the larger level and scales a nontrivial character by the deck order. -/
theorem complement_on_diamond_eigenvector (χ : U →* Kˣ) (v : V)
    (hχ : ∀ d : U, intermediateDiamondTate N Δ p K d v = (χ d : K) • v) :
    ((∀ d ∈ Δ', χ d = 1) → E C v = 0) ∧
      ((∃ d ∈ Δ', χ d ≠ 1) → E C v = (Nat.card H : K) • v) := by
  let : Fintype H := Fintype.ofFinite _
  refine ⟨fun htriv => ?_, fun ⟨d, hd, hn⟩ => ?_⟩
  · have hs (a : H) : ρ a.val v = v := by
      obtain ⟨d, hd, he⟩ := (Deck.mem_group Δ' a.val).mp a.property
      rw [← he]
      change ρ (arithmeticDiamond N Δ d) v = v
      rw [← diamondTate_eq p K, hχ, htriv d hd, Units.val_one, one_smul]
    rw [complement_apply, action_norm_apply]
    simp only [hs, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul, sub_self]
  · let g : H := ⟨arithmeticDiamond N Δ d, (Deck.mem_group Δ' _).mpr ⟨d, hd, rfl⟩⟩
    have he := action_norm_comp p K g v
    change E ν (ρ (arithmeticDiamond N Δ d) v) = E ν v at he
    rw [← diamondTate_eq p K, hχ, map_smul] at he
    have hn' : (χ d : K) - 1 ≠ 0 := sub_ne_zero.mpr (Units.val_eq_one.not.mpr hn)
    have hz : ((χ d : K) - 1) • E ν v = 0 := by
      calc
        ((χ d : K) - 1) • E ν v = (χ d : K) • E ν v - (1 : K) • E ν v := sub_smul (χ d : K) (1 : K) (E ν v)
        _ = 0 := by rw [one_smul, he, sub_self]
    have hν : E ν v = 0 := by
      simpa only [smul_zero, inv_smul_smul₀ hn'] using
        congrArg (fun w : V => ((χ d : K) - 1)⁻¹ • w) hz
    rw [complement_apply, hν, sub_zero]

/-- The coefficient-extended geometric complement is spanned by the diamond
eigenvectors whose characters are nontrivial on the larger level subgroup. -/
theorem complement_range_eq_span_nontrivial_diamond_eigenvectors [IsAlgClosed K] [CharZero K] :
    LinearMap.range (E C) =
      Submodule.span K {v : V | ∃ χ : U →* Kˣ,
        (∀ d : U, intermediateDiamondTate N Δ p K d v = (χ d : K) • v) ∧
        ∃ d ∈ Δ', χ d ≠ 1} := by
  classical
  let D := (ρ).comp (arithmeticDiamond N Δ)
  let S := Submodule.span K {v : V | ∃ χ : U →* Kˣ,
    (∀ d : U, intermediateDiamondTate N Δ p K d v = (χ d : K) • v) ∧ ∃ d ∈ Δ', χ d ≠ 1}
  change LinearMap.range (E C) = S
  apply le_antisymm
  · rw [LinearMap.range_le_iff_comap]
    apply top_unique
    rw [← span_character_eigenvectors_eq_top D]
    apply Submodule.span_le.mpr
    rintro v ⟨χ, hχ⟩
    have hχ' (d : U) : intermediateDiamondTate N Δ p K d v = (χ d : K) • v := by
      rw [diamondTate_eq]
      exact hχ d
    obtain ⟨htriv, hnontriv⟩ := complement_on_diamond_eigenvector p K χ v hχ'
    change E C v ∈ S
    by_cases h : ∀ d ∈ Δ', χ d = 1
    · rw [htriv h]
      exact S.zero_mem
    · push Not at h
      rw [hnontriv h]
      exact S.smul_mem _ (Submodule.subset_span ⟨χ, hχ', h⟩)
  · apply Submodule.span_le.mpr
    rintro v ⟨χ, hχ, hn⟩
    have h := (complement_on_diamond_eigenvector p K χ v hχ).2 hn
    have hc : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
    refine ⟨(Nat.card H : K)⁻¹ • v, ?_⟩
    rw [map_smul, h, inv_smul_smul₀ hc]

#print axioms span_character_eigenvectors_eq_top
#print axioms complement_on_diamond_eigenvector
#print axioms complement_range_eq_span_nontrivial_diamond_eigenvectors

end

end Paper60.Forget.Images
