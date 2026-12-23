import L82PowerSeparates
import MF82Cross
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Bridge: Galois separation of a diamond ⟹ Lemma 8.2(a) hypothesis

From `PowerSeparates N Δ d` (a Galois element `σ` such that every `ℚ₂`-linear
endomorphism of `V₂(J_Δ(N))` commuting with a positive power of `Frob(σ)` commutes
with `⟨d⟩`) we derive that every geometric endomorphism of the marked Jacobian
commutes with the deck automorphism `⟨d⟩`, hence with the deck norm, hence
`Paper60.Forget.CrossVanishes R Δ'`: there are no nonzero geometric group-scheme
homomorphisms from the norm factor `J^H` to the complementary factor `A`.

Route.
* `open_action` : a geometric endomorphism `v` commutes with an open subgroup
  `D ≤ Gal(Q̄/Q)`; `Gal(Q̄/Q)` is compact, so `D` has finite index and `σ ^ n ∈ D`
  for some `n > 0`.
* Hence `tateAction v` commutes with `Frob(σ)^n` on `T₂`, and with `⟨d⟩ = op (.dia d)`
  after base change to `ℚ₂` by `PowerSeparates`.
* `op (.dia d)` is (definitionally) the extended Tate action of `move ⟨d⟩⁻¹`;
  faithfulness of the Tate module on algebraic endomorphisms gives
  `v * move ⟨d⟩⁻¹ = move ⟨d⟩⁻¹ * v`.
* Commutation with the deck group gives centrality of the deck norm, and
  `Factor.noMaps_of_central` gives `NoMaps`.
-/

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
local notation "Ga" => ((B Δ) ≃ₐ[Qb] (B Δ))
local notation "EndJ" => AddMonoid.End (JH N Δ)

/-! ## Galois part -/

/-- Some positive power of any element of `Gal(Q̄/Q)` lies in a given open subgroup
(the Galois group is compact, so open subgroups have finite index). -/
theorem exists_pow_mem_of_isOpen (D : Subgroup Gal) (hD : IsOpen (D : Set Gal)) (σ : Gal) :
    ∃ n, 0 < n ∧ σ ^ n ∈ D := by
  have : Finite (Gal ⧸ D) := Subgroup.quotient_finite_of_isOpen D hD
  have hi : D.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨n, hn, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi σ
  exact ⟨n, hn, h⟩

omit [NeZero N] in
/-- Pointwise Galois equivariance gives commutation on the integral Tate module. -/
theorem tate_commute_of_equivariant (p : ℕ) [Fact p.Prime] (v : EndJ) (s : Gal)
    (hv : ∀ x : JH N Δ, v (s • x) = s • v x) :
    Commute (tateAction Δ p v) (JH.tateGaloisRep N Δ p s) := by
  change tateAction Δ p v * JH.tateGaloisRep N Δ p s = JH.tateGaloisRep N Δ p s * tateAction Δ p v
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext j
  exact hv ((x : ℕ → JH N Δ) j)

omit [NeZero N] in
/-- The diamond operator on `V₂` is the extended Tate action of the pushforward
`move ⟨d⟩⁻¹` (definitional). -/
theorem op_dia_eq_extendedAction (d : (ZMod N)ˣ) :
    op N Δ 2 (CohCarrier.Gen.dia d) =
      extendedAction Δ 2 ℚ_[2] (move (diamondAutHBar N Δ d)⁻¹) := rfl

/-- **Key step.** If `⟨d⟩` is power-separated by Frobenius, every geometric
endomorphism of the Jacobian (on any Picard model) commutes with the deck
automorphism `move ⟨d⟩⁻¹` (pushforward along the diamond automorphism). -/
theorem commute_move_of_powerSeparates (I : PicModel (B Δ)) {d : (ZMod N)ˣ}
    (hsep : PowerSeparates N Δ d) {v : EndJ} (hv : I.fourier.Algebraic v) :
    Commute v (move (diamondAutHBar N Δ d)⁻¹) := by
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
  have hop : Commute (extendedAction Δ 2 ℚ_[2] (move (diamondAutHBar N Δ d)⁻¹))
      (extendedAction Δ 2 ℚ_[2] v) := hσ _ n hn hF
  have hm := move_algebraic I (diamondAutHBar N Δ d)⁻¹
  have hfree : Module.Free ℤ_[2] (TateModule 2 (JH N Δ)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N 2 Δ).2
  apply I.fourier.tate_faithful 2 (hv.mul hm) (hm.mul hv)
  apply LinearMap.baseChangeHom_injective ℤ_[2] (TateModule 2 (JH N Δ)) ℚ_[2]
  change extendedAction Δ 2 ℚ_[2] (v * _) = extendedAction Δ 2 ℚ_[2] (_ * v)
  rw [map_mul, map_mul]
  exact hop.symm.eq

/-! ## Deck group part -/

omit [NeZero N] in
theorem move_one_eq : move (1 : Ga) = 1 := by
  ext x
  change SemilinearAut.ofAlgAut (1 : Ga)⁻¹ • x = x
  rw [inv_one, map_one, one_smul]

/-- The units `e` whose diamond pushforward commutes with a fixed `v`. -/
def commutingDiamonds (v : EndJ) : Subgroup (ZMod N)ˣ where
  carrier := {e | Commute v (move (diamondAutHBar N Δ e)⁻¹)}
  one_mem' := by
    change Commute v (move (arithmeticDiamond N Δ 1)⁻¹)
    rw [map_one, inv_one, move_one_eq]
    exact Commute.one_right v
  mul_mem' := by
    intro e f he hf
    change Commute v (move (arithmeticDiamond N Δ (e * f))⁻¹)
    change Commute v (move (arithmeticDiamond N Δ e)⁻¹) at he
    change Commute v (move (arithmeticDiamond N Δ f)⁻¹) at hf
    rw [map_mul, mul_inv_rev, move_mul]
    exact he.mul_right hf
  inv_mem' := by
    intro e he
    change Commute v (move (arithmeticDiamond N Δ e⁻¹)⁻¹)
    change Commute v (move (arithmeticDiamond N Δ e)⁻¹) at he
    rw [map_inv, inv_inv]
    set a := arithmeticDiamond N Δ e
    let u : EndJˣ :=
      ⟨move a⁻¹, move a, by rw [← move_mul, mul_inv_cancel, move_one_eq],
        by rw [← move_mul, inv_mul_cancel, move_one_eq]⟩
    exact Commute.units_inv_right (u := u) he

/-- If the deck group is generated modulo `Δ` by power-separated diamonds, every
geometric endomorphism commutes with every deck automorphism. -/
theorem commute_deck_of_powerSeparates (I : PicModel (B Δ)) {Δ' : Subgroup (ZMod N)ˣ}
    {T : Set (ZMod N)ˣ} (hT : Δ' ≤ Δ ⊔ Subgroup.closure T)
    (hsep : ∀ d ∈ T, PowerSeparates N Δ d) {v : EndJ} (hv : I.fourier.Algebraic v) :
    ∀ a ∈ Deck.group N Δ Δ', Commute v (move a⁻¹) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := (Deck.mem_group Δ' a).mp ha
  have hle : Δ ⊔ Subgroup.closure T ≤ commutingDiamonds (Δ := Δ) v := by
    refine sup_le (fun e he => ?_) ((Subgroup.closure_le _).mpr fun d hd => ?_)
    · change Commute v (move (diamondAutHBar N Δ e)⁻¹)
      rw [diamondAutHBar_eq_one_of_mem N Δ he, inv_one, move_one_eq]
      exact Commute.one_right v
    · exact commute_move_of_powerSeparates I (hsep d hd) hv
  exact hle (hT he)

/-! ## Norm and complement -/

variable {Δ' : Subgroup (ZMod N)ˣ}

private theorem norm_apply_eq [Fintype (Deck.group N Δ Δ')] (y : JH N Δ) :
    Images.norm N Δ Δ' y = ∑ a : Deck.group N Δ Δ', move (a : Ga)⁻¹ y := by
  unfold Images.norm
  change AddMonoidHom.eval y (∑ a ∈ @Finset.univ (Deck.group N Δ Δ') (Fintype.ofFinite _), move (a : Ga)⁻¹) = _
  rw [map_sum]
  congr 1
  exact congrArg (@Finset.univ (Deck.group N Δ Δ')) (Subsingleton.elim _ _)

theorem norm_norm (x : JH N Δ) :
    Images.norm N Δ Δ' (Images.norm N Δ Δ' x) =
      Nat.card (Deck.group N Δ Δ') • Images.norm N Δ Δ' x := by
  let : Fintype (Deck.group N Δ Δ') := Fintype.ofFinite _
  have inv (a : Deck.group N Δ Δ') :
      move (a : Ga)⁻¹ (Images.norm N Δ Δ' x) = Images.norm N Δ Δ' x := by
    rw [norm_apply_eq, map_sum]
    calc ∑ b : Deck.group N Δ Δ', move (a : Ga)⁻¹ (move (b : Ga)⁻¹ x)
        = ∑ b : Deck.group N Δ Δ', move ((a * b : Deck.group N Δ Δ') : Ga)⁻¹ x := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Subgroup.coe_mul, mul_inv_rev, move_mul]
          rfl
      _ = ∑ b : Deck.group N Δ Δ', move (b : Ga)⁻¹ x :=
          Equiv.sum_comp (Equiv.mulLeft a) (fun b : Deck.group N Δ Δ' => move (b : Ga)⁻¹ x)
  rw [norm_apply_eq (Images.norm N Δ Δ' x), Finset.sum_congr rfl fun a _ => inv a,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

theorem complement_apply (x : JH N Δ) :
    Images.complement N Δ Δ' x = Nat.card (Deck.group N Δ Δ') • x - Images.norm N Δ Δ' x := by
  rfl

/-! ## The bridge -/

/-- **Lemma 8.2(a) from centrality.** If, on every Picard model, every geometric
endomorphism of the Jacobian commutes with every deck automorphism, then there
are no nonzero geometric group-scheme homomorphisms from the norm factor to the
complementary factor. -/
theorem crossVanishes_of_central {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve N Δ κ) (Δ' : Subgroup (ZMod N)ˣ)
    (hcen : ∀ I : PicModel (B Δ), ∀ v : EndJ, I.fourier.Algebraic v →
      ∀ a ∈ Deck.group N Δ Δ', Commute v (move a⁻¹)) :
    CrossVanishes R Δ' := by
  obtain ⟨I, hI, ⟨C⟩, ⟨D⟩⟩ := exists_factors R Δ'
  refine ⟨I, hI, C, D, ?_⟩
  let : Fintype (Deck.group N Δ Δ') := Fintype.ofFinite _
  have hm : ((Nat.card (Deck.group N Δ Δ') : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  refine C.noMaps_of_central D _ hm ?_ ?_ ?_
  · intro x
    rw [complement_apply, natCast_zsmul]
    abel
  · intro x
    rw [complement_apply, map_sub, map_nsmul, norm_norm, sub_self]
  · intro v hv x
    rw [norm_apply_eq, norm_apply_eq, map_sum]
    exact Finset.sum_congr rfl fun a _ =>
      DFunLike.congr_fun (hcen I v hv a a.property).eq x

/-- General form: the deck group is generated modulo `Δ` by power-separated diamonds. -/
theorem crossVanishes_of_powerSeparates_set {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve N Δ κ) {T : Set (ZMod N)ˣ} (hT : Δ' ≤ Δ ⊔ Subgroup.closure T)
    (hsep : ∀ d ∈ T, PowerSeparates N Δ d) :
    CrossVanishes R Δ' :=
  crossVanishes_of_central R Δ' fun I _ hv => commute_deck_of_powerSeparates I hT hsep hv

omit [NeZero N] in
/-- At relative index two any element of `Δ' \ Δ` generates `Δ'` modulo `Δ`. -/
theorem le_sup_closure_of_relIndex_two (hidx : Δ.relIndex Δ' = 2) {d : (ZMod N)ˣ}
    (hd : d ∈ Δ') (hd' : d ∉ Δ) : Δ' ≤ Δ ⊔ Subgroup.closure {d} := by
  intro e he
  by_cases heΔ : e ∈ Δ
  · exact Subgroup.mem_sup_left heΔ
  · have h2 : (Δ.subgroupOf Δ').index = 2 := hidx
    have hm : (⟨e, he⟩ * (⟨d, hd⟩ : Δ')⁻¹ : Δ') ∈ Δ.subgroupOf Δ' := by
      rw [Subgroup.mul_mem_iff_of_index_two h2, Subgroup.inv_mem_iff, Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf]
      exact iff_of_false heΔ hd'
    have hed : e * d⁻¹ ∈ Δ := Subgroup.mem_subgroupOf.mp hm
    have he' : e = e * d⁻¹ * d := by group
    rw [he']
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hed)
      (Subgroup.mem_sup_right (Subgroup.subset_closure rfl))

set_option linter.unusedVariables false in
/-- **Bridge (index two).** A power-separated diamond `⟨d⟩` with `d ∈ Δ' \ Δ`
gives the hypothesis of Lemma 8.2(a). The hypotheses `hle` and `hneg` are not
needed by the proof; they are kept so that the statement matches the agreed interface. -/
theorem crossVanishes_of_powerSeparates {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve N Δ κ)
    (hle : Δ ≤ Δ') (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) (hidx : Δ.relIndex Δ' = 2)
    {d : (ZMod N)ˣ} (hd : d ∈ Δ') (hd' : d ∉ Δ)
    (hsep : PowerSeparates N Δ d) :
    CrossVanishes R Δ' :=
  crossVanishes_of_powerSeparates_set R (le_sup_closure_of_relIndex_two hidx hd hd')
    (fun e he => by rw [Set.mem_singleton_iff.mp he]; exact hsep)

/-- Variant for any index: it suffices that every diamond `⟨d⟩` with `d ∈ Δ' \ Δ`
is power-separated (possibly by different Galois elements). -/
theorem crossVanishes_of_forall_powerSeparates {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb}
    (R : RationalCurve N Δ κ)
    (hsep : ∀ d ∈ Δ', d ∉ Δ → PowerSeparates N Δ d) :
    CrossVanishes R Δ' := by
  refine crossVanishes_of_powerSeparates_set (T := {d | d ∈ Δ' ∧ d ∉ Δ}) R ?_
    fun d hd => hsep d hd.1 hd.2
  intro e he
  by_cases heΔ : e ∈ Δ
  · exact Subgroup.mem_sup_left heΔ
  · exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨he, heΔ⟩)

end Paper60.Lemma82

#print axioms Paper60.Lemma82.exists_pow_mem_of_isOpen
#print axioms Paper60.Lemma82.op_dia_eq_extendedAction
#print axioms Paper60.Lemma82.commute_move_of_powerSeparates
#print axioms Paper60.Lemma82.commute_deck_of_powerSeparates
#print axioms Paper60.Lemma82.norm_norm
#print axioms Paper60.Lemma82.crossVanishes_of_central
#print axioms Paper60.Lemma82.crossVanishes_of_powerSeparates_set
#print axioms Paper60.Lemma82.le_sup_closure_of_relIndex_two
#print axioms Paper60.Lemma82.crossVanishes_of_powerSeparates
#print axioms Paper60.Lemma82.crossVanishes_of_forall_powerSeparates
