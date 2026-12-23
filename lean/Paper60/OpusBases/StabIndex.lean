import Paper60.Level63ModularIndex
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.NearHurwitzWork.Exclude

/-! # The stabilizer-index exclusion, for any `X_Δ(N)`

Generalizes `T2Row22Stab.card_ne_1344`. Let `x` be a point of `X = X_Δ(N)` and `u` a modular
automorphism fixing `x` such that every modular automorphism fixing `x` is a power of `u` (`hstab`).
Suppose `#Aut = n` with `6K < n`, so the ramification indices lie in a list `S` (`branch_mem`). The
stabilizer of `x` has order `e(x) ∈ S` (`PlaceStab.card_stabilizer_eq_ramificationIdx`) with
`ord u ∣ e(x)`. Its modular part has order at most `ord u` and index at most `n/m` in it, so
`e(x)·m ≤ ord u · n`. Hence `card_ne`: if `ord u · n < m·e` for every `e ∈ S` divisible by `ord u`,
then `#Aut ≠ n`. -/

namespace Paper60.OpusBases.StabIndex

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.NearHurwitzWork
open scoped MatrixGroups

noncomputable section

variable {N : ℕ} [NeZero N] {Da : Subgroup (ZMod N)ˣ}

local notation "Hh" => gammaDelta N Da

local instance : CompactSpace (Analytic.Curve Hh) :=
  (gammaDelta N Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType (Analytic.Curve Hh) :=
  (gammaDelta N Da).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The stabilizer of a point. -/
def stab (x : Analytic.Curve Hh) : Subgroup (Analytic.Aut Hh) where
  carrier := {v | v x = x}
  one_mem' := rfl
  mul_mem' {u v} hu hv := by
    change u (v x) = x
    rw [show v x = x from hv, show u x = x from hu]
  inv_mem' {u} hu := by
    change u.symm x = x
    conv_lhs => rw [← show u x = x from hu]
    exact u.symm_apply_apply x

local notation "FX" => MeromorphicFunction (Analytic.Curve Hh)
local notation "E" => IntermediateField.fixedField (⊤ : Subgroup (FX ≃ₐ[ℂ] FX))


/-- `Aut ≃* Gal(F/F^Aut)`. -/
def Φ [Finite (FX ≃ₐ[ℂ] FX)] : Analytic.Aut Hh ≃* (FX ≃ₐ[E] FX) :=
  (PlaceStab.autField.trans Subgroup.topEquiv.symm).trans (PlaceStab.galEquiv ⊤).symm

theorem restrict_Φ [Finite (FX ≃ₐ[ℂ] FX)] (v : Analytic.Aut Hh) : (Φ v).restrictScalars ℂ = PlaceStab.autField v := by
  rw [← PlaceStab.coe_galEquiv, Φ]
  simp

theorem mem_stab_iff [Finite (FX ≃ₐ[ℂ] FX)] (x : Analytic.Curve Hh) (v : Analytic.Aut Hh) :
    v ∈ stab x ↔ Φ v ∈ MulAction.stabilizer (FX ≃ₐ[E] FX) (place x) := by
  rw [MulAction.mem_stabilizer_iff, Place.smul_eq_map]
  change v x = x ↔ (place x).map ((Φ v).restrictScalars ℂ) = place x
  rw [restrict_Φ, PlaceStab.place_map_autField_eq_iff]

/-- **The stabilizer of `x` has order `e(x)`.** -/
theorem card_stab [Finite (FX ≃ₐ[ℂ] FX)] (x : Analytic.Curve Hh) :
    Nat.card (stab x) = Place.ramificationIdx E (place x) := by
  rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
  exact Nat.card_congr (Equiv.subtypeEquiv Φ.toEquiv (mem_stab_iff x))

/-- **The stabilizer-index exclusion.** -/
theorem card_ne [Finite (FX ≃ₐ[ℂ] FX)] (x : Analytic.Curve Hh) (u : Analytic.Aut Hh)
    (hu : u x = x) (hu1 : 1 < orderOf u)
    (hstab : ∀ v : Analytic.Aut Hh, Analytic.IsModular v → v x = x → v ∈ Subgroup.zpowers u)
    {n m K : ℕ} (hm : Nat.card {v : Analytic.Aut Hh // Analytic.IsModular v} = m)
    (S D : List ℕ) (hD : ∀ y, 2 ≤ y → y ∣ n → y ∈ D)
    (htri : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, n / a + n / b + n / c + K = n → a ∈ S ∧ b ∈ S ∧ c ∈ S)
    (hn : 2 ∣ n) (hK0 : 0 < K) (hK : 6 * K < n)
    (hgenus : 2 * (genus ℂ FX : ℚ) - 2 = K)
    (hS : ∀ e ∈ S, orderOf u ∣ e → orderOf u * n < m * e) :
    Nat.card (Analytic.Aut Hh) ≠ n := by
  intro hcard
  have hfin : Finite (Analytic.Aut Hh) :=
    Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := Analytic.Curve Hh)
      (Y := Analytic.Curve Hh)).injective
  have hcardF : Nat.card (FX ≃ₐ[ℂ] FX) = n := by
    rw [← Nat.card_congr (MeromorphicComparison.comapEquiv (X := Analytic.Curve Hh)
      (Y := Analytic.Curve Hh))]
    exact hcard
  obtain ⟨e, -, heS, hmem⟩ := branch_mem (X := Analytic.Curve Hh) S D hD htri hn hK0 hK hcardF
    hgenus
  have hdvd := PlaceStab.dvd_ramificationIdx_of_fixed u x hu
  have hpos : 0 < Nat.card (stab x) := Nat.card_pos
  rw [card_stab] at hpos
  set ex := Place.ramificationIdx E (place x) with hex
  have hgt : 1 < ex := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk] at hpos ⊢
    rcases k with _ | k
    · simp at hpos
    · nlinarith
  have hin : ex ∈ S := heS _ (hmem _ hgt)
  -- the modular subgroup and its index
  let M := Analytic.modularAutSubgroup Hh
  have hMc : Nat.card M = m := hm
  have hidx : m * M.index = n := by rw [← hMc, M.card_mul_index, hcard]
  have hm0 : 0 < m := by
    rw [← hMc]; exact Nat.card_pos
  have hrel : M.relIndex (stab x) ≤ M.index := by
    rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top (by
      rw [Subgroup.relIndex_top_right]; intro h0; rw [h0, mul_zero] at hidx; omega)
  have hsmall : Nat.card (M.subgroupOf (stab x)) ≤ orderOf u := by
    rw [← Nat.card_zpowers]
    refine Nat.card_le_card_of_injective
      (fun w ↦ ⟨((w : stab x) : Analytic.Aut Hh),
        hstab _ (Subgroup.mem_subgroupOf.mp w.2) (w : stab x).2⟩) fun a b hab ↦ ?_
    have h := congrArg Subtype.val hab
    simp only at h
    exact Subtype.ext (Subtype.ext h)
  have hmul := (M.subgroupOf (stab x)).card_mul_index
  rw [card_stab] at hmul
  change Nat.card (M.subgroupOf (stab x)) * M.relIndex (stab x) = ex at hmul
  have hle : ex ≤ orderOf u * M.index := by
    rw [← hmul]; exact Nat.mul_le_mul hsmall hrel
  have hle' : ex * m ≤ orderOf u * n := by
    rw [← hidx]
    calc ex * m ≤ orderOf u * M.index * m := Nat.mul_le_mul_right _ hle
      _ = orderOf u * (m * M.index) := by ring
  have := hS _ hin hdvd
  have : orderOf u * n < ex * m := by rw [mul_comm ex m]; exact this
  omega

end

end Paper60.OpusBases.StabIndex

#print axioms Paper60.OpusBases.StabIndex.card_stab
#print axioms Paper60.OpusBases.StabIndex.card_ne
