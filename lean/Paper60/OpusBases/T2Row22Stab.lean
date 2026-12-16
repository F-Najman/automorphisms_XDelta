import Paper60.OpusBases.T2Row22Cusp
import Paper60.Level63ModularIndex
import Paper60.AutomorphismLiftingWork.PlaceStab

/-! # Table 2, row 22: the order 1344 from the stabilizer of the cusp `1/14`

`T2Row22Cusp.candidates'` leaves `#Aut ∈ {672, 1344}` for `X_Δ(196)` (genus 109, 672 modular
automorphisms). Here we reduce the exclusion of 1344 to one statement about the modular group:

`hstab`: every modular automorphism fixing the cusp `x0 = 1/14` is a power of `uAut` (order 28).

At order 1344 Riemann–Hurwitz forces the signature `(2, 3, 168)` (`triple`); `uAut` fixes `x0`, so
`28 ∣ e(x0)` and `e(x0) = 168`. The stabilizer of `x0` in `Aut` has order `e(x0)`
(`card_S`, from `PlaceStab.card_stabilizer_eq_ramificationIdx`). The modular subgroup has index 2,
so it is normal and meets the stabilizer in at least `168 / 2 = 84` elements; under `hstab` these lie
in `⟨uAut⟩`, of order 28. Hence `table2_row22_full_of_stab`.

`hstab` is the classification of the normalizer elements fixing `1/14`: they are `±A·T_s·A⁻¹`
(`A = [[1, 0], [14, 1]]`), and normalizing `Γ_Δ(196)` forces `s ∈ (1/14)ℤ` (checked in Sage; not yet in
Lean). -/

namespace Paper60.OpusBases.T2Row22Stab

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.NearHurwitzWork
open Paper60.OpusFour.Table2Mask.T2Row22 (H genus_H)
open Paper60.OpusBases.T2Row22Cusp (X uAut x0 uAut_x0 orderOf_uAut k_genus)

noncomputable section

local instance : CompactSpace X := H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X := H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- The stabilizer of the cusp `x0` in `Aut H`. -/
def S : Subgroup (Analytic.Aut H) where
  carrier := {v | v x0 = x0}
  one_mem' := rfl
  mul_mem' {u v} hu hv := by
    change u (v x0) = x0
    rw [show v x0 = x0 from hv, show u x0 = x0 from hu]
  inv_mem' {u} hu := by
    change u.symm x0 = x0
    conv_lhs => rw [← show u x0 = x0 from hu]
    exact u.symm_apply_apply x0

abbrev FX := MeromorphicFunction X
abbrev E := IntermediateField.fixedField (⊤ : Subgroup (FX ≃ₐ[ℂ] FX))

/-- `Aut H ≃* Gal(F/F^Aut)`. -/
def Φ : Analytic.Aut H ≃* (FX ≃ₐ[E] FX) :=
  (PlaceStab.autField.trans Subgroup.topEquiv.symm).trans (PlaceStab.galEquiv ⊤).symm

theorem restrict_Φ (v : Analytic.Aut H) : (Φ v).restrictScalars ℂ = PlaceStab.autField v := by
  rw [← PlaceStab.coe_galEquiv, Φ]
  simp

theorem mem_S_iff (v : Analytic.Aut H) :
    v ∈ S ↔ Φ v ∈ MulAction.stabilizer (FX ≃ₐ[E] FX) (place x0) := by
  rw [MulAction.mem_stabilizer_iff, Place.smul_eq_map]
  change v x0 = x0 ↔ (place x0).map ((Φ v).restrictScalars ℂ) = place x0
  rw [restrict_Φ, PlaceStab.place_map_autField_eq_iff]

/-- **The stabilizer of `x0` has order `e(x0)`.** -/
theorem card_S : Nat.card S = Place.ramificationIdx E (place x0) := by
  rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
  exact Nat.card_congr (Equiv.subtypeEquiv Φ.toEquiv mem_S_iff)

def D : List ℕ := [2, 3, 4, 6, 7, 8, 12, 14, 16, 21, 24, 28, 32, 42, 48, 56, 64, 84, 96, 112, 168, 192, 224, 336, 448, 672, 1344]

theorem mem_D_small : ∀ x < 169, x ∣ 1344 → x ≤ 1 ∨ x ∈ D := by
  decide +kernel

theorem mem_D : ∀ x, 2 ≤ x → x ∣ 1344 → x ∈ D := by
  intro x h2 hd
  rcases Nat.lt_or_ge x 169 with hx | hx
  · exact (mem_D_small x hx hd).resolve_left (by omega)
  · obtain ⟨q, hq⟩ := hd
    have hq8 : q < 8 := by nlinarith
    interval_cases q
    · omega
    · have : x = 1344 := by omega
      subst this
      decide
    · have : x = 672 := by omega
      subst this
      decide
    · have : x = 448 := by omega
      subst this
      decide
    · have : x = 336 := by omega
      subst this
      decide
    · omega
    · have : x = 224 := by omega
      subst this
      decide
    · have : x = 192 := by omega
      subst this
      decide

set_option maxRecDepth 100000 in
theorem triple : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, 1344 / a + 1344 / b + 1344 / c + 216 = 1344 →
    a ∈ ([2, 3, 168] : List ℕ) ∧ b ∈ ([2, 3, 168] : List ℕ) ∧ c ∈ ([2, 3, 168] : List ℕ) := by
  decide +kernel

/-- **Order 1344 is impossible if the modular stabilizer of `x0` is `⟨uAut⟩`.** -/
theorem card_ne_1344 (hstab : ∀ v : Analytic.Aut H, Analytic.IsModular v → v x0 = x0 →
    v ∈ Subgroup.zpowers uAut) : Nat.card (Analytic.Aut H) ≠ 1344 := by
  intro hcard
  have hcardF : Nat.card (FX ≃ₐ[ℂ] FX) = 1344 := by
    rw [← Nat.card_congr (MeromorphicComparison.comapEquiv (X := X) (Y := X))]
    exact hcard
  obtain ⟨e, -, heS, hmem⟩ := branch_mem (X := X) [2, 3, 168] D mem_D triple (by norm_num)
    (by norm_num) (by norm_num) hcardF (by rw [k_genus]; norm_num)
  have hdvd := PlaceStab.dvd_ramificationIdx_of_fixed uAut x0 uAut_x0
  rw [orderOf_uAut] at hdvd
  have hpos : 0 < Nat.card S := Nat.card_pos
  rw [card_S] at hpos
  have h1 : 1 < Place.ramificationIdx E (place x0) := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk] at hpos ⊢
    rcases k with _ | k
    · simp at hpos
    · omega
  have he := heS _ (hmem _ h1)
  have h168 : Place.ramificationIdx E (place x0) = 168 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h
    · rw [h] at hdvd; norm_num at hdvd
    · rw [h] at hdvd; norm_num at hdvd
    · exact h
  have hS : Nat.card S = 168 := by rw [card_S, h168]
  -- the modular subgroup has index two
  let M := Analytic.modularAutSubgroup H
  have hM : Nat.card M = 672 := Paper60.OpusFour.table2_modularAutomorphisms (22 : Fin 28)
  have hidx : M.index = 2 := by
    have h := M.card_mul_index
    rw [hM, hcard] at h
    omega
  have hnorm : M.Normal := Subgroup.normal_of_index_eq_two hidx
  have hrel : M.relIndex S ≤ 2 := by
    rw [← hidx]
    exact Nat.le_of_dvd (by rw [hidx]; norm_num) (Subgroup.relIndex_dvd_index_of_normal M S)
  -- the modular part of the stabilizer injects into `⟨uAut⟩`
  have hsmall : Nat.card (M.subgroupOf S) ≤ 28 := by
    have hz : Nat.card (Subgroup.zpowers uAut) = 28 := by rw [Nat.card_zpowers, orderOf_uAut]
    rw [← hz]
    refine Nat.card_le_card_of_injective
      (fun w ↦ ⟨((w : S) : Analytic.Aut H), hstab _ (Subgroup.mem_subgroupOf.mp w.2) (w : S).2⟩)
      fun a b hab ↦ ?_
    have h := congrArg Subtype.val hab
    simp only at h
    exact Subtype.ext (Subtype.ext h)
  have hmul := (M.subgroupOf S).card_mul_index
  rw [hS] at hmul
  change Nat.card (M.subgroupOf S) * M.relIndex S = 168 at hmul
  have : Nat.card (M.subgroupOf S) * M.relIndex S ≤ 28 * 2 := Nat.mul_le_mul hsmall hrel
  omega

/-- **Table 2, row 22, assuming the cusp-stabilizer statement `hstab`:** genus 109, exactly 672
automorphisms, all modular. -/
theorem table2_row22_full_of_stab (hstab : ∀ v : Analytic.Aut H, Analytic.IsModular v →
    v x0 = x0 → v ∈ Subgroup.zpowers uAut) :
    Analytic.genus H = 109 ∧ Nat.card (Analytic.Aut H) = 672 ∧
      ∀ v : Analytic.Aut H, Analytic.IsModular v := by
  have hmem := T2Row22Cusp.candidates'
  have hc : Nat.card (Analytic.Aut H) = 672 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact hmem.resolve_right (card_ne_1344 hstab)
  have hm : Nat.card {v : Analytic.Aut H // Analytic.IsModular v} = 672 :=
    Paper60.OpusFour.table2_modularAutomorphisms (22 : Fin 28)
  refine ⟨genus_H, hc, fun v ↦ ?_⟩
  by_contra hv
  have h := Finite.card_subtype_lt (p := Analytic.IsModular) hv
  omega

end

end Paper60.OpusBases.T2Row22Stab

#print axioms Paper60.OpusBases.T2Row22Stab.card_S
#print axioms Paper60.OpusBases.T2Row22Stab.card_ne_1344
#print axioms Paper60.OpusBases.T2Row22Stab.table2_row22_full_of_stab
