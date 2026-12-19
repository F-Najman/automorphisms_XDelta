import Paper60.OpusBases.T1R27.Descent
import Paper60.OpusBases.T1R27.Group
import Paper60.NearHurwitzWork.RefineHurwitz
import Paper60.AutomorphismTables

/-! # Table 1, row 27: `X_Δ(54)`, `Δ = ⟨−1, 35⟩`, has exactly 108 automorphisms

`X_Δ(54)` (genus `10`) is an unramified cyclic triple cover of `X₀(54)` with deck group `D`
(`TripleCovers.row27_cover`), and `|Aut| ∈ {108, 216, 324, 432}`
(`NearHurwitzWork.table1_row27_genus_card_aut_refined`). Let `M` be the `108` modular
automorphisms.

* `M` normalizes `D` (`modular_mem_norm`), and `Ψ : M → Aut ℂ(X₀(54))` is onto with kernel `D`
  (`ΨM_surjective`, `|Aut X₀(54)| = 36`).
* `P = Ψ⁻¹(T)`, `T` the normal subgroup of order `9` of `(t, w) ↦ (αt, βw)` (`Base`), has order
  `27` and is normal in `M`; it is nonabelian, since the modular automorphisms `tA`, `uA` of
  `T = (1 1/3; 0 1)`, `U = (1 0; 18 1)` lie in `P` and do not commute (`Modular`).
* If `O ⊴ Aut` has order `9` with `D ≤ O ≤ P`, then `Ψ(O)` is a normal line of `T`, so the
  quotient by `O` is a genus-2 curve with at most `12` automorphisms and `|Aut| ≤ 108`
  (`bound_of_normal`).

So `D` is normal (`Group.normal_of_data`), every automorphism descends to `X₀(54)`, all of whose
`36` automorphisms are modular (`X54.full54`), and `TripleCovers.row27_of_normal` gives
`|Aut X_Δ(54)| = 108`, all modular. -/

namespace Paper60.OpusBases.T1R27

open TauCeti Analytic
open Paper60.NearHurwitzWork.L54 (D54)
open Paper60.SectionEight

noncomputable section

attribute [local instance] X54.finite_field

/-- The modular automorphisms. -/
abbrev M54 : Subgroup G54 := Analytic.modularAutSubgroup (gammaDelta 54 D54)

/-- The deck group of `X_Δ(54) → X₀(54)`. -/
abbrev Dg : Subgroup G54 := DiamondDeck.group h54

/-- Its normalizer. -/
abbrev Nm : Subgroup G54 := DiamondDeck.norm h54

theorem card_M : Nat.card M54 = 108 := Paper60.NearHurwitzWork.L54.modular_card

theorem card_Dg : Nat.card Dg = 3 := OpusFour.TripleCovers.row27_deck.1

theorem Dg_le_M : Dg ≤ M54 := fun d hd ↦ OpusFour.TripleCovers.row27_deck.2 d hd

theorem M_le_N : M54 ≤ Nm := fun u hu ↦ modular_mem_norm u hu

/-- The descent on the modular automorphisms. -/
def ΨM : M54 →* A54 := Ψ.comp (Subgroup.inclusion M_le_N)

theorem ΨM_ker (m : M54) : ΨM m = 1 ↔ m.1 ∈ Dg := Ψ_ker _

theorem ΨM_surjective : Function.Surjective ΨM := by
  have hker : ΨM.ker = Dg.subgroupOf M54 := by
    ext m
    rw [MonoidHom.mem_ker, ΨM_ker]
    rfl
  have hk : Nat.card ΨM.ker = 3 := by
    rw [hker, ← card_Dg]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe Dg_le_M).toEquiv
  have h := Subgroup.card_ker_mul_card_range ΨM
  rw [hk, card_M] at h
  have hr : Nat.card ΨM.range = Nat.card A54 := by rw [card_A]; omega
  exact MonoidHom.range_eq_top.mp ((Subgroup.card_eq_iff_eq_top _).mp hr)

/-- `P = Ψ⁻¹(T)` inside `M`. -/
abbrev PM : Subgroup M54 := T.comap ΨM

/-- `P` as a subgroup of `Aut X_Δ(54)`. -/
abbrev P : Subgroup G54 := PM.map M54.subtype

theorem card_P : Nat.card P = 27 := by
  rw [Subgroup.card_map_of_injective M54.subtype_injective]
  have hidx : PM.index = 4 := by
    rw [Subgroup.index_comap_of_surjective T ΨM_surjective]
    have h := T.index_mul_card
    rw [card_T, card_A] at h
    omega
  have h := PM.index_mul_card
  rw [hidx, card_M] at h
  omega

theorem P_le_M : P ≤ M54 := Subgroup.map_subtype_le PM

theorem M_le_normP : M54 ≤ Subgroup.normalizer (P : Set G54) := by
  have hPM : PM.Normal := Subgroup.Normal.comap T_normal ΨM
  have h := Subgroup.le_normalizer_map (H := PM) M54.subtype
  rw [Subgroup.normalizer_eq_top_iff.mpr hPM, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at h
  exact h

theorem D_le_P : Dg ≤ P := by
  intro d hd
  refine ⟨⟨d, Dg_le_M hd⟩, ?_, rfl⟩
  change ΨM ⟨d, Dg_le_M hd⟩ ∈ T
  rw [(ΨM_ker _).mpr hd]
  exact T.one_mem

theorem M_le_normD : M54 ≤ Subgroup.normalizer (Dg : Set G54) := M_le_N

theorem mem_P_of_cube {u : G54} (hu : IsModular u) (h3 : u ^ 3 = 1) : u ∈ P := by
  refine ⟨⟨u, hu⟩, ?_, rfl⟩
  change ΨM ⟨u, hu⟩ ∈ T
  apply mem_T_of_cube
  rw [← map_pow]
  have : (⟨u, hu⟩ : M54) ^ 3 = 1 := Subtype.ext h3
  rw [this, map_one]

theorem P_nonabelian : ∃ x ∈ P, ∃ y ∈ P, x * y ≠ y * x :=
  ⟨tA, mem_P_of_cube tA_modular tA_cube, uA, mem_P_of_cube uA_modular uA_cube, tA_uA⟩

/-- **No normal subgroup of order `9` between `D` and `P` unless `|Aut| ≤ 108`.** -/
theorem hO (O : Subgroup G54) (hOn : O.Normal) (hO9 : Nat.card O = 9) (hDO : Dg ≤ O)
    (hOP : O ≤ P) : Nat.card G54 ≤ 108 := by
  have hON : O ≤ Nm := hOP.trans (P_le_M.trans M_le_N)
  -- the elements of `O` as modular automorphisms in `P`
  have hOmem : ∀ o ∈ O, ∃ m : M54, m.1 = o ∧ ΨM m ∈ T := by
    intro o ho
    obtain ⟨m, hm, hmo⟩ := hOP ho
    exact ⟨m, hmo, hm⟩
  apply bound_of_normal O hO9 hON hDO
  · rintro ψ ⟨⟨o, hoN⟩, ho, rfl⟩
    obtain ⟨m, hmo, hmT⟩ := hOmem o ho
    have : Ψ ⟨o, hoN⟩ = ΨM m := by
      change Ψ ⟨o, hoN⟩ = Ψ ⟨m.1, M_le_N m.2⟩
      congr 1
      exact Subtype.ext hmo.symm
    rw [this]
    exact hmT
  · refine ⟨fun ψ hψ x ↦ ?_⟩
    obtain ⟨⟨o, hoN⟩, ho, rfl⟩ := hψ
    obtain ⟨m, rfl⟩ := ΨM_surjective x
    have hconj : m.1 * o * m.1⁻¹ ∈ O := hOn.conj_mem o ho m.1
    refine ⟨⟨m.1 * o * m.1⁻¹, Nm.mul_mem (Nm.mul_mem (M_le_N m.2) hoN)
      (Nm.inv_mem (M_le_N m.2))⟩, hconj, ?_⟩
    change Ψ _ = Ψ ⟨m.1, M_le_N m.2⟩ * Ψ ⟨o, hoN⟩ * (Ψ ⟨m.1, M_le_N m.2⟩)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl
  · -- `|Ψ(O)| = |O| / |D| = 3`
    let S := O.subgroupOf Nm
    let f : S →* A54 := Ψ.comp S.subtype
    have hrange : f.range = S.map Ψ := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
    have hS : Nat.card S = 9 := by
      rw [← hO9]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hON).toEquiv
    have hker : Nat.card f.ker = 3 := by
      rw [← card_Dg]
      refine Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.1.1, (Ψ_ker x.1.1).mp (MonoidHom.mem_ker.mp x.2)⟩
          invFun := fun d ↦ ⟨⟨⟨d.1, M_le_N (Dg_le_M d.2)⟩, hDO d.2⟩,
            MonoidHom.mem_ker.mpr ((Ψ_ker _).mpr d.2)⟩
          left_inv := fun x ↦ rfl
          right_inv := fun d ↦ rfl }
    have h := Subgroup.card_ker_mul_card_range f
    rw [hker, hS, hrange] at h
    change Nat.card (S.map Ψ) = 3
    omega

/-- **The deck group is normal.** -/
theorem Dg_normal : Dg.Normal := by
  have hG : Nat.card G54 = 108 ∨ Nat.card G54 = 216 ∨ Nat.card G54 = 324 ∨
      Nat.card G54 = 432 := by
    have h := (NearHurwitzWork.table1_row27_genus_card_aut_refined).2.2
    change Nat.card G54 ∈ ({108, 216, 324, 432} : Finset ℕ) at h
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  exact Group.normal_of_data M54 P Dg card_M hG P_le_M card_P M_le_normP D_le_P card_Dg
    M_le_normD P_nonabelian hO

theorem mem_norm (u : G54) : u ∈ Nm := by
  have h := Subgroup.normalizer_eq_top_iff.mpr Dg_normal
  change u ∈ Subgroup.normalizer (Dg : Set G54)
  rw [h]
  exact Subgroup.mem_top u

theorem card_aut_and_modular : Nat.card G54 = 108 ∧ ∀ u : G54, IsModular u :=
  OpusFour.TripleCovers.row27_of_normal mem_norm X54.full54.2.2

theorem card_aut : Nat.card G54 = 108 := card_aut_and_modular.1

theorem all_modular (u : G54) : IsModular u := card_aut_and_modular.2 u

/-- **The function field of `X_Δ(54)` has exactly `108` automorphisms.** -/
theorem field_bound : Nat.card (KC ≃ₐ[ℂ] KC) = 108 := by
  rw [← card_aut]
  exact (Nat.card_congr autC.toEquiv).symm

end

/-- **Table 1, row 27**: `X_Δ(54)` with `Δ = (entries 27).subgroup` has exactly `108`
automorphisms, and all of them are modular. -/
theorem table1_row27_full_aut :
    let r := NormalizerLean.Table1.entries (27 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 108 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) :=
  ⟨card_aut, all_modular⟩

end Paper60.OpusBases.T1R27

#print axioms Paper60.OpusBases.T1R27.field_bound
#print axioms Paper60.OpusBases.T1R27.table1_row27_full_aut
