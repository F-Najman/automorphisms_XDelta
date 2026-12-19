import Paper60.OpusBases.T1R27.Quot
import Paper60.OpusBases.T1R27.Restrict
import Paper60.OpusBases.T1R27.Modular
import Paper60.SectionEight.DiamondNormalizer
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.NearHurwitzWork.Level54

/-! # Table 1, row 27: from `X_Δ(54)` to `X₀(54)` and its quotients

Let `D` be the deck group of the unramified triple cover `π : X_Δ(54) → X₀(54)`
(`TripleCovers.row27_cover`). Automorphisms `u` normalizing `D` descend to `X₀(54)`
(`DiamondDeck.descent`); on function fields this is `Ψ u ∈ Aut ℂ(w, t)` with
`u^*(π^* a) = π^*(Ψ(u) a)`, where automorphisms act on functions by `u ↦ (u⁻¹)^*` (`compat`).

`bound_of_normal`: if `O` is a normal subgroup of order `9` of `Aut X_Δ(54)` with `D ≤ O`, whose
image `ℓ = Ψ(O)` is a normal subgroup of `T` of order `3`, then the fixed field of `O` in the
function field of `X_Δ(54)` is `π^*` of the fixed field of `ℓ` (`fixedField_eq_map`; invariants of
`D` are pullbacks, `Yang37.Descent.exists_pullback`). That field has at most `12` automorphisms
(`card_aut_fixedField_le`), so `|Aut X_Δ(54)| ≤ 9 · 12 = 108` (`card_le_of_normal`). -/

namespace Paper60.OpusBases.T1R27

open TauCeti TauCeti.RiemannSurface Analytic MeromorphicFunction
open Paper60.NearHurwitzWork.L54 (D54)
open Paper60.ClaudeWork.DescentModular (forget)
open Paper60.SectionEight

noncomputable section

local instance compact54 : CompactSpace (Curve (gammaDelta 54 D54)) :=
  (gammaDelta 54 D54).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance compact54' : CompactSpace X54.Y :=
  X54.H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

attribute [local instance] X54.finite_field

/-- The function field of `X_Δ(54)`. -/
abbrev KC := MeromorphicFunction (Curve (gammaDelta 54 D54))

/-- The pullback `π^* : ℂ(X₀(54)) → ℂ(X_Δ(54))`. -/
def pull : X54.L54 →ₐ[ℂ] KC :=
  comapₐ (forget h54) (forget h54).holomorphic (forget h54).nonconstant

theorem pull_apply (a : X54.L54) (x : Curve (gammaDelta 54 D54)) : pull a x = a (forget h54 x) :=
  comap_apply _ (forget h54).holomorphic (forget h54).nonconstant a x

theorem pull_injective : Function.Injective pull := pull.toRingHom.injective

theorem hcov : IsCoveringMap (forget h54) := OpusFour.TripleCovers.row27_cover.2

/-- The automorphisms of `X_Δ(54)` as automorphisms of its function field. -/
def autC : G54 ≃* (KC ≃ₐ[ℂ] KC) := PlaceStab.autField

theorem autC_apply (u : G54) (f : KC) (x : Curve (gammaDelta 54 D54)) :
    autC u f x = f (u.symm x) := rfl

/-- The descent `Ψ : N(D) → Aut ℂ(w, t)`. -/
def Ψ : DiamondDeck.norm h54 →* A54 :=
  (PlaceStab.autField (X := X54.Y)).toMonoidHom.comp (DiamondDeck.descent h54 hcov)

theorem compat (u : DiamondDeck.norm h54) (a : X54.L54) : autC u.1 (pull a) = pull (Ψ u a) := by
  ext x
  rw [autC_apply, pull_apply, pull_apply]
  have h := DiamondDeck.descent_apply h54 hcov u⁻¹ x
  have e1 : (u⁻¹ : DiamondDeck.norm h54).val = u.val.symm := rfl
  rw [e1, map_inv] at h
  rw [h]
  rfl

theorem Ψ_ker (u : DiamondDeck.norm h54) : Ψ u = 1 ↔ u.1 ∈ DiamondDeck.group h54 := by
  have h := DiamondDeck.descent_ker h54 hcov
  constructor
  · intro hu
    have : DiamondDeck.descent h54 hcov u = 1 :=
      (PlaceStab.autField (X := X54.Y)).injective (by rw [map_one]; exact hu)
    have hk : u ∈ (DiamondDeck.descent h54 hcov).ker := this
    rw [h] at hk
    exact hk
  · intro hu
    have hk : u ∈ (DiamondDeck.descent h54 hcov).ker := by rw [h]; exact hu
    change PlaceStab.autField (DiamondDeck.descent h54 hcov u) = 1
    rw [MonoidHom.mem_ker.mp hk, map_one]

/-- **The fixed field of `O` is the pullback of the fixed field of `ℓ = Ψ(O)`.** -/
theorem fixedField_eq_map (O : Subgroup G54) (hON : O ≤ DiamondDeck.norm h54)
    (hDO : DiamondDeck.group h54 ≤ O) :
    IntermediateField.fixedField (O.map autC.toMonoidHom) =
      (IntermediateField.fixedField ((O.subgroupOf (DiamondDeck.norm h54)).map Ψ)).map pull := by
  ext f
  constructor
  · intro hf
    rw [IntermediateField.mem_fixedField_iff] at hf
    -- `f` is invariant under the deck transformations, so it is a pullback
    obtain ⟨a, rfl⟩ := Yang37.Descent.exists_pullback h54 f (fun g x ↦ by
      have hd : (Yang37.Descent.deck D54 g)⁻¹ ∈ O :=
        hDO (inv_mem (Yang37.Descent.deck_over h54 g))
      have := congrArg (fun F : KC ↦ F x)
        (hf (autC (Yang37.Descent.deck D54 g)⁻¹) ⟨_, hd, rfl⟩)
      simp only [autC_apply] at this
      exact this)
    refine (IntermediateField.map_mem_map _ _).mpr ?_
    rw [IntermediateField.mem_fixedField_iff]
    rintro ψ ⟨⟨o, hoN⟩, ho, rfl⟩
    apply pull_injective
    rw [← compat]
    exact hf _ ⟨o, ho, rfl⟩
  · intro hf
    obtain ⟨a, ha, rfl⟩ := (IntermediateField.mem_map _).mp hf
    rw [IntermediateField.mem_fixedField_iff] at ha ⊢
    rintro φ ⟨o, ho, rfl⟩
    change autC o (pull a) = pull a
    rw [show o = (⟨o, hON ho⟩ : DiamondDeck.norm h54).1 from rfl, compat]
    rw [ha _ ⟨⟨o, hON ho⟩, ho, rfl⟩]

instance : Finite G54 := Paper60.NearHurwitzWork.L54.finiteAut

/-- **The bound from a normal subgroup of order `9`.** -/
theorem bound_of_normal (O : Subgroup G54) [O.Normal] (hO : Nat.card O = 9)
    (hON : O ≤ DiamondDeck.norm h54) (hDO : DiamondDeck.group h54 ≤ O)
    (hℓT : (O.subgroupOf (DiamondDeck.norm h54)).map Ψ ≤ T)
    (hℓn : ((O.subgroupOf (DiamondDeck.norm h54)).map Ψ).Normal)
    (hℓ : Nat.card ((O.subgroupOf (DiamondDeck.norm h54)).map Ψ) = 3) :
    Nat.card G54 ≤ 108 := by
  set ℓ := (O.subgroupOf (DiamondDeck.norm h54)).map Ψ
  obtain ⟨hfin, hcard⟩ := card_aut_fixedField_le ℓ hℓT hℓ
  set O' := O.map autC.toMonoidHom
  have : O'.Normal := Subgroup.Normal.map inferInstance _ autC.surjective
  have hO' : Nat.card O' = 9 := by
    rw [← hO]
    exact Subgroup.card_map_of_injective autC.injective
  have heq := fixedField_eq_map O hON hDO
  let e : IntermediateField.fixedField ℓ ≃ₐ[ℂ] IntermediateField.fixedField O' :=
    (IntermediateField.equivMap (IntermediateField.fixedField ℓ) pull).trans
      (IntermediateField.equivOfEq heq.symm)
  have : Finite (IntermediateField.fixedField O' ≃ₐ[ℂ] IntermediateField.fixedField O') :=
    Finite.of_equiv _ (AlgEquiv.autCongr e).toEquiv
  have : Finite (KC ≃ₐ[ℂ] KC) := Finite.of_equiv _ autC.toEquiv
  have hle := card_le_of_normal O'
  rw [hO', ← Nat.card_congr (AlgEquiv.autCongr e).toEquiv] at hle
  calc Nat.card G54 = Nat.card (KC ≃ₐ[ℂ] KC) := Nat.card_congr autC.toEquiv
    _ ≤ 9 * Nat.card (IntermediateField.fixedField ℓ ≃ₐ[ℂ] IntermediateField.fixedField ℓ) := hle
    _ ≤ 9 * 12 := Nat.mul_le_mul_left 9 hcard
    _ = 108 := by norm_num

end

end Paper60.OpusBases.T1R27
