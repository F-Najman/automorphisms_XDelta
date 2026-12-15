import Paper60.Table1Row33.Cover
import Paper60.Table1Row33.Hecke37
import Paper60.Row72Hecke.Normality

/-! # Table 1, row 33: assembly from a Frobenius realization at 37

The remaining input is a faithful representation ρ of Aut(X) with a Frobenius-type operator G at
37 (for instance ⟨37⟩·Frob on a rational Tate module), equivariant up to an automorphism σ of
Aut(X), together with H and δ satisfying the identities below. The two δ-space identities are the
operator forms of `T37X_plus` and `T37X_minus` on S₂(Γ_Δ(72)): (T₃₇ − 6)(T₃₇ + 10) = 0 on δ = 1
and T₃₇ = 0 on δ = −1. They imply the hypotheses of row 34's separation lemma
`Row72Hecke.Normality.commute_of_frobenius_equivariant`. No hypothesis on the base is needed:
every automorphism of X₀(72) is modular (`Paper60.X0Aut.X0_72_full_aut`). -/

namespace Paper60.Table1Row33

open Analytic ClaudeWork.DescentModular Yang37.Descent
open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion
open scoped MatrixGroups

noncomputable section

local instance : CompactSpace DimX.XX :=
  (gammaDelta 72 Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType DimX.XX :=
  (gammaDelta 72 Da).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

instance finiteFieldAut : Finite (MeromorphicFunction DimX.XX ≃ₐ[ℂ] MeromorphicFunction DimX.XX) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [DimX.k_genus]; decide)

instance finiteAut : Finite (Aut (gammaDelta 72 Da)) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := DimX.XX) (Y := DimX.XX)).injective

/-- **Table 1, row 33, from a Frobenius realization at 37.** X_Δ(72), Δ = ⟨−1, 23, 53⟩, has
genus 13 and exactly 48 automorphisms, all modular, if the Frobenius hypotheses hold for a
representation in which some nontrivial automorphism over X₀(72) acts as δ. -/
theorem row33_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (G H δ : Module.End K V) (ρ : Aut (gammaDelta 72 Da) →* Module.End K V)
    (σ : Aut (gammaDelta 72 Da) ≃* Aut (gammaDelta 72 Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 37 * δ = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → ((H - 6) * (H + 10) : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → H x = 0)
    {d : Aut (gammaDelta 72 Da)} (hd : ∀ x, forget Da_le_Db (d x) = forget Da_le_Db x)
    (hd1 : d ≠ 1) (hρd : ρ d = δ) :
    Analytic.genus (gammaDelta 72 Da) = 13 ∧ Nat.card (Aut (gammaDelta 72 Da)) = 48 ∧
      ∀ u : Aut (gammaDelta 72 Da), IsModular u := by
  obtain rfl := deck_eq hd hd1
  have hplus' : ∀ x, δ x = x → ((H - 6) * (H + 10) * (H - 2) : Module.End K V) x = 0 := by
    intro x hx
    have hc : Commute (H - 2) δ := hHδ.sub_left (Commute.ofNat_left 2 δ)
    rw [mul_apply_eq_comp]
    apply hplus
    have e := LinearMap.congr_fun hc.eq x
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hx] at e
    exact e.symm
  have hminus' : ∀ x, δ x = -x → (H * (H ^ 2 + 64) : Module.End K V) x = 0 := by
    intro x hx
    rw [(((Commute.refl H).pow_right 2).add_right (Commute.ofNat_right H 64)).eq,
      mul_apply_eq_comp, hminus x hx, map_zero]
  exact row33_of_commute fun u ↦ Row72Hecke.Normality.commute_of_frobenius_equivariant G H δ ρ σ
    deck37 hfaith heq hGH hGδ hHδ hq hδ2 hplus' hminus' hρd u

/-- δ² = 1 on S₂(Γ_Δ(72)): ⟨37⟩² = ⟨1369⟩ = ⟨1⟩. -/
theorem delta_sq : delta ^ 2 = 1 := by
  apply LinearMap.ext
  intro f
  apply resH_injective gamma1_le_row33
  rw [pow_two, mul_apply_eq_comp, delta, resH_diamondH, resH_diamondH, ← LinearMap.comp_apply,
    ← diamondOpCusp_mul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective (N := 72) (d37 * d37)
  have hmemD : (Gamma0Map 72).toHomUnits b ∈ Da := by
    rw [hb]
    exact L72b.mem_Da_iff.mpr (by decide +kernel)
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta 72 Da := Subgroup.mem_map_of_mem _ hmemD
  have h := (mem_range_resH_iff gamma1_le_row33 row33_le_gamma0 _).mp ⟨f, rfl⟩ b hbH
  rw [hb] at h
  exact h

end
end Paper60.Table1Row33

#print axioms Paper60.Table1Row33.row33_of_frobenius_realization
#print axioms Paper60.Table1Row33.delta_sq
#print axioms Paper60.Table1Row33.T37X_plus
#print axioms Paper60.Table1Row33.T37X_minus
#print axioms Paper60.Table1Row33.row33_of_commute
