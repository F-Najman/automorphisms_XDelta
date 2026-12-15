import Paper60.Table1Row22.Cover
import Paper60.Table1Row22.Hecke
import Paper60.Table1Row21.Normality

/-! # Table 1, row 22: assembly from a Frobenius realization at 7

The remaining input is a faithful representation ρ of Aut(X) with a Frobenius-type operator G at
7 (for instance Frob on a rational Tate module; ⟨7⟩ = 1 since 7 ∈ Δ), equivariant up to an
automorphism σ of Aut(X), together with H and δ satisfying the identities below. The two δ-space
identities are the operator forms of `T7X_plus` and `T7X_minus` on S₂(Γ_Δ(48)): T₇ = 0 on δ = 1 and T₇ = −2 on δ = −1.
No hypothesis on the base is needed: X₀(48) is proved (`Paper60.X0Aut.X0_48_full_aut`). -/

namespace Paper60.Table1Row22

open Analytic ClaudeWork.DescentModular Yang37.Descent
open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion
open scoped MatrixGroups

noncomputable section

local instance : CompactSpace DimX.XX :=
  (gammaDelta 48 Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType DimX.XX :=
  (gammaDelta 48 Da).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

instance finiteFieldAut : Finite (MeromorphicFunction DimX.XX ≃ₐ[ℂ] MeromorphicFunction DimX.XX) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [DimX.k_genus]; decide)

instance finiteAut : Finite (Aut (gammaDelta 48 Da)) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := DimX.XX) (Y := DimX.XX)).injective

/-- **Table 1, row 22, from a Frobenius realization at 7.** X_Δ(48), Δ = ⟨−1, 25, 17, 31⟩, has
genus 7 and exactly 32 automorphisms, all modular, if the Frobenius hypotheses hold for a
representation in which some nontrivial automorphism over X₀(48) acts as δ. -/
theorem row22_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (G H δ : Module.End K V) (ρ : Aut (gammaDelta 48 Da) →* Module.End K V)
    (σ : Aut (gammaDelta 48 Da) ≃* Aut (gammaDelta 48 Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 7 = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → H x = 0)
    (hminus : ∀ x, δ x = -x → (H + 2 : Module.End K V) x = 0)
    {d : Aut (gammaDelta 48 Da)} (hd : ∀ x, forget Da_le_Db (d x) = forget Da_le_Db x)
    (hd1 : d ≠ 1) (hρd : ρ d = δ) :
    Analytic.genus (gammaDelta 48 Da) = 7 ∧ Nat.card (Aut (gammaDelta 48 Da)) = 32 ∧
      ∀ u : Aut (gammaDelta 48 Da), IsModular u := by
  obtain rfl := deck_eq hd hd1
  exact row22_of_commute fun u ↦ Table1Row21.Normality.commute_of_frobenius_equivariant 7
    (by norm_num) (-2) (by decide) G H (-δ) ρ σ deck13 hfaith heq hGH hGδ.neg_right
    hHδ.neg_right (by simpa using hq) (by rw [neg_sq]; exact hδ2)
    (fun x hx ↦ hplus x (by rw [LinearMap.neg_apply, neg_inj] at hx; exact hx))
    (fun x hx ↦ by
      have h := hminus x (by rw [LinearMap.neg_apply] at hx; exact neg_eq_iff_eq_neg.mp hx)
      simpa [sub_eq_add_neg] using h)
    (Or.inr (by rw [hρd, neg_neg])) u

/-- δ² = 1 on S₂(Γ_Δ(48)): ⟨13⟩² = ⟨169⟩ = ⟨25⟩ and 25 ∈ Δ. -/
theorem delta_sq : delta ^ 2 = 1 := by
  apply LinearMap.ext
  intro f
  apply resH_injective gamma1_le_row22
  rw [pow_two, mul_apply_eq_comp, delta, resH_diamondH, resH_diamondH, ← LinearMap.comp_apply,
    ← diamondOpCusp_mul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective (N := 48) (d13 * d13)
  have hmemD : (Gamma0Map 48).toHomUnits b ∈ Da := by
    rw [hb]
    exact L48.mem_Da_iff.mpr (by decide +kernel)
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta 48 Da := Subgroup.mem_map_of_mem _ hmemD
  have h := (mem_range_resH_iff gamma1_le_row22 row22_le_gamma0 _).mp ⟨f, rfl⟩ b hbH
  rw [hb] at h
  exact h

end
end Paper60.Table1Row22

#print axioms Paper60.Table1Row22.row22_of_frobenius_realization
#print axioms Paper60.Table1Row22.delta_sq
#print axioms Paper60.Table1Row22.T7X_plus
#print axioms Paper60.Table1Row22.T7X_minus
#print axioms Paper60.Table1Row22.row22_of_commute
