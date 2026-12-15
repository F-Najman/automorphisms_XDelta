import Paper60.Row48Hecke.Cover
import Paper60.Row48Hecke.Hecke13
import Paper60.Row48Hecke.Normality

/-! # Table 1, row 23: assembly from a Frobenius realization at 13

The remaining input is a faithful representation ρ of Aut(X) with a Frobenius-type operator G at
13 (for instance ⟨13⟩·Frob on a rational Tate module), equivariant up to an automorphism σ of
Aut(X), together with H and δ satisfying the identities below. The two δ-space identities are the
counterparts of `T13X_plus` and `T13X_minus` on S₂(Γ_Δ(48)); see `T13X_add_two` and `T13X_cube`.
No hypothesis on the base is needed: row 24 is proved (`Paper60.table1_row24_genus_full_aut`). -/

namespace Paper60.Row48Hecke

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

/-- **Table 1, row 23, from a Frobenius realization at 13.** X_Δ(48), Δ = ⟨−1, 25, 47⟩, has
genus 13 and exactly 64 automorphisms, all modular, if the Frobenius hypotheses hold for a
representation in which some nontrivial automorphism over the base acts as δ. -/
theorem row23_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (G H δ : Module.End K V) (ρ : Aut (gammaDelta 48 Da) →* Module.End K V)
    (σ : Aut (gammaDelta 48 Da) ≃* Aut (gammaDelta 48 Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 13 * δ = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → (H + 2 : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → (H * (H ^ 2 + 16) : Module.End K V) x = 0)
    {d : Aut (gammaDelta 48 Da)} (hd : ∀ x, forget Da_le_Db (d x) = forget Da_le_Db x)
    (hd1 : d ≠ 1) (hρd : ρ d = δ) :
    Analytic.genus (gammaDelta 48 Da) = 13 ∧ Nat.card (Aut (gammaDelta 48 Da)) = 64 ∧
      ∀ u : Aut (gammaDelta 48 Da), IsModular u := by
  obtain rfl := deck_eq hd hd1
  exact row23_of_commute fun u ↦ Normality.commute_of_frobenius_equivariant G H δ ρ σ deck13
    hfaith heq hGH hGδ hHδ hq hδ2 hplus hminus hρd u

/-- δ² = 1 on S₂(Γ_Δ(48)): ⟨13⟩² = ⟨25⟩ and 25 ∈ Δ. -/
theorem delta_sq : delta ^ 2 = 1 := by
  apply LinearMap.ext
  intro f
  apply resH_injective gamma1_le_row23
  rw [pow_two, mul_apply_eq_comp, delta, resH_diamondH,
    resH_diamondH, ← LinearMap.comp_apply,
    ← diamondOpCusp_mul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective (N := 48) (d13 * d13)
  have hmemD : (Gamma0Map 48).toHomUnits b ∈ Da := by
    rw [hb]
    exact L48a.mem_Da_iff.mpr (by decide +kernel)
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta 48 Da := Subgroup.mem_map_of_mem _ hmemD
  have h := (mem_range_resH_iff gamma1_le_row23 row23_le_gamma0 _).mp
    ⟨f, rfl⟩ b hbH
  rw [hb] at h
  exact h

/-- The cusp-form counterpart of `hplus`: (T₁₃ + 2) vanishes on δ = 1 in S₂(Γ_Δ(48)). -/
theorem T13X_add_two (f : SX) (hf : delta f = f) : (T13X + 2 : Module.End ℂ SX) f = 0 := by
  rw [LinearMap.add_apply, T13X_plus f hf]
  change (-2 : ℂ) • f + ((2 : ℕ) : Module.End ℂ SX) f = 0
  rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, ← add_smul]
  norm_num

/-- The cusp-form counterpart of `hminus`: T₁₃(T₁₃² + 16) vanishes on δ = −1 in S₂(Γ_Δ(48)). -/
theorem T13X_cube (f : SX) (hf : delta f = -f) :
    (T13X * (T13X ^ 2 + 16) : Module.End ℂ SX) f = 0 := by
  rw [mul_add, LinearMap.add_apply, pow_two, ← mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp,
    T13X_minus f hf]
  change (-16 : ℂ) • T13X f + (T13X * ((16 : ℕ) : Module.End ℂ SX)) f = 0
  rw [mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
    Nat.cast_ofNat, ← add_smul]
  norm_num

end
end Paper60.Row48Hecke

#print axioms Paper60.Row48Hecke.row23_of_frobenius_realization
#print axioms Paper60.Row48Hecke.delta_sq
#print axioms Paper60.Row48Hecke.T13X_add_two
#print axioms Paper60.Row48Hecke.T13X_cube
#print axioms Paper60.Row48Hecke.T13X_plus
#print axioms Paper60.Row48Hecke.T13X_minus
#print axioms Paper60.Row48Hecke.row23_of_commute
