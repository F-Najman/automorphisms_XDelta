import Paper60.OpusFour.Row29.Cover
import Paper60.OpusFour.Row29.Hecke
import Paper60.OpusFour.Separation

/-! # Table 1, row 29: assembly from a Frobenius realization at 13

X = X_Δ(60), Δ = ⟨−1, 43, 11⟩ = ker (60/·), genus 15, a ramified double cover of X₀(60).

The remaining inputs are

* a faithful representation ρ of Aut(X) with a Frobenius-type operator G at 13 (for instance
  Frobenius on a rational Tate module), equivariant up to an automorphism σ of Aut(X), and
  commuting operators H and δ with `G² − HG + 13δ = 0` (Eichler–Shimura; ⟨13⟩ = δ since
  13 ∉ Δ), `δ² = 1`, `H² = 4` on δ = 1 and `H = 0` on δ = −1, where some nontrivial automorphism
  over X₀(60) acts as δ;
* the base: every automorphism of X₀(60) is modular.

The two eigenspace identities are the operator forms of `T13X_plus` and `T13X_minus`, proved on
S₂(Γ_Δ(60)) in `Hecke`. Transferring them to the Tate module (`DiamondCompare.realize` in the
FLT companion) and the base hypothesis are not done here. -/

namespace Paper60.OpusFour.Row29

open Analytic ClaudeWork.DescentModular Yang37.Descent
open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.X0Batch
open scoped MatrixGroups

noncomputable section

local instance : CompactSpace DimX.XX :=
  (gammaDelta 60 Da).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType DimX.XX :=
  (gammaDelta 60 Da).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

instance finiteFieldAut : Finite (MeromorphicFunction DimX.XX ≃ₐ[ℂ] MeromorphicFunction DimX.XX) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
    (by rw [DimX.k_genus]; decide)

instance finiteAut : Finite (Aut (gammaDelta 60 Da)) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := DimX.XX) (Y := DimX.XX)).injective

/-- **Table 1, row 29, from a Frobenius realization at 13 and the base.** X_Δ(60),
Δ = ⟨−1, 43, 11⟩, has genus 15 and exactly 16 automorphisms, all modular, if every automorphism
of X₀(60) is modular and the Frobenius hypotheses hold for a representation in which some
nontrivial automorphism over X₀(60) acts as δ. -/
theorem row29_of_frobenius_realization {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (hbase : ∀ v : Aut (gammaDelta 60 ⊤), IsModular v)
    (G H δ : Module.End K V) (ρ : Aut (gammaDelta 60 Da) →* Module.End K V)
    (σ : Aut (gammaDelta 60 Da) ≃* Aut (gammaDelta 60 Da))
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 13 * δ = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → (H ^ 2 - 4 : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → H x = 0)
    {d : Aut (gammaDelta 60 Da)} (hd : ∀ x, forget Da_le_Db (d x) = forget Da_le_Db x)
    (hd1 : d ≠ 1) (hρd : ρ d = δ) :
    Analytic.genus (gammaDelta 60 Da) = 15 ∧ Nat.card (Aut (gammaDelta 60 Da)) = 16 ∧
      ∀ u : Aut (gammaDelta 60 Da), IsModular u := by
  obtain rfl := deck_eq hd hd1
  exact row29_of_commute hbase fun u ↦ Separation.row29_commute G H δ ρ σ deck13 hfaith heq
    hGH hGδ hHδ hq hδ2 hminus hplus (Or.inl hρd) u

/-- δ² = 1 on S₂(Γ_Δ(60)): ⟨13⟩² = ⟨169⟩ = ⟨49⟩ and 49 ∈ Δ. -/
theorem delta_sq : delta ^ 2 = 1 := by
  apply LinearMap.ext
  intro f
  apply resH_injective gamma1_le_row29
  rw [pow_two, mul_apply_eq_comp, delta, resH_diamondH, resH_diamondH, ← LinearMap.comp_apply,
    ← diamondOpCusp_mul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective (N := 60) (d13 * d13)
  have hmemD : (Gamma0Map 60).toHomUnits b ∈ Da := by
    rw [hb]
    exact Ramified60.mem_Da_iff.mpr (by decide +kernel)
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta 60 Da := Subgroup.mem_map_of_mem _ hmemD
  have h := (mem_range_resH_iff gamma1_le_row29 row29_le_gamma0 _).mp ⟨f, rfl⟩ b hbH
  rw [hb] at h
  exact h

/-- **The cusp-form identities at 13, on the δ-eigenspaces of S₂(Γ_Δ(60)).** -/
theorem hecke13 :
    (∀ f : SX, delta f = f → T13X (T13X f) = (4 : ℂ) • f) ∧
      (∀ f : SX, delta f = -f → T13X f = 0) :=
  ⟨T13X_plus, T13X_minus⟩

end
end Paper60.OpusFour.Row29

#print axioms Paper60.OpusFour.Row29.row29_of_frobenius_realization
#print axioms Paper60.OpusFour.Row29.delta_sq
#print axioms Paper60.OpusFour.Row29.hecke13
#print axioms Paper60.OpusFour.Row29.row29_of_commute
