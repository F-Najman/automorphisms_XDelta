import S5Galois

/-! Recover the analytic correspondence at all complex points from the
arithmetic one. Only the complement of the cusps and their preimages
is used in producing the infinite set of coincidences. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.Weighted
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.OneCorrespondence

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "X" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "Pa" => Place Qbar Fa
local notation "Sa" => SemilinearAut Qbar Fa
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))


variable (ι : Qbar →ₐ[ℚ] ℂ)
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local notation "ap" => arithmeticPoint N Δ ι

variable (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
local notation "D" => pointDivisor N ℓ Δ hg
local notation "δ" => SemilinearAut.ofAlgAut (arithmeticDiamond N Δ (primeDiamond hg))

include hs in
theorem unmarked_lift (P : Pa) (z : ℍ) (hz : ap P = qG z) :
    Finsupp.mapDomain ap (δ⁻¹ • native N ℓ Δ (Finsupp.single P 1)) = D (ap P) := by
  let γ := goodPrimeDiamondRepresentative N ℓ hg
  let d := analyticDiamond N Δ γ
  have he : ap ∘ (fun p : Pa => δ⁻¹ • p) = (d.symm : X → X) ∘ ap := by
    funext p
    apply (show Function.Injective (d : X → X) from d.injective)
    simp only [Function.comp_apply, Diffeomorph.apply_symm_apply]
    have h := arithmeticPoint_diamond N Δ ι γ (δ⁻¹ • p)
    rw [show gamma0UnitMap N γ = primeDiamond hg from
      goodPrimeDiamondRepresentative_label N ℓ hg, smul_inv_smul] at h
    exact h.symm
  rw [SemilinearAut.divisor_smul_def, ← Finsupp.mapDomain_comp, he,
    Finsupp.mapDomain_comp, native_analytic ι hg hs _ z hz, hz]
  have hid : (d.symm : X → X) ∘ (d : X → X) = id := funext d.symm_apply_apply
  change Finsupp.mapDomain d.symm (Finsupp.mapDomain d (D (qG z))) = D (qG z)
  rw [← Finsupp.mapDomain_comp, hid, Finsupp.mapDomain_id]

include hs in
theorem Step.interior {a : Ga} {σ : Gal} (h : Step ℓ κ σ a)
    (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    {u v : Analytic.Aut ΓΔ} (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v (arithmeticAutGaloisConj N Δ σ a))
    (P : Pa) (z w : ℍ) (hz : ap P = qG z) (hw : u (ap P) = qG w) :
    D (u (ap P)) = WeilDivisor.pushforward v (D (ap P)) := by
  have hc : δ⁻¹ * push (cyclotomicDiamondConj N Δ κ σ a) =
      push (arithmeticAutGaloisConj N Δ σ a) * δ⁻¹ := by
    simp only [push, cyclotomicDiamondConj, hσ, mul_inv_rev, inv_inv, map_mul, map_inv]
    group
  have ev : ap ∘ (fun Q : Pa => push (arithmeticAutGaloisConj N Δ σ a) • Q) =
      (v : X → X) ∘ ap := funext (point_push ι hv)
  rw [← point_push ι hu] at hw ⊢
  rw [← unmarked_lift ι hg hs _ w hw, h P, ← mul_smul, hc, mul_smul,
    SemilinearAut.divisor_smul_def, ← Finsupp.mapDomain_comp, ev, Finsupp.mapDomain_comp,
    unmarked_lift ι hg hs _ z hz]
  rfl

theorem interior_infinite (u : Analytic.Aut ΓΔ) :
    {x : X | (∃ P : Pa, ap P = x) ∧ (∃ z, x = qG z) ∧ ∃ w, u x = qG w}.Infinite := by
  let S : Set X := Set.range (ofCusp : (G).CuspOrbit → X)
  have hS : S.Finite := Set.finite_range _
  have hq (x : X) (hx : x ∉ S) : ∃ z, x = qG z := by
    cases x with
    | ofCusp c => exact (hx ⟨c,rfl⟩).elim
    | ofQuotient p =>
      obtain ⟨z,rfl⟩ := Quotient.exists_rep p
      exact ⟨z,rfl⟩
  let : Infinite Pa := Paper60.Specialization.infinite_places
    (intermediateFourierFieldGenerators N Δ).1
  have hi := Set.infinite_range_of_injective (arithmeticPoint_injective N Δ ι)
  apply (hi.sdiff (hS.union (hS.preimage (show Function.Injective (u : X → X) from u.injective).injOn))).mono
  intro x hx
  exact ⟨hx.1, hq x (fun h => hx.2 (.inl h)), hq _ (fun h => hx.2 (.inr h))⟩

include hs in
theorem Step.analytic {a : Ga} {σ : Gal} (h : Step ℓ κ σ a)
    (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    {u v : Analytic.Aut ΓΔ} (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v (arithmeticAutGaloisConj N Δ σ a)) (x : X) :
    D (u x) = WeilDivisor.pushforward v (D x) := by
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  let : CompactSpace (Analytic.Curve (sourceGroup N ℓ Δ)) :=
    (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  apply correspondence_divisor_of_infinite (firstProjection N ℓ Δ) (secondProjection N ℓ Δ hg) u v _ x
  apply (interior_infinite ι u).mono
  rintro _ ⟨⟨P,rfl⟩,⟨z,hz⟩,⟨w,hw⟩⟩
  have he := h.interior ι hg hs hσ hu hv P z w hz hw
  have hn : D (ap P) ≠ 0 := by
    intro hz'
    have hdeg := pointDivisor_degree N ℓ Δ hg hs (ap P)
    rw [hz',map_zero] at hdeg
    omega
  obtain ⟨y,hy⟩ := Finsupp.support_nonempty_iff.mpr hn
  refine ⟨y,hy,?_⟩
  change v y ∈ (D (u (ap P))).support
  rw [he, Finsupp.mem_support_iff, WeilDivisor.pushforward,
    Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_apply_of_injective (show Function.Injective (v : X → X) from v.injective)]
  exact Finsupp.mem_support_iff.mp hy

end Paper60.OneCorrespondence

