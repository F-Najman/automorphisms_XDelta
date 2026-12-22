import WeightedModuli

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weighted

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}

local notation "ΓΔ" => gammaDelta N Δ

local notation "G" => Analytic.projectiveGroup ΓΔ

local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

section Isogenies
variable {z w u : ℍ} {C : Submodule ℤ (EC z)}

def Isogeny.quotient (f : Isogeny Δ C w) : (EC z ⧸ C) ≃ₗ[ℤ] EC w :=
  (Submodule.quotEquivOfEq _ _ f.kernel.symm).trans
    (f.map.toIntLinearMap.quotKerEquivOfSurjective f.surjective)

theorem Isogeny.quotient_mk (f : Isogeny Δ C w) (x : EC z) :
    f.quotient (C.mkQ x) = f.map x := by
  change f.map.toIntLinearMap.quotKerEquivOfSurjective f.surjective
    (Submodule.quotEquivOfEq _ _ f.kernel.symm (Submodule.Quotient.mk x)) = _
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem Isogeny.quotient_marking (f : Isogeny Δ C w) :
    f.quotient '' (C.mkQ '' (marking Δ z).val) = (marking Δ w).val := by
  rw [Set.image_image]
  simp only [f.quotient_mk]
  exact f.marked

/-- Two quotient maps with the same kernel have rationally isomorphic marked targets.
The induced map is multiplication by the ratio of their scalars on the universal covers. -/
def Isogeny.compare (f : Isogeny Δ C w) (g : Isogeny Δ C u) : MarkedIso Δ w u := by
  let e := f.quotient.symm.trans g.quotient
  have he (x : EC z) : e (f.map x) = g.map x := by
    rw [← f.quotient_mk, ← g.quotient_mk]
    exact congrArg g.quotient (f.quotient.symm_apply_apply _)
  refine ⟨e, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := scalar_of_rational f.rational
    obtain ⟨b, hb⟩ := scalar_of_rational g.rational
    have hne := scalar_ne f.surjective ha
    apply rational_of_scalar _ (b/a)
    intro x
    change e (point w x) = _
    have hx : f.map (point z (x/a)) = point w x := by
      rw [ha, mul_div_cancel₀ _ hne]
    rw [← hx, he, hb]
    congr 1
    ring
  · rw [← f.marked, ← g.marked, Set.image_image]
    simp only [he]

def Isogeny.changeTarget (f : Isogeny Δ C w) (e : MarkedIso Δ w u) : Isogeny Δ C u := by
  let g := e.equiv.toLinearMap.toAddMonoidHom.comp f.map
  refine ⟨g, ?_, e.equiv.surjective.comp f.surjective, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := scalar_of_rational f.rational
    obtain ⟨b, hb⟩ := scalar_of_rational e.rational
    apply rational_of_scalar _ (b*a)
    intro x
    rw [AddMonoidHom.comp_apply, ha, hb, mul_assoc]
  · ext x
    change e.equiv (f.map x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.equiv.injective]
    exact show x ∈ f.map.toIntLinearMap.ker ↔ _ from by rw [f.kernel]
  · change (fun x => e.equiv (f.map x)) '' _ = _
    rw [← Set.image_image, f.marked, e.marked]

end Isogenies

/-- The identification of the summand (E/C, s_C) is independent of every
representative of the quotient. -/
theorem secondPoint_iff (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (z : ℍ) (C : Cyclic ℓ z) (w : ℍ) :
    secondPoint Δ hg z C = qG w ↔ Nonempty (Isogeny Δ C.val w) := by
  obtain ⟨u, hu, ⟨f⟩⟩ := secondPoint_spec (Δ := Δ) hg z C
  rw [hu, eq_iff_markedIso hs]
  exact ⟨fun ⟨e⟩ => ⟨f.changeTarget e⟩, fun ⟨g⟩ => ⟨f.compare g⟩⟩

/-- Intrinsic coefficient formula for the marked Hecke divisor. It counts kernels
once each, even if several distinct kernels yield isomorphic marked quotients. -/
theorem quotient_coefficient (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (z w : ℍ) :
    WeilDivisor.coeff (markedAnalyticHeckePointDivisor N Δ ℓ hg (qG z)) (qG w) =
      (Nat.card {C : Cyclic ℓ z // Nonempty (Isogeny Δ C.val w)} : ℤ) := by
  rw [weighted_coefficient hg hs]
  exact congrArg Nat.cast (Nat.card_congr
    (Equiv.subtypeEquivProp (funext fun C => propext (secondPoint_iff hg hs z C w))))

/-- The sum computed with arbitrary choices of quotient models. -/
theorem hecke_of_quotients (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (z : ℍ) (w : Cyclic ℓ z → ℍ) (hw : ∀ C, Nonempty (Isogeny Δ C.val (w C))) :
    markedAnalyticHeckePointDivisor N Δ ℓ hg (qG z) =
      ∑ᶠ C : Cyclic ℓ z, WeilDivisor.ofPoint (qG (w C)) := by
  rw [weighted_sum hg hs]
  congr 1
  funext C
  rw [(secondPoint_iff hg hs z C _).mpr (hw C)]

end Paper60.Weighted
