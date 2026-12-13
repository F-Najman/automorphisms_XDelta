import Mathlib
import TauCeti.LinearAlgebra.End.Adjugate
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-! # The rank-two restriction in the converse of Proposition 6.1

If trace vanishes outside a proper subgroup, conjugation by any element
outside acts on the restricted image by the adjugate. Since the adjugate
reverses products, this image is abelian. The resulting character supplies
both Frobenius roots at split primes and their determinant at inert primes.
This argument needs no irreducibility theorem.
-/

namespace Paper60.CMBridgeWork.RibetRestriction
open LinearMap
noncomputable section

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : G →* Module.End k V} {H : Subgroup G}

/-- Vanishing of the trace on the nontrivial coset. -/
def VanishesOff (ρ : G →* Module.End k V) (H : Subgroup G) : Prop :=
  ∀ s : G, s ∉ H → trace k V (ρ s) = 0

theorem conjugation (h₂ : Module.finrank k V = 2) (hz : VanishesOff ρ H)
    {t : G} (ht : t ∉ H) {s : G} (hs : s ∈ H) :
    ρ (t * s * t⁻¹) = trace k V (ρ s) • 1 - ρ s := by
  have hts : t * s ∉ H := fun h ↦ ht (by simpa using H.mul_mem h (H.inv_mem hs))
  have e := trace_mul_smul_one_sub_mul_of_finrank_eq_two h₂ (ρ t) (ρ s)
  rw [← map_mul, hz _ hts, hz _ ht, zero_smul, zero_sub, zero_sub, mul_neg, neg_inj] at e
  rw [map_mul, e, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem commute (h₂ : Module.finrank k V = 2) (hz : VanishesOff ρ H)
    {t : G} (ht : t ∉ H) (a b : H) : Commute (ρ a) (ρ b) := by
  have h := trace_mul_smul_one_sub_mul_of_finrank_eq_two h₂ (ρ a) (ρ b)
  rw [← map_mul, ← conjugation h₂ hz ht (H.mul_mem a.property b.property),
    ← conjugation h₂ hz ht a.property, ← conjugation h₂ hz ht b.property, ← map_mul] at h
  have e := congrArg (fun A ↦ ρ t⁻¹ * A * ρ t) h
  simp only [← map_mul] at e
  group at e
  exact (map_mul ρ _ _).symm.trans (e.trans (map_mul ρ _ _))

/-- The selected character acts on a nonzero vector. -/
def OnLine (ρ : G →* Module.End k V) (H : Subgroup G) (ψ : H →* kˣ) : Prop :=
  ∃ v : V, v ≠ 0 ∧ ∀ h : H, ρ h v = (ψ h : k) • v

theorem exists_character [IsAlgClosed k] (h₂ : Module.finrank k V = 2)
    (hz : VanishesOff ρ H) {t : G} (ht : t ∉ H) :
    ∃ ψ : H →* kˣ, OnLine ρ H ψ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [h₂]; decide : 0 < Module.finrank k V)
  exact TauCeti.exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed
    (ρ.comp H.subtype) (fun a b _ ↦ commute h₂ hz ht a b)

theorem OnLine.split {ψ : H →* kˣ} (hv : OnLine ρ H ψ)
    (h₂ : Module.finrank k V = 2) (hz : VanishesOff ρ H)
    {t : G} (ht : t ∉ H) (s : H) (hs : t * s.val * t⁻¹ ∈ H) :
    trace k V (ρ s) = (ψ s : k) + (ψ ⟨_,hs⟩ : k) ∧
    LinearMap.det (ρ s) = (ψ s : k) * (ψ ⟨_,hs⟩ : k) := by
  obtain ⟨v,hv,hv'⟩ := hv
  let r : H := ⟨_,hs⟩
  have er : ρ r = trace k V (ρ s) • 1 - ρ s := conjugation h₂ hz ht s.property
  have hs' : ρ s + ρ r = trace k V (ρ s) • 1 := by rw [er,add_sub_cancel]
  have hm : ρ r * ρ s = LinearMap.det (ρ s) • 1 := by
    rw [er,trace_smul_one_sub_mul_self_of_finrank_eq_two h₂]
  constructor
  · apply smul_left_injective k hv
    dsimp only
    rw [add_smul, ← hv', ← hv']
    exact (LinearMap.congr_fun hs' v).symm
  · apply smul_left_injective k hv
    dsimp only
    rw [mul_smul, ← hv', ← map_smul, ← hv']
    exact (LinearMap.congr_fun hm v).symm

theorem OnLine.inert {ψ : H →* kˣ} (hv : OnLine ρ H ψ)
    (h₂ : Module.finrank k V = 2) (hz : VanishesOff ρ H)
    {s : G} (hs : s ∉ H) (hs₂ : s * s ∈ H) :
    trace k V (ρ s) = 0 ∧ LinearMap.det (ρ s) = -(ψ ⟨_,hs₂⟩ : k) := by
  obtain ⟨v,hv,hv'⟩ := hv
  have e := trace_smul_one_sub_mul_self_of_finrank_eq_two h₂ (ρ s)
  rw [hz s hs,zero_smul,zero_sub,neg_mul,← map_mul] at e
  refine ⟨hz s hs,smul_left_injective k hv ?_⟩
  dsimp only
  rw [neg_smul, ← hv']
  exact (LinearMap.congr_fun e v).symm

omit [FiniteDimensional k V] in
/-- Matrix continuity is sufficient, including on an abstract Tate quotient
which need not carry its own topology. -/
theorem OnLine.continuous [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace k] [IsTopologicalRing k] {ψ : H →* kˣ}
    (hv : OnLine ρ H ψ) (b : Module.Basis (Fin 2) k V)
    (hc : Continuous (fun g ↦ LinearMap.toMatrix b b (ρ g))) : Continuous ψ := by
  obtain ⟨v,hv,he⟩ := hv
  obtain ⟨i,hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra! h
    exact hv (b.repr.injective (by ext j; simp [h]))
  have h : Continuous (fun s : H ↦ (ψ s : k)) := by
    have hu : Continuous (fun s : H ↦
        (LinearMap.toMatrix b b (ρ s.val)).mulVec (b.repr v) i) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ ↦
        ((hc.comp continuous_subtypeVal).matrix_elem i j).mul continuous_const
    refine (hu.mul (continuous_const (y := (b.repr v i)⁻¹))).congr fun s ↦ ?_
    simp only [Pi.mul_apply]
    rw [LinearMap.toMatrix_mulVec_repr,he,map_smul,Finsupp.smul_apply,smul_eq_mul,
      mul_assoc,mul_inv_cancel₀ hi,mul_one]
  have hi' := h.comp (continuous_inv : Continuous (Inv.inv : H → H))
  change Continuous (fun g : H ↦ (ψ g⁻¹ : k)) at hi'
  simp only [map_inv] at hi'
  exact Units.continuous_iff.mpr ⟨h,hi'⟩

end
end Paper60.CMBridgeWork.RibetRestriction
