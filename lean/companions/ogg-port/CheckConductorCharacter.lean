import CheckSquarefreeQuadraticConductor
import CheckGeneralDescent

/-! # The finite order of a twist between arbitrary primitive Tate blocks

The determinants agree on the level cyclotomic kernel, so the scalar
character is quadratic on this subgroup. This suffices for continuity
to imply openness of the kernel, before any conductor calculation. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Representation
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  {hS : S.Finite}
variable (P : (a : IntermediateTateEigencharacters M H S p k) →
    IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)
local notation "I" => IntermediateTateEigencharacters M H S p k

theorem primitivePacket_det_on_level_kernel (a : I)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) (s : Gal) (hs : levelCyclotomicCharacter M κ s = 1) :
    LinearMap.det (A := k) (M := (P a).Space) ((P a).rep s) =
      algebraMap ℤ_[p] k (↑(cyclotomicCharacter ℚbar p s.toRingEquiv) : ℤ_[p]) := by
  let Q := P a
  have hd := oldformPrimitiveTate_det_eq_positiveDiamond H S p k Q.level_dvd
    Q.isPrimitive hS Q.trivialOnSubgroup Q.specialization κ s
  let d := (levelCyclotomicCharacter M κ s)⁻¹
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
    (primitivePacket M S Q.level_dvd Q.nebentypus Q.form)
  have hone : ev.rangeRestrict (MvPolynomial.X (.inr d)) = 1 := by
    apply Subtype.ext
    change ev (MvPolynomial.X (.inr d)) = 1
    rw [show ev (MvPolynomial.X (.inr d)) =
        primitivePacket M S Q.level_dvd Q.nebentypus Q.form (.inr d) by simp [ev]]
    exact Q.trivialOnSubgroup d (by simp [d, hs])
  change LinearMap.det (A := k) (M := Q.Space) (Q.rep s) =
    _ * Q.specialization (ev.rangeRestrict (MvPolynomial.X (.inr d))) at hd
  rwa [hone, map_one, mul_one] at hd

omit [CharZero k] [IsAlgClosed k] in
private theorem square_at_equal_det {V W : Type} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k Gal V) (σ : Representation k Gal W)
    (χ : Gal →* kˣ) (e : (scalarTwist ρ χ).Equiv σ)
    (hV : Module.finrank k V = 2) (s : Gal)
    (hd : LinearMap.det (σ s) = LinearMap.det (ρ s)) : χ s ^ 2 = 1 := by
  have he : e.toLinearEquiv.conj (scalarTwist ρ χ s) = σ s := by
    ext w
    have hw := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap s (e.symm w)
    change e ((scalarTwist ρ χ s) (e.symm w)) = σ s (e (e.symm w)) at hw
    change e ((scalarTwist ρ χ s) (e.symm w)) = σ s w
    simpa only [e.apply_symm_apply] using hw
  have h := LinearMap.det_conj (scalarTwist ρ χ s) e.toLinearEquiv
  change LinearMap.det (e.toLinearEquiv.conj (scalarTwist ρ χ s)) = _ at h
  rw [he, hd, scalarTwist_apply, LinearMap.det_smul, hV] at h
  have hn : LinearMap.det (ρ s) ≠ 0 := (((Group.isUnit s).map ρ).map LinearMap.det).ne_zero
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)

variable [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]

theorem isOpen_ker_of_packet_equiv (hc : Continuous (algebraMap ℤ_[p] k))
    (a b : I) (χ : Gal →* kˣ)
    (he : Nonempty (Representation.Equiv (V := (P a).Space) (W := (P b).Space)
      (scalarTwist (V := (P a).Space) (P a).rep χ) (P b).rep)) :
    IsOpen (χ.ker : Set Gal) := by
  obtain ⟨e⟩ := he
  let _ : AddCommGroup (P a).Space := Submodule.addCommGroup _
  let _ : AddCommGroup (P b).Space := Submodule.addCommGroup _
  let _ : FiniteDimensional k (P a).Space := Module.finite_of_finrank_pos
    (by rw [(P a).finrank_space]; decide)
  let _ : FiniteDimensional k (P b).Space := Module.finite_of_finrank_pos
    (by rw [(P b).finrank_space]; decide)
  let ba := Module.finBasisOfFinrankEq k (P a).Space (P a).finrank_space
  let bb := Module.finBasisOfFinrankEq k (P b).Space (P b).finrank_space
  have hχ : Continuous χ := continuous_scalarTwist_character_of_equiv (P b).rep (P a).rep
    χ e.symm bb ba
    (continuous_intermediateTateEigenmatrix (P b).level
      (H.map (ZMod.unitsMap (P b).level_dvd)) p k hc (oldformLowerOmissions M S)
      (P b).lowerEigencharacter (ι := Fin 2) bb)
    (continuous_intermediateTateEigenmatrix (P a).level
      (H.map (ZMod.unitsMap (P a).level_dvd)) p k hc (oldformLowerOmissions M S)
      (P a).lowerEigencharacter (ι := Fin 2) ba)
  let κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar := IsAlgClosed.lift
  let n := Fintype.card (ZMod M)ˣ
  refine isOpen_galoisCharacter_ker_of_finiteOrder χ (Units.continuous_val.comp hχ)
    (n * 2) (Nat.mul_pos Fintype.card_pos (by decide)) ?_
  intro s
  have hsn : levelCyclotomicCharacter M κ (s ^ n) = 1 := by
    rw [map_pow]
    simpa only [n, Nat.card_eq_fintype_card] using
      (show (levelCyclotomicCharacter M κ s) ^ Nat.card (ZMod M)ˣ = 1 from pow_card_eq_one')
  rw [pow_mul, ← map_pow]
  exact square_at_equal_det (V := (P a).Space) (W := (P b).Space)
    (P a).rep (P b).rep χ e (P a).finrank_space _ (by
      rw [primitivePacket_det_on_level_kernel P b κ _ hsn,
        primitivePacket_det_on_level_kernel P a κ _ hsn])

#print axioms primitivePacket_det_on_level_kernel
#print axioms isOpen_ker_of_packet_equiv

end
end Paper60.OggPort
