import CheckRibetArtin
import CheckRibetField
import Paper60.CMBridgeWork.RayQuotient

/-! # Finite fields of the actual CM character

The extension used at each precision is determined by the character and
the embedding of the CM field. The latter can be chosen separately for
the two conjugate characters. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.IdealCharacters
open HeckeRing.GL2 NumberField Ideal CMThetaForms TauCeti
open scoped NumberField Classical ModularForm

noncomputable section

namespace Ribet

local notation "ℚbar" => AlgebraicClosure ℚ

variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    [Algebra K ℚbar] [IsScalarTower ℚ K ℚbar]
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

/-- The fixed field of the kernel of reduction at radius ε. -/
def CutsOut (ψ : U →* kˣ) (ε : ℝ) (L : IntermediateField K ℚbar) : Prop :=
  ∀ s : U, (∀ z : L, s.val (z : ℚbar) = z) ↔ ‖(ψ s : k) - 1‖ < ε

variable {ι : ℂ ≃+* PadicAlgCl p} {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ}
    {g : Newform N 2} {ε : ℝ}

/-- The restriction map to the finite abelian field realizes precisely
the relation of congruence at the given precision. -/
theorem exists_cm_character_field (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(D : ℤ)) (hψ : Continuous ψ) (hε : 0 < ε) :
    ∃ (L : IntermediateField K ℚbar) (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L)
      (π : U →* (L ≃ₐ[K] L)), Function.Surjective π ∧
      (∀ s z, algebraMap L ℚbar (π s z) = s.val (algebraMap L ℚbar z)) ∧
      CutsOut hd κ ψ ε L ∧
      ∀ s t, π s = π t ↔ ‖(ψ s : k) - (ψ t : k)‖ < ε := by
  have : IsGalois K ℚbar := IsGalois.tower_top_of_isGalois ℚ K ℚbar
  let e := cmGalEquiv hK hD hd κ
  let φ := ψ.comp e.symm.toMulEquiv.toMonoidHom
  have hc : Continuous φ := hψ.comp e.symm.continuous_toFun
  obtain ⟨L, hfin, hab, he⟩ := exists_character_field φ hc hε
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := ℚbar) L
  let π := r.comp e.toMulEquiv.toMonoidHom
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective ℚbar
  have hπ (s : U) (z : L) : ((π s z : L) : ℚbar) = s.val (z : ℚbar) :=
    (AlgEquiv.restrictNormalHom_apply L (e s) z).trans (cmGalEquiv_apply hK hD hd κ _ _)
  have heq (s t : U) : π s = π t ↔ ‖(ψ s : k) - (ψ t : k)‖ < ε := by
    have h := he (e s) (e t)
    change π s = π t ↔ ‖(ψ (e.symm (e s)) : k) - (ψ (e.symm (e t)) : k)‖ < ε at h
    simpa only [e.symm_apply_apply] using h
  refine ⟨L, hfin, hab, π, hr.comp e.surjective, hπ, ?_, heq⟩
  intro s
  have h := heq s 1
  rw [map_one, map_one, Units.val_one] at h
  rw [← h]
  constructor
  · intro hs
    exact AlgEquiv.ext fun z ↦ Subtype.ext ((hπ s z).trans (hs z))
  · intro hs z
    rw [← hπ, hs]
    rfl

omit [NumberField K] [IsScalarTower ℚ K ℚbar] in
theorem CutsOut.fixed {L : IntermediateField K ℚbar} (h : CutsOut hd κ ψ ε L)
    (hε : 0 < ε) (s : U) (hs : ψ s = 1) (z : L) : s.val (z : ℚbar) = z :=
  (h s).mpr (by simpa only [hs, Units.val_one, sub_self, norm_zero] using hε) z

/-- Only the local conductor of the exact fixed field, and a comparison
of arithmetic Frobenius at primes outside NDp, are used. -/
theorem finiteArtinAt_of_conductor (hK : Module.finrank ℚ K = 2)
    (hD : discr K = -(D : ℤ)) (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    {Q : Ideal (𝓞 K)} (hε : 0 < ε)
    (hloc : ∀ (L : IntermediateField K ℚbar) [FiniteDimensional K L] [NumberField L]
      [IsAbelianGalois K L], CutsOut hd κ ψ ε L →
      ¬ Q ∣ (ClassFieldTheory.abelianConductor K L).finitePart ∧
      LevelExponentsAway D N p (ClassFieldTheory.abelianConductor K L).finitePart)
    (hfrob : ∀ (L : IntermediateField K ℚbar) [FiniteDimensional K L] [NumberField L]
      [IsAbelianGalois K L] (π : U →* (L ≃ₐ[K] L)),
      (∀ s z, algebraMap L ℚbar (π s z) = s.val (algebraMap L ℚbar z)) →
      ∃ l, FrobeniusLifts (span {((N * D * p : ℕ) : 𝓞 K)}) π ψ ι (weight hd κ ι ψ l)) :
    FiniteArtinAt D N p (span {((N * D * p : ℕ) : 𝓞 K)}) Q ψ ι (weight hd κ ι ψ) ε := by
  obtain ⟨L,hfin,hab,π,_,hπ,hfix,hq⟩ := exists_cm_character_field hd κ hK hD hg.continuous hε
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨l,hl⟩ := hfrob L π hπ
  exact ⟨L, inferInstance, inferInstance, inferInstance, hab, π, l,
    fun s t e ↦ ((hq s t).mp e).le, hl, hloc L hfix⟩

#print axioms exists_cm_character_field
#print axioms CutsOut.fixed
#print axioms finiteArtinAt_of_conductor

end Ribet
end
end Paper60.OggPort
