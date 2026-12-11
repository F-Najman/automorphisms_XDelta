import CheckGaloisCharacterCyclotomicConductor
import CheckPrimitiveNewformRepresentationTauCetiTwist
import Paper60.SectionThreeNewformConductors

/-! A Dirichlet conductor bound gives the exact cyclotomic kernel
inclusion used by the non-CM Jacobian realization. -/

set_option autoImplicit false

namespace Paper60.OggPort

open IsDedekindDomain
open scoped NumberField

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable {N M : ℕ} [NeZero N] [NeZero M]
variable {k : Type} [Field k] (ι : ℂ →+* k)
variable (κN : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
variable (κM : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

/-- The specialized Dirichlet character is trivial on the paper's
cyclotomic kernel when its conductor divides the ambient level. -/
theorem levelCyclotomicCharacter_ker_le_of_dirichlet_conductor_dvd
    (ψ : DirichletCharacter ℂ M) (hψ : ψ.conductor ∣ N) :
    (levelCyclotomicCharacter N κN).ker ≤ (dirichletGaloisCharacter ψ ι κM).ker := by
  let c := ψ.conductor
  let hcm : c ∣ M := ψ.conductor_dvd_level
  let : NeZero c := ⟨ψ.conductor_ne_zero⟩
  let κc : CyclotomicField c ℚ →ₐ[ℚ] ℚbar := IsAlgClosed.lift
  intro s hs
  have hN : levelCyclotomicCharacter N κN s = 1 := MonoidHom.mem_ker.mp hs
  have hm := DFunLike.congr_fun (levelCyclotomicCharacter_unitsMap hcm κc κM) s
  have hn := DFunLike.congr_fun (levelCyclotomicCharacter_unitsMap hψ κc κN) s
  simp only [MonoidHom.comp_apply] at hm hn
  have hc : ZMod.unitsMap hcm (levelCyclotomicCharacter M κM s) = 1 := by
    rw [hm, ← hn, hN, map_one]
  rw [MonoidHom.mem_ker]
  change Units.map ι.toMonoidHom (ψ.toUnitHom (levelCyclotomicCharacter M κM s)) = 1
  have hunit := congrArg MulChar.toUnitHom ψ.changeLevel_primitiveCharacter
  rw [DirichletCharacter.changeLevel_toUnitHom] at hunit
  rw [← hunit, MonoidHom.comp_apply, hc, map_one, map_one]

/-- The verified odd-order conductor argument applies directly to the
cyclotomic kernel in the normalized arithmetic Tate realization. -/
theorem levelCyclotomicCharacter_ker_le_of_odd_order_primitiveTwist
    {L : ℕ} [NeZero L] {w : ℤ} (f : HeckeRing.GL2.Newform L w)
    (ψ : DirichletCharacter ℂ M) (hodd : Odd (orderOf ψ))
    (hL : L ∣ N) (hTwist : f.primitiveTwistLevel ψ ∣ N) :
    (levelCyclotomicCharacter N κN).ker ≤ (dirichletGaloisCharacter ψ ι κM).ker :=
  levelCyclotomicCharacter_ker_le_of_dirichlet_conductor_dvd ι κN κM ψ
    (Paper60.twist_character_conductor_dvd_of_odd_order f ψ hodd hL hTwist)


/-- The compatible Weil–Deligne conductor models give the kernel inclusion
for the specialized Galois twist, with no restriction on the character order. -/
theorem levelCyclotomicCharacter_ker_le_of_local_newformTwist
    {L : ℕ} [NeZero L] {w : ℤ} (f : HeckeRing.GL2.Newform L w)
    (ψ : DirichletCharacter ℂ M) (hL : L ∣ N) (hTwist : f.primitiveTwistLevel ψ ∣ N)
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {M} ℚ F]
    [IsAbelianGalois ℚ F]
    (hLocal : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 F))
      [w.asIdeal.LiesOver v.asIdeal],
      Paper60.HasLocalNewformTwistRealization F v w ψ L (f.primitiveTwistLevel ψ)) :
    (levelCyclotomicCharacter N κN).ker ≤ (dirichletGaloisCharacter ψ ι κM).ker :=
  levelCyclotomicCharacter_ker_le_of_dirichlet_conductor_dvd ι κN κM ψ
    (Paper60.twist_character_conductor_dvd_of_local_weilDeligne F f ψ hL hTwist hLocal).1

#print axioms levelCyclotomicCharacter_ker_le_of_local_newformTwist

#print axioms levelCyclotomicCharacter_ker_le_of_dirichlet_conductor_dvd
#print axioms levelCyclotomicCharacter_ker_le_of_odd_order_primitiveTwist

end
end Paper60.OggPort
