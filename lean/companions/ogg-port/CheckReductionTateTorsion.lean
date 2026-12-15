import CheckGoodModels
import Theorems.Thm_GaloisRep_isPrincipalIdealRing_ratLocalizedAt
import Theorems.Thm_GaloisRep_ratLocalizedAt_isUnit_iff
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul_of_isUnit
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_torsion_of_isFinite_of_flat
import Theorems.Thm_ValuationSubring_exists_ringHom_comp_eq_of_moduleFinite_of_flat
import Theorems.Thm_ModularCurve_surjOn_reductionQExpModL_gammaH_torsion_pow

/-!
# Lifting torsion on the good model in §8

For n prime to the residue characteristic the kernel of multiplication by n on
the abelian scheme is finite flat. Lift the corresponding point of its Hopf
algebra and compare the two fibres via uniqueness of the integral extension.
We use the pointwise torsion criterion from FLT's proof for powers of the
residue characteristic. The same model works for every n.
-/

set_option autoImplicit false

namespace Paper60.Specialization

open AlgebraicCurve ModularCurve IsLocalRing
open CategoryTheory AlgebraicGeometry GoodReductionJacobian
open Paper60.OggPort.GoodReduction
open P2MW.S_ModularCurve_surjOn_reductionQExpModL_gammaH_torsion_pow.ModularCurve.SurjOnTorsionQExpGlue

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "sp(" i ")" => Spec.map (CommRingCat.ofHom (i))

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N)
  (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime ℓ)

local notation "Γ" => CohCarrier.GammaH N Δ
local notation "k" => ResidueField A
local notation "Jₛ" => Pic0 k (qExpFunctionFieldC k Γ)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 800000 in
include hℓ hA in
/-- Specialization of the intermediate Jacobian is a bijection on n-torsion
when ℓ divides neither n nor the level. -/
theorem reduction_bijOn_torsion (n : ℕ) (hn : ¬ ℓ ∣ n) :
    Set.BijOn (reductionQExpModL A Γ) {x : JH N Δ | n • x = 0} {y : Jₛ | n • y = 0} := by
  refine ⟨fun x hx => ?_,
    OggAudit.reductionQExpModL_gammaH_injOn_nsmul_eq_zero N Δ hℓ A hA n hn, ?_⟩
  · change n • reductionQExpModL A Γ x = 0
    rw [← map_nsmul, show n • x = 0 from hx, map_zero]
  intro y hy
  obtain ⟨D⟩ := models_nonempty N Δ ℓ hℓ
  let S := D.specialize A hA
  let L := D.jac.law
  have : IsPrincipalIdealRing (R ℓ) := GaloisRep.isPrincipalIdealRing_ratLocalizedAt ℓ
  have hunit : IsUnit (n : R ℓ) := by
    rw [GaloisRep.ratLocalizedAt.isUnit_iff (Fact.out : ℓ.Prime)]
    simpa [R] using hn
  obtain ⟨hfin, hflat⟩ := L.isFinite_and_flat_schemeNsmul_of_isUnit
    D.jac.abelian D.jac.comm n hunit
  obtain ⟨H, _, _, hH, hflatH, -, e, -, hnat⟩ :=
    L.exists_hopfAlgebra_torsion_of_isFinite_of_flat D.jac.comm n hfin hflat
  let : Algebra (R ℓ) ↥A := S.ρ.toAlgebra
  let : Algebra (R ℓ) k := ((residue ↥A).comp S.ρ).toAlgebra
  let i : ↥A →ₐ[R ℓ] ℚbar :=
    { A.subtype with commutes' := fun r => RingHom.congr_fun S.overBase r }
  let π : ↥A →ₐ[R ℓ] k := { residue ↥A with commutes' := fun _ => rfl }
  have hy' : S.pts y ∈ L.torsionSubset _ n :=
    (pts_mem_torsionSubset_iff L _ S.pts S.add n y).mpr hy
  let φ := (e k).symm ⟨S.pts y, hy'⟩
  obtain ⟨ψ₀, hψ₀, hπ⟩ :=
    ValuationSubring.exists_ringHom_comp_eq_of_moduleFinite_of_flat
      (R := R ℓ) (B := H) A (residue ↥A) residue_surjective
      φ.ofConv.toRingHom (RingHom.ext fun r => φ.ofConv.commutes r)
  let ψ : H →ₐ[R ℓ] ↥A := { ψ₀ with commutes' := fun r => RingHom.congr_fun hψ₀ r }
  have hψ : WithConv.toConv (π.comp ψ) = φ :=
    WithConv.ext (AlgHom.ext fun b => RingHom.congr_fun hπ b)
  let a := e ↥A (WithConv.toConv ψ)
  have hs : (S.pts y).1 = sp(residue ↥A) ≫ a.1.1 := by
    have hh := hnat ↥A k π (WithConv.toConv ψ)
    rw [WithConv.ofConv_toConv, hψ, show e k φ = ⟨S.pts y, hy'⟩ from
      Equiv.apply_symm_apply _ _] at hh
    exact hh
  let b := e ℚbar (WithConv.toConv (i.comp ψ))
  have hg : b.1.1 = sp(A.subtype) ≫ a.1.1 :=
    hnat ↥A ℚbar i (WithConv.toConv ψ)
  let z := D.jac.pts.symm b.1
  have hz : D.jac.pts z = b.1 := Equiv.apply_symm_apply _ _
  refine ⟨z, (pts_mem_torsionSubset_iff L _ D.jac.pts D.jac.add n z).mp ?_, ?_⟩
  · rw [hz]
    exact b.2
  obtain ⟨a', ha', hs'⟩ := S.lift z
  have he : a' = a.1 := (unique_extension D.jac.abelian.proper S.ρ S.overBase
    (D.jac.pts z)).unique ha' (by rw [hz]; exact hg.symm)
  exact S.pts.injective (Subtype.ext (hs'.symm.trans (he ▸ hs.symm)))

#print axioms reduction_bijOn_torsion

end Paper60.Specialization
