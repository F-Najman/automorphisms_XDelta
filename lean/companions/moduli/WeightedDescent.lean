import WeightedScheme
import Theorems.Thm_ModularCurve_exists_algEquiv_intertwinesAlong_diamondAutHBar
import Theorems.Thm_AlgebraicCurve_SemilinearAut_correspondence_smul

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.OggHecke ModularCurve AlgebraicCurve
open Paper60.Arithmetic NeronModelInfra CategoryTheory
open P2MW.S_ModularCurve_galois_smul_genOpH_comm.ModularCurve.GaloisSmulGenOpHComm
noncomputable section

namespace Paper60.Weighted

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)
variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "Fa" => xHFunctionFieldBar N Δ
set_option quotPrecheck false
local notation "input" => (heckeDiamondInputsHAll N Δ).heckeInputsHAlong ℓ Fact.out

theorem native_diamond (d : (ZMod N)ˣ) (D : AlgebraicCurve.Divisor Qbar Fa) :
    native N ℓ Δ (SemilinearAut.ofAlgAut (arithmeticDiamond N Δ d) • D) =
      SemilinearAut.ofAlgAut (arithmeticDiamond N Δ d) • native N ℓ Δ D := by
  have := (input).snd.snd.snd.fst
  obtain ⟨τ, hτα, hτβ⟩ := exists_algEquiv_intertwinesAlong_diamondAutHBar N Δ ℓ d
  exact SemilinearAut.correspondence_smul (heckeBetaHBar Qbar N Δ ℓ)
    (heckeAlphaHBar Qbar N Δ ℓ) (input).snd.snd.fst (input).snd.fst hτβ hτα D

theorem native_galois (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar) (r : Gal)
    (D : AlgebraicCurve.Divisor Qbar Fa) :
    native N ℓ Δ (cyclotomicDiamondGalois N Δ κ r • D) =
      cyclotomicDiamondGalois N Δ κ r • native N ℓ Δ D := by
  have := (input).snd.snd.snd.fst
  simp only [cyclotomicDiamondGalois, MonoidHom.coe_mk, OneHom.coe_mk, mul_smul, native_diamond]
  exact congrArg (fun A : AlgebraicCurve.Divisor Qbar Fa =>
    SemilinearAut.ofAlgAut (arithmeticDiamond N Δ (levelCyclotomicCharacter N κ r)) • A)
    (SemilinearAut.correspondence_smul
      (g := arithmeticGalois (xHFunctionField N Δ) r)
      (g' := arithmeticGalois (xHTopFunctionFieldC ℚ N Δ (N * ℓ)) r)
      (heckeBetaHBar Qbar N Δ ℓ) (heckeAlphaHBar Qbar N Δ ℓ)
      (input).snd.snd.fst (input).snd.fst (intertwines_beta N Δ ℓ r) (intertwines_alpha N Δ ℓ r) D)

variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver base R.model.toBase

def act (r : Gal) (x : Pt) : Pt :=
  ⟨specAut r ≫ x.val, by rw [Category.assoc, x.property, specAut_base]⟩

/-- Equivariance on the entire divisor group of geometric points, cusps included. -/
theorem onPoints_galois (r : Gal) (D : Pt →₀ ℤ) :
    onPoints R ℓ (D.mapDomain (act R r)) = (onPoints R ℓ D).mapDomain (act R r) := by
  let g := cyclotomicDiamondGalois N Δ κ r
  let f := fun P : Place Qbar Fa => g • P
  have h : act R r ∘ R.points = R.points ∘ f := funext fun P =>
    Subtype.ext (R.points_galois r P).symm
  have h' : R.points.symm ∘ act R r = f ∘ R.points.symm := by
    funext x
    obtain ⟨P,rfl⟩ := R.points.surjective x
    have e : act R r (R.points P) = R.points (f P) := congrFun h P
    simp [e]
  have e := native_galois (ℓ := ℓ) κ r (D.mapDomain R.points.symm)
  simp only [SemilinearAut.divisor_smul_def] at e
  change Finsupp.mapDomain R.points (native N ℓ Δ
    (Finsupp.mapDomain R.points.symm (D.mapDomain (act R r)))) =
    Finsupp.mapDomain (act R r) (Finsupp.mapDomain R.points (native N ℓ Δ (D.mapDomain R.points.symm)))
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, h, h',
    Finsupp.mapDomain_comp, Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain R.points) e

end Paper60.Weighted
