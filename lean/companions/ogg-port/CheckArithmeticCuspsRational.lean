import CheckArithmeticCusps37
import CheckDiamondDescent
import CheckCyclotomicDiamondTwist

/-! # Rational cusps and Remark 9.3

The coefficient action on the Fourier field fixes the place at infinity
and all of its diamond translates. At level 37 we label these places by
the zero fibre via Fricke. The order calculation takes place in the
Galois-fixed subgroup of the arithmetic Jacobian.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open AlgebraicCurve ModularCurve Paper60.OggHecke
open TauCeti.RiemannSurface TauCeti.AlgebraicGeometry
open Subgroup Subgroup.CompactifiedQuotient
open scoped Manifold MatrixGroups OnePoint UpperHalfPlane
noncomputable section

local notation "Qb" => AlgebraicClosure ℚ
local notation "Gal" => (Qb ≃ₐ[ℚ] Qb)
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "F" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "P" => Place Qb Fa

variable (ι : Qb →ₐ[ℚ] ℂ)

/-- The arithmetic point above the Fourier expansion at infinity. -/
def fourierInfinity : P :=
  cuspPlace N Δ ι (analyticCuspDatumInfty N Δ).cuspOrbit

theorem arithmeticPoint_fourierInfinity :
    arithmeticPoint N Δ ι (fourierInfinity N Δ ι) =
      ofCusp ((gammaDelta N Δ).cuspOrbitOfSL2Z 1) := by
  rw [fourierInfinity, arithmeticPoint_cuspPlace]
  simp only [cuspOrbitOfSL2Z, map_one, one_smul]
  rfl

theorem mem_fourierInfinity_iff (f : Fa) :
    f ∈ (fourierInfinity N Δ ι).toValuationSubring ↔
      0 ≤ (f : LaurentSeries Qb).orderTop := by
  rw [fourierInfinity, (arithmeticPoint_iff N Δ ι _ _).mp (arithmeticPoint_cuspPlace N Δ ι
    (analyticCuspDatumInfty N Δ).cuspOrbit) f, ← MeromorphicFunction.order_nonneg_iff,
    ← orderTop_laurentQExpansion]
  change 0 ≤ (analyticQExpansion N Δ (fourierMeromorphic N Δ ι f)).orderTop ↔ _
  rw [fourierMeromorphic_qExpansion]
  exact iff_of_eq (congrArg (fun y : WithTop ℤ => 0 ≤ y)
    (HahnSeries.orderTop_map_of_injective (f : LaurentSeries Qb)
      (g := ι.toRingHom) ι.injective))

theorem fourierInfinity_fixed (s : Gal) :
    arithmeticGalois F s • fourierInfinity N Δ ι = fourierInfinity N Δ ι := by
  apply Place.ext
  rw [SemilinearAut.smul_toValuationSubring]
  ext f
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    mem_fourierInfinity_iff, mem_fourierInfinity_iff]
  exact iff_of_eq (congrArg (fun y : WithTop ℤ => 0 ≤ y)
    (HahnSeries.orderTop_map_of_injective (f : LaurentSeries Qb)
      (g := (s⁻¹).toRingEquiv.toRingHom) (s⁻¹).injective))

/-- The effect of diamonds on geometric places in the Fourier normalization. -/
theorem arithmeticPoint_diamond (γ : CongruenceSubgroup.Gamma0 N) (v : P) :
    arithmeticPoint N Δ ι
      (SemilinearAut.ofAlgAut (arithmeticDiamond N Δ (gamma0UnitMap N γ)) • v) =
      analyticDiamond N Δ γ (arithmeticPoint N Δ ι v) := by
  let a := arithmeticDiamond N Δ (gamma0UnitMap N γ)
  apply (arithmeticPoint_iff N Δ ι _ _).mpr
  intro f
  have he : fourierMeromorphic N Δ ι (a⁻¹ f) =
      MeromorphicFunction.comapAlgEquiv (analyticDiamond N Δ γ) (fourierMeromorphic N Δ ι f) :=
    (analyticFourierEquiv N Δ).symm_apply_eq.mpr (analyticDiamond_descends N Δ ι γ _ rfl f)
  rw [SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, SemilinearAut.ofAlgAut_smul]
  rw [(arithmeticPoint_iff N Δ ι v _).mp rfl (a⁻¹ f), he, MeromorphicFunction.comapAlgEquiv_apply]

/-- Fixed places give a Galois-fixed divisor class, with FLT's action on JH. -/
theorem fixed_arithmeticDifference (v w : P) (s : Gal)
    (hv : arithmeticGalois F s • v = v) (hw : arithmeticGalois F s • w = w) :
    s • (Pic0.mk (arithmeticDifference N Δ v w) : JH N Δ) =
      Pic0.mk (arithmeticDifference N Δ v w) := by
  change arithmeticGalois F s • Pic0.mk (arithmeticDifference N Δ v w) = _
  rw [SemilinearAut.pic0_smul_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  change arithmeticGalois F s • (Finsupp.single v (1 : ℤ) - Finsupp.single w 1) = _
  rw [smul_sub, SemilinearAut.smul_single, SemilinearAut.smul_single, hv, hw]
  rfl

/-- The arithmetic Jacobian's subgroup of rational points in the Fourier model. -/
def rationalJH : AddSubgroup (JH N Δ) where
  carrier := {z | ∀ s : Gal, s • z = z}
  zero_mem' := fun _ => smul_zero _
  add_mem' := by
    intro x y hx hy s
    rw [smul_add, hx s, hy s]
  neg_mem' := by
    intro x hx s
    rw [smul_neg, hx s]

namespace Cusps37
open Paper60.Yang37

local notation "V" => Place Qb (xHFunctionFieldBar 37 delta37)
local notation "Y" => Analytic.Curve Level37.H

theorem markedInfinity_eq (i : I) (v : V)
    (hv : arithmeticPoint 37 delta37 ι v = downstairs .infinity i) :
    v = SemilinearAut.ofAlgAut (arithmeticDiamond 37 delta37
      (gamma0UnitMap 37 (diamondLift .infinity i))) • fourierInfinity 37 delta37 ι := by
  let γ := diamondLift .infinity i
  apply arithmeticPoint_injective 37 delta37 ι
  rw [hv, arithmeticPoint_diamond 37 delta37 ι γ, arithmeticPoint_fourierInfinity]
  exact (deck_baseCusp delta37 .infinity i).symm

/-- The three labels above 0 in the paper. -/
abbrev ZeroFibre := {x : Y // Level37.forgetful x = baseCusp ⊤ .zero}

theorem fricke_label (x : ZeroFibre) :
    ∃ i : I, frickeAut delta37 x.val = downstairs .infinity i := by
  obtain ⟨i,hi⟩ : ∃ i : I, x.val = downstairs .zero i := by
    rcases (downstairs_fibre .zero x.val).mp x.2 with h | h | h <;> exact ⟨_,h⟩
  exact ⟨i, by rw [hi]; exact fricke_marked_zero delta37 i⟩

theorem zeroPlace_exists (x : ZeroFibre) :
    ∃! v : V, arithmeticPoint 37 delta37 ι v = frickeAut delta37 x.val := by
  obtain ⟨i,hi⟩ := fricke_label x
  rw [hi]
  let c := (gammaDelta 37 delta37).cuspOrbitOfSL2Z (cuspMatrix .infinity i)
  have he : arithmeticPoint 37 delta37 ι (cuspPlace 37 delta37 ι c) =
      downstairs .infinity i := arithmeticPoint_cuspPlace _ _ _ _
  exact ⟨_, he, fun v hv => arithmeticPoint_injective _ _ ι (hv.trans he.symm)⟩

/-- Use Fricke to label the Fourier places by the zero fibre. -/
def zeroPlace (x : ZeroFibre) : V := (zeroPlace_exists ι x).exists.choose

theorem zeroPlace_spec (x : ZeroFibre) :
    arithmeticPoint 37 delta37 ι (zeroPlace ι x) = frickeAut delta37 x.val :=
  (zeroPlace_exists ι x).exists.choose_spec

theorem zeroPlace_independent (κ : Qb →ₐ[ℚ] ℂ) (x : ZeroFibre) :
    zeroPlace ι x = zeroPlace κ x := by
  obtain ⟨i,hi⟩ := fricke_label x
  rw [markedInfinity_eq ι i _ ((zeroPlace_spec ι x).trans hi),
      markedInfinity_eq κ i _ ((zeroPlace_spec κ x).trans hi)]
  congr 1
  apply Place.ext
  ext f
  rw [mem_fourierInfinity_iff, mem_fourierInfinity_iff]

theorem zeroPlace_fixed (x : ZeroFibre) (s : Gal) :
    arithmeticGalois (xHFunctionField 37 delta37) s • zeroPlace ι x = zeroPlace ι x := by
  obtain ⟨i,hi⟩ := fricke_label x
  rw [markedInfinity_eq ι i _ ((zeroPlace_spec ι x).trans hi), ← mul_smul,
    (arithmeticGalois_commutes_diamond 37 delta37 s _).eq, mul_smul, fourierInfinity_fixed]

theorem zeroPlace_above (x : ZeroFibre) :
    Above (zeroPlace ι x) (fourierInfinity 37 ⊤ ι) := by
  obtain ⟨i,hi⟩ := fricke_label x
  rw [above_iff ι, zeroPlace_spec, hi, forgetful_downstairs, arithmeticPoint_fourierInfinity]
  rfl

theorem zeroPlace_injective : Function.Injective (zeroPlace ι) := by
  intro x y he
  apply Subtype.ext
  apply (frickeAut delta37).injective
  exact (zeroPlace_spec ι x).symm.trans
    ((congrArg (arithmeticPoint 37 delta37 ι) he).trans (zeroPlace_spec ι y))

/-- Class of a pair of labelled cusps as a rational point of the Jacobian. -/
def rationalDifference (x y : ZeroFibre) : rationalJH 37 delta37 :=
  ⟨difference (zeroPlace ι x) (zeroPlace ι y), fun s =>
    fixed_arithmeticDifference 37 delta37 _ _ s (zeroPlace_fixed ι x s) (zeroPlace_fixed ι y s)⟩

/-- Remark 9.3 with the Fricke labelling of the arithmetic Fourier model. -/
theorem remark93_rational (x y : ZeroFibre) (hne : x ≠ y) :
    addOrderOf (rationalDifference ι x y) = 21 := by
  rw [← AddSubgroup.addOrderOf_coe]
  exact remark93 (fourierInfinity 37 ⊤ ι)
    ((isArithmeticCusp_iff 37 ⊤ ι _).mpr ⟨_, arithmeticPoint_cuspPlace _ _ _ _⟩)
    _ _ (zeroPlace_above ι x) (zeroPlace_above ι y) ((zeroPlace_injective ι).ne hne)

theorem zeroFibre_card : Nat.card ZeroFibre = 3 :=
  Level37.forgetful_card_fiber _

theorem rationalDifference_independent (κ : Qb →ₐ[ℚ] ℂ) (x y : ZeroFibre) :
    rationalDifference ι x y = rationalDifference κ x y := by
  apply Subtype.ext
  change difference (zeroPlace ι x) (zeroPlace ι y) =
    difference (zeroPlace κ x) (zeroPlace κ y)
  rw [zeroPlace_independent ι κ, zeroPlace_independent ι κ]

#print axioms fourierInfinity_fixed
#print axioms arithmeticPoint_diamond
#print axioms zeroPlace_spec
#print axioms zeroPlace_independent
#print axioms zeroPlace_fixed
#print axioms zeroFibre_card
#print axioms rationalDifference_independent
#print axioms remark93_rational

end Cusps37

end
end Paper60.OggPort
