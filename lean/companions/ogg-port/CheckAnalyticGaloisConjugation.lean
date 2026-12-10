import CheckAnalyticFrobenius
import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit false

/-! Galois conjugation of geometric Fourier-field automorphisms and its action on the
compact analytic Tate module. -/

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve Paper60.OggHecke Paper60.GonalityBridge
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

section Semilinear

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private def conjugateAlgAut (g : SemilinearAut k F) (a : F ≃ₐ[k] F) : F ≃ₐ[k] F where
  toRingEquiv := ((SemilinearAut.toRingAut g⁻¹).trans a.toRingEquiv).trans (SemilinearAut.toRingAut g)
  commutes' t := by
    change g • a (g⁻¹ • algebraMap k F t) = algebraMap k F t
    rw [SemilinearAut.smul_algebraMap, a.commutes, SemilinearAut.smul_algebraMap,
      SemilinearAut.baseAut_inv, RingEquiv.apply_symm_apply]

private theorem ofAlgAut_conjugateAlgAut (g : SemilinearAut k F) (a : F ≃ₐ[k] F) :
    SemilinearAut.ofAlgAut (conjugateAlgAut g a) = g * SemilinearAut.ofAlgAut a * g⁻¹ := by
  apply Subtype.ext
  apply Prod.ext
  · ext x
    rfl
  · change SemilinearAut.baseAut (SemilinearAut.ofAlgAut (conjugateAlgAut g a)) =
      SemilinearAut.baseAut (g * SemilinearAut.ofAlgAut a * g⁻¹)
    simp only [SemilinearAut.baseAut_ofAlgAut, SemilinearAut.baseAut_mul,
      SemilinearAut.baseAut_inv, mul_one]
    exact (mul_inv_cancel _).symm

end Semilinear

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "XΔ" => Analytic.Curve (gammaDelta N Δ)
local notation "K" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Fc" => laurentBaseChange ℂ K
local notation "Jₐ" => JH N Δ
local notation "Jₓ" => AnalyticPicZero XΔ

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Twist an arithmetic function-field automorphism by the actual coefficient Galois action. -/
def arithmeticAutGaloisConj (s : ℚbar ≃ₐ[ℚ] ℚbar) (a : Fa ≃ₐ[ℚbar] Fa) : Fa ≃ₐ[ℚbar] Fa :=
  conjugateAlgAut (arithmeticGalois K s) a

omit [NeZero N] in
theorem arithmeticAutGaloisConj_semilinear (s : ℚbar ≃ₐ[ℚ] ℚbar) (a : Fa ≃ₐ[ℚbar] Fa) :
    SemilinearAut.ofAlgAut (arithmeticAutGaloisConj N Δ s a) =
      arithmeticGalois K s * SemilinearAut.ofAlgAut a * (arithmeticGalois K s)⁻¹ :=
  ofAlgAut_conjugateAlgAut _ _

omit [NeZero N] in
theorem arithmeticAutGaloisConj_inv_cancel (s : ℚbar ≃ₐ[ℚ] ℚbar) (a : Fa ≃ₐ[ℚbar] Fa) :
    arithmeticAutGaloisConj N Δ s⁻¹ (arithmeticAutGaloisConj N Δ s a) = a := by
  have h : Function.Injective
      (SemilinearAut.ofAlgAut : (Fa ≃ₐ[ℚbar] Fa) →* SemilinearAut ℚbar Fa) := by
    intro f g hfg
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun h => SemilinearAut.toRingAut h x) hfg
  apply h
  rw [arithmeticAutGaloisConj_semilinear, arithmeticAutGaloisConj_semilinear, map_inv]
  group

omit [NeZero N] in
/-- Conjugation on the geometric Picard action is induced by coefficient conjugation on the
function field. The geometric pushforward uses the inverse of pullback. -/
theorem arithmeticAutGaloisConj_picard (s : ℚbar ≃ₐ[ℚ] ℚbar) (a : Fa ≃ₐ[ℚbar] Fa) (x : Jₐ) :
    s • (a⁻¹ • x) = (arithmeticAutGaloisConj N Δ s a)⁻¹ • (s • x) := by
  let g := arithmeticGalois K s
  change g • (SemilinearAut.ofAlgAut a⁻¹ • x) =
    SemilinearAut.ofAlgAut (arithmeticAutGaloisConj N Δ s a)⁻¹ • (g • x)
  rw [← mul_smul, ← mul_smul, map_inv, map_inv, arithmeticAutGaloisConj_semilinear]
  congr 1
  change g * (SemilinearAut.ofAlgAut a)⁻¹ =
    (g * SemilinearAut.ofAlgAut a * g⁻¹)⁻¹ * g
  group

/-- An arithmetic geometric pullback descends the biholomorphism if its scalar extension is
the pullback of that biholomorphism on the canonical analytic Fourier field. -/
def AnalyticAutDescends (ι : ℚbar →ₐ[ℚ] ℂ)
    (u : Analytic.Aut (gammaDelta N Δ)) (a : Fa ≃ₐ[ℚbar] Fa) : Prop :=
  ∀ x : Fa, complexFourierEmbedding ι K (a x) =
    analyticFourierEquiv N Δ (MeromorphicFunction.comapAlgEquiv u
      ((analyticFourierEquiv N Δ).symm (complexFourierEmbedding ι K x)))

/-- Pullback by the analytic automorphism, transported to the native complex Fourier field. -/
def analyticAutComplex (u : Analytic.Aut (gammaDelta N Δ)) : Fc ≃ₐ[ℂ] Fc :=
  (analyticFourierEquiv N Δ).symm.trans
    ((MeromorphicFunction.comapAlgEquiv u).trans (analyticFourierEquiv N Δ))

private theorem analyticAutDescends_inv (ι : ℚbar →ₐ[ℚ] ℂ)
    (u : Analytic.Aut (gammaDelta N Δ)) (a : Fa ≃ₐ[ℚbar] Fa)
    (h : AnalyticAutDescends N Δ ι u a) (x : Fa) :
    complexFourierEmbedding ι K (a⁻¹ x) =
      (analyticAutComplex N Δ u)⁻¹ (complexFourierEmbedding ι K x) := by
  apply (analyticAutComplex N Δ u).injective
  change analyticAutComplex N Δ u (complexFourierEmbedding ι K (a.symm x)) =
    analyticAutComplex N Δ u ((analyticAutComplex N Δ u).symm (complexFourierEmbedding ι K x))
  rw [AlgEquiv.apply_symm_apply]
  have h' := h (a.symm x)
  rw [AlgEquiv.apply_symm_apply] at h'
  exact h'.symm

open MeromorphicFunction in
private theorem analyticAut_ord (u : Analytic.Aut (gammaDelta N Δ))
    (f : MeromorphicFunction XΔ) (x : XΔ) :
    (place x).ord (comapAlgEquiv u f) = (place (u x)).ord f := by
  by_cases hf : f = 0
  · simp [hf]
  let hu := u.mdifferentiable (by simp)
  have hne : ∃ a b, u a ≠ u b := by
    obtain ⟨β, -⟩ := exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one (X := XΔ)
    obtain ⟨a, b, hab⟩ := β.nonconstant
    exact ⟨a, b, fun h => hab (congrArg β (u.injective h))⟩
  have hm : localMultiplicity u x = 1 :=
    (localMultiplicity_eq_one_iff_isLocalDiffeomorphAt
      (Filter.Eventually.of_forall fun y => hu y)).mpr
      (u.isLocalDiffeomorph.of_le (by simp) x)
  have h := meromorphicOrderAt_finitePart_comap u hu hne f x
  rw [hm, Nat.cast_one, mul_one] at h
  apply WithTop.coe_injective
  rw [coe_ord_place x ((map_ne_zero _).mpr hf), coe_ord_place (u x) hf, order_apply, order_apply]
  exact h

omit [NeZero N] in
private theorem nativePlace_eq_of_ord_eq {P Q : Place ℂ Fc}
    (h : ∀ f : Fc, P.ord f = Q.ord f) : P = Q := by
  apply Place.ext
  ext f
  simp only [Place.mem_iff_adicValuation_le_one, Place.adicValuation_le_one_iff, h f]

theorem analyticAutComplex_place (u : Analytic.Aut (gammaDelta N Δ)) (x : XΔ) :
    analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) (u x) =
      (analyticAutComplex N Δ u)⁻¹ • analyticToNativePlaceEquiv (analyticFourierEquiv N Δ) x := by
  let e := analyticFourierEquiv N Δ
  let c := analyticAutComplex N Δ u
  apply nativePlace_eq_of_ord_eq N Δ
  intro z
  obtain ⟨f, rfl⟩ := e.surjective z
  rw [analyticToNativePlaceEquiv_ord]
  have h : c (e f) = e (MeromorphicFunction.comapAlgEquiv u f) := by
    simp [c, e, analyticAutComplex]
  have hh : c⁻¹ (e (MeromorphicFunction.comapAlgEquiv u f)) = e f := by
    rw [← h]
    exact c.symm_apply_apply _
  change _ = (c⁻¹ • analyticToNativePlaceEquiv e x).ord (e f)
  rw [← hh, Place.ord_smul, analyticToNativePlaceEquiv_ord, analyticAut_ord N Δ u]

private theorem analyticAutPicard_mk (u : Analytic.Aut (gammaDelta N Δ))
    (E : WeilDivisor XΔ) (hE : WeilDivisor.degree E = 0) :
    analyticBiholomorphPicZero u (analyticPicZeroMk E hE) =
      analyticPicZeroMk (WeilDivisor.pushforward u E) (by rwa [WeilDivisor.degree_pushforward]) := by
  apply Subtype.ext
  unfold analyticBiholomorphPicZero analyticPicZeroPushforward
  let f : FiniteHolomorphicMap XΔ XΔ :=
    FiniteHolomorphicMap.ofMDifferentiable (u.mdifferentiable (by simp)) (by
      obtain ⟨β, -⟩ := exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one (X := XΔ)
      obtain ⟨x, y, hxy⟩ := β.nonconstant
      exact ⟨x, y, fun h => hxy (congrArg β (u.injective h))⟩)
  let S := MeromorphicFunction.orderSystem XΔ
  let T := S.divisorClass.comp (WeilDivisor.pushforward f)
  change _ = T E
  exact WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass S T
    (fun u => S.divisorClass_eq_zero_iff.mpr (pushforward_principal f u)) E

/-- The compact analytic Picard action is covariant for composition of biholomorphisms. -/
theorem analyticAutPicard_comp (u v : Analytic.Aut (gammaDelta N Δ)) :
    analyticBiholomorphPicZero (u.trans v) =
      (analyticBiholomorphPicZero v).comp (analyticBiholomorphPicZero u) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨D, hD, _, rfl⟩ := analyticPicZero_exists_disjoint x ∅
  rw [AddMonoidHom.comp_apply, analyticAutPicard_mk N Δ,
    analyticAutPicard_mk N Δ u, analyticAutPicard_mk N Δ v]
  apply Subtype.ext
  change (MeromorphicFunction.orderSystem XΔ).divisorClass
      (WeilDivisor.pushforward (v ∘ u) D) =
    (MeromorphicFunction.orderSystem XΔ).divisorClass
      (WeilDivisor.pushforward v (WeilDivisor.pushforward u D))
  rw [WeilDivisor.pushforward_comp]
  rfl

theorem analyticAutComplex_picard (x₀ : XΔ) (u : Analytic.Aut (gammaDelta N Δ)) (x : Jₓ) :
    analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ (analyticBiholomorphPicZero u x) =
      (analyticAutComplex N Δ u)⁻¹ • analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀ x := by
  obtain ⟨D, hD, _, rfl⟩ := analyticPicZero_exists_disjoint x ∅
  rw [analyticAutPicard_mk N Δ, analyticToNativePic0Equiv_mk, analyticToNativePic0Equiv_mk,
    Pic0.smul_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  change WeilDivisor.pushforward (analyticToNativePlaceEquiv (analyticFourierEquiv N Δ))
    (WeilDivisor.pushforward u D) = (analyticAutComplex N Δ u)⁻¹ •
      WeilDivisor.pushforward (analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)) D
  simp only [WeilDivisor.pushforward, Finsupp.mapDomain.addMonoidHom_apply, Divisor.smul_def,
    ← Finsupp.mapDomain_comp]
  congr 1
  funext y
  exact analyticAutComplex_place N Δ u y

/-- Scalar extension commutes with the geometric Picard action for an actual descending
biholomorphism. -/
theorem analyticAutPicard_on_arithmetic (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (u : Analytic.Aut (gammaDelta N Δ)) (a : Fa ≃ₐ[ℚbar] Fa)
    (hu : AnalyticAutDescends N Δ ι u a) (x : Jₐ) :
    analyticBiholomorphPicZero u (analyticArithmeticPicard N Δ ι x₀ x) =
      analyticArithmeticPicard N Δ ι x₀ (a⁻¹ • x) := by
  let e := analyticToNativePic0Equiv (analyticFourierEquiv N Δ) x₀
  let c := complexFourierPicardConorm ι K (intermediateFourierFieldGenerators N Δ)
  apply e.injective
  change e (analyticBiholomorphPicZero u (e.symm (c x))) = e (e.symm (c (a⁻¹ • x)))
  rw [analyticAutComplex_picard N Δ, e.apply_symm_apply, e.apply_symm_apply]
  exact (complexFourierPicardConorm_smul ι K (intermediateFourierFieldGenerators N Δ)
    a⁻¹ (analyticAutComplex N Δ u)⁻¹ (analyticAutDescends_inv N Δ ι u a hu) x).symm

variable (p : ℕ) [Fact p.Prime]

/-- Pushforward by the actual compact analytic automorphism, on the analytic Tate module. -/
def analyticAutTate (u : Analytic.Aut (gammaDelta N Δ)) :
    Module.End ℤ_[p] (TateModule p Jₓ) :=
  TateModule.rep p Jₓ (AddMonoid.End Jₓ) (analyticBiholomorphPicZero u)

/-- The analytic Tate action composes in the same order as the geometric pushforwards. -/
theorem analyticAutTate_comp (u v : Analytic.Aut (gammaDelta N Δ)) :
    analyticAutTate N Δ p (u.trans v) = analyticAutTate N Δ p v * analyticAutTate N Δ p u := by
  unfold analyticAutTate
  rw [analyticAutPicard_comp]
  exact (TateModule.rep p Jₓ (AddMonoid.End Jₓ)).map_mul
    (analyticBiholomorphPicZero v : AddMonoid.End Jₓ)
    (analyticBiholomorphPicZero u : AddMonoid.End Jₓ)

/-- A pointwise equality of two compositions of compact analytic automorphisms induces
the corresponding equality of products of Tate endomorphisms. -/
theorem analyticAutTate_intertwines (u v a b : Analytic.Aut (gammaDelta N Δ))
    (h : ∀ x : XΔ, v (u x) = b (a x)) :
    analyticAutTate N Δ p v * analyticAutTate N Δ p u =
      analyticAutTate N Δ p b * analyticAutTate N Δ p a := by
  rw [← analyticAutTate_comp, ← analyticAutTate_comp]
  congr 1
  exact Diffeomorph.ext h

/-- A pointwise inverse-diamond intertwining law on the curve induces the Tate intertwiner. -/
theorem analyticInverseDiamondTate_intertwines (γ : Gamma0 N)
    (w v : Analytic.Aut (gammaDelta N Δ))
    (h : ∀ x : XΔ, (analyticDiamond N Δ γ).symm (w x) = v ((analyticDiamond N Δ γ).symm x)) :
    analyticInverseDiamondTate N Δ p γ * analyticAutTate N Δ p w =
      analyticAutTate N Δ p v * analyticInverseDiamondTate N Δ p γ :=
  analyticAutTate_intertwines N Δ p w (analyticDiamond N Δ γ).symm (analyticDiamond N Δ γ).symm v h

/-- Scalar extension on Tate modules commutes with the action of an actual descending
biholomorphism. -/
theorem analyticAutTate_on_arithmetic (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (u : Analytic.Aut (gammaDelta N Δ)) (a : Fa ≃ₐ[ℚbar] Fa)
    (hu : AnalyticAutDescends N Δ ι u a) (x : TateModule p Jₐ) :
    analyticAutTate N Δ p u (analyticArithmeticTate N Δ p ι x₀ x) =
      analyticArithmeticTate N Δ p ι x₀
        (JH.tateEnd N Δ p (DistribSMul.toAddMonoidHom Jₐ (a⁻¹)) x) := by
  apply Subtype.ext
  funext n
  exact analyticAutPicard_on_arithmetic N Δ ι x₀ u a hu ((x : ℕ → Jₐ) n)

private theorem analyticTateGaloisRep_on_arithmetic (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (s : ℚbar ≃ₐ[ℚ] ℚbar) (x : TateModule p Jₐ) :
    analyticTateGaloisRep N Δ p ι x₀ s (analyticArithmeticTate N Δ p ι x₀ x) =
      analyticArithmeticTate N Δ p ι x₀ (JH.tateGaloisRep N Δ p s x) := by
  let e := analyticArithmeticTateEquiv N Δ p ι x₀
  change e (JH.tateGaloisRep N Δ p s (e.symm (e x))) = e (JH.tateGaloisRep N Δ p s x)
  rw [e.symm_apply_apply]

/-- Galois covariance on the actual analytic Tate module. The only descent hypotheses state
which pullback acts on the arithmetic Fourier subfield for each of the two biholomorphisms. -/
theorem analyticAutTate_galois_covariance (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (s : ℚbar ≃ₐ[ℚ] ℚbar) (a : Fa ≃ₐ[ℚbar] Fa)
    (u v : Analytic.Aut (gammaDelta N Δ))
    (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v (arithmeticAutGaloisConj N Δ s a)) :
    analyticTateGaloisRep N Δ p ι x₀ s * analyticAutTate N Δ p u =
      analyticAutTate N Δ p v * analyticTateGaloisRep N Δ p ι x₀ s := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (analyticArithmeticTateEquiv N Δ p ι x₀).surjective y
  change analyticTateGaloisRep N Δ p ι x₀ s
      (analyticAutTate N Δ p u (analyticArithmeticTate N Δ p ι x₀ x)) =
    analyticAutTate N Δ p v
      (analyticTateGaloisRep N Δ p ι x₀ s (analyticArithmeticTate N Δ p ι x₀ x))
  rw [analyticAutTate_on_arithmetic N Δ p ι x₀ u a hu,
    analyticTateGaloisRep_on_arithmetic N Δ p, analyticTateGaloisRep_on_arithmetic N Δ p,
    analyticAutTate_on_arithmetic N Δ p ι x₀ v _ hv]
  congr 1
  apply Subtype.ext
  funext n
  exact arithmeticAutGaloisConj_picard N Δ s a ((x : ℕ → Jₐ) n)

/-- The same covariance law at the inverse Galois element for its actual geometric conjugate. -/
theorem analyticAutTate_galois_covariance_inv (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (s : ℚbar ≃ₐ[ℚ] ℚbar) (a : Fa ≃ₐ[ℚbar] Fa)
    (u w : Analytic.Aut (gammaDelta N Δ))
    (hu : AnalyticAutDescends N Δ ι u a)
    (hw : AnalyticAutDescends N Δ ι w (arithmeticAutGaloisConj N Δ s⁻¹ a)) :
    analyticTateGaloisRep N Δ p ι x₀ s⁻¹ * analyticAutTate N Δ p u =
      analyticAutTate N Δ p w * analyticTateGaloisRep N Δ p ι x₀ s⁻¹ :=
  analyticAutTate_galois_covariance N Δ p ι x₀ s⁻¹ a u w hu hw

/-- The inverse Galois element takes the conjugate action back to the original action. -/
theorem analyticAutTate_galois_covariance_reverse (ι : ℚbar →ₐ[ℚ] ℂ) (x₀ : XΔ)
    (s : ℚbar ≃ₐ[ℚ] ℚbar) (a : Fa ≃ₐ[ℚbar] Fa)
    (u v : Analytic.Aut (gammaDelta N Δ))
    (hu : AnalyticAutDescends N Δ ι u a)
    (hv : AnalyticAutDescends N Δ ι v (arithmeticAutGaloisConj N Δ s a)) :
    analyticTateGaloisRep N Δ p ι x₀ s⁻¹ * analyticAutTate N Δ p v =
      analyticAutTate N Δ p u * analyticTateGaloisRep N Δ p ι x₀ s⁻¹ := by
  apply analyticAutTate_galois_covariance N Δ p ι x₀ s⁻¹ (arithmeticAutGaloisConj N Δ s a) v u hv
  rwa [arithmeticAutGaloisConj_inv_cancel]

#print axioms arithmeticAutGaloisConj_semilinear
#print axioms arithmeticAutGaloisConj_inv_cancel
#print axioms arithmeticAutGaloisConj_picard
#print axioms analyticAutComplex_place
#print axioms analyticAutComplex_picard
#print axioms analyticAutPicard_comp
#print axioms analyticAutTate_comp
#print axioms analyticAutTate_intertwines
#print axioms analyticInverseDiamondTate_intertwines
#print axioms analyticAutTate_galois_covariance
#print axioms analyticAutTate_galois_covariance_inv
#print axioms analyticAutTate_galois_covariance_reverse

end
end Paper60.OggPort
