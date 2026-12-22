import Theorems.Thm_ModularCurve_diamondAutHBar_mul_and_diamondAutHBar_one
import MarkedFieldBar
import CheckArithmeticCusps
import Theorems.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_qExpFunctionFieldC
import Theorems.Thm_AlgebraicCurve_CurveModel_nonempty_of_perfectField

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.Descent Paper60.OggPort ModularCurve AlgebraicCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Classical

noncomputable section

namespace Paper60.Arithmetic

local notation "Qbar" => AlgebraicClosure ℚ

set_option quotPrecheck false
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)

local notation "F₀" => ↥(xHFunctionField N Δ)
local notation "Fb" => ↥(xHFunctionFieldBar N Δ)
local notation "K" => ↥(twistedInvariants N Δ κ)

/-- The descended field is rationally isomorphic to the Fourier model via Fricke.
Its inclusion, after extension of constants, is the given geometric Fourier field. -/
theorem twisted_tensor :
    ∃ (_e : F₀ ≃ₐ[ℚ] K) (T : Qbar ⊗[ℚ] K ≃ₐ[Qbar] Fb),
      ∀ x : K, T (1 ⊗ₜ[ℚ] x) = x.val := by
  obtain ⟨w, hw⟩ := exists_fricke_intertwiner N Δ κ
  let b := baseChangeEquiv Qbar (xHFunctionField N Δ)
  let h : F₀ →ₐ[ℚ] Fb :=
    ((b.trans w).toAlgHom.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight
  have he (f : F₀) : h f ∈ twistedInvariants N Δ κ := by
    refine (mem_twistedInvariants_iff_fricke N Δ κ w hw _).2 ⟨b (1 ⊗ₜ f), f, rfl, ?_⟩
    exact baseChangeHom_one_tmul Qbar (xHFunctionField N Δ) f
  let f : F₀ →ₐ[ℚ] K := (h.toRingHom.codRestrict (twistedInvariants N Δ κ) he).toRatAlgHom
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y, z, hy, hz⟩ :=
      (mem_twistedInvariants_iff_fricke N Δ κ w hw x.val).1 x.property
    refine ⟨z, Subtype.ext ?_⟩
    change w (b (1 ⊗ₜ[ℚ] z)) = x.val
    rw [← hy]
    exact congrArg w (Subtype.ext ((baseChangeHom_one_tmul Qbar _ z).trans hz.symm))
  let e := AlgEquiv.ofBijective f ⟨f.injective, hs⟩
  refine ⟨e, (Algebra.TensorProduct.congr (AlgEquiv.refl : Qbar ≃ₐ[Qbar] Qbar) e.symm).trans
    (b.trans w), ?_⟩
  intro x
  change (e (e.symm x)).val = x.val
  rw [e.apply_symm_apply]

theorem twisted_generator : ∃ t : K, Transcendental ℚ t ∧
    FiniteDimensional (IntermediateField.adjoin ℚ {t}) K := by
  obtain ⟨e, -⟩ := twisted_tensor N Δ κ
  obtain ⟨x, ht, hd⟩ := JOneES.exists_transcendental_finiteDimensional_qExpFunctionFieldC
    (CohCarrier.GammaH N Δ) (translation_mem_GammaH N Δ)
  refine ⟨e x, fun a => ht ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp a), ?_⟩
  let L := IntermediateField.adjoin ℚ ({x} : Set F₀)
  have hm : L.map e.toAlgHom = IntermediateField.adjoin ℚ {e x} := by
    erw [show L = IntermediateField.adjoin ℚ {x} from rfl, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let g := ((L.equivMap e.toAlgHom).trans (IntermediateField.equivOfEq hm)).toRingEquiv
  have : Module.Finite L F₀ := hd
  refine Module.Finite.of_equiv_equiv g e.toRingEquiv ?_
  ext
  rfl

theorem twisted_curve : Nonempty (CurveModel ℚ K) :=
  CurveModel.nonempty_of_perfectField ℚ K (twisted_generator N Δ κ)

omit [NeZero N] in
theorem arithmeticJ_eq : (arithmeticJ N Δ : LaurentSeries Qbar) = jqModC Qbar :=
  coeffMap_jqModC (algebraMap ℚ Qbar)

theorem arithmeticJ_fixed : arithmeticJ N Δ ∈ twistedInvariants N Δ κ := by
  by_cases hn : 2 ≤ N
  · obtain ⟨_, _, _, _, _, hj⟩ := exists_twisted_orbit_coeff N Δ κ hn
    exact hj _ (arithmeticJ_eq N Δ)
  have hN : N = 1 := by have := NeZero.pos N; omega
  subst N
  intro r
  change diamondAutHBar 1 Δ (levelCyclotomicCharacter 1 κ r)
    (arithmeticRingAut (xHFunctionField 1 Δ) r (arithmeticJ 1 Δ)) = _
  rw [Subsingleton.elim (levelCyclotomicCharacter 1 κ r) 1,
    (diamondAutHBar_mul_and_diamondAutHBar_one 1 Δ).2]
  apply Subtype.ext
  change coeffMap (r : Qbar →+* Qbar) (arithmeticJ 1 Δ : LaurentSeries Qbar) = _
  rw [arithmeticJ_eq, ModularCurve.coeffMap_jqModC]

/-- The original modular invariant on the twisted rational model. -/
def rationalJ : K := ⟨arithmeticJ N Δ, arithmeticJ_fixed N Δ κ⟩

end Paper60.Arithmetic
