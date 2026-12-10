import CheckAnalyticAutRealization
import CheckNonCMFaithfulness
import CheckNonCMTwistBlocks

set_option autoImplicit false

/-! Fixed-rank detection on the actual arithmetic intermediate Jacobian Tate module. -/

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped Manifold TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (p : ℕ) [Fact p.Prime]

local notation "Fq" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Fc" => laurentBaseChange ℂ Fq
local notation "Ja" => JH N Δ
local notation "Jc" => Pic0 ℂ Fc

/-- Fourier scalar extension is an isomorphism on the arithmetic and complex native Tate
modules, because each complex torsion point descends along the coefficient embedding. -/
def arithmeticNativeTateEquiv (ι : ℚbar →ₐ[ℚ] ℂ) :
    TateModule p Ja ≃ₗ[ℤ_[p]] TateModule p Jc := by
  let c := complexFourierPicardConorm ι Fq (intermediateFourierFieldGenerators N Δ)
  apply PeriodTate.tateEquivOfInjective c (complexFourierPicardConorm_injective ι _ _)
  intro y hy
  obtain ⟨m, hm, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
  obtain ⟨x, _, hx⟩ := complexFourierPicardConorm_surjectiveOn_torsion ι Fq
    (intermediateFourierFieldGenerators N Δ) m hm.ne' y hy
  exact ⟨x, hx⟩

variable (k : Type) [Field k] [CharZero k] [Algebra ℤ_[p] k]

local notation "Wa" => k ⊗[ℤ_[p]] TateModule p Ja
local notation "Wc" => k ⊗[ℤ_[p]] TateModule p Jc

private def complexNativeAutTate (b : Fc ≃ₐ[ℂ] Fc) : Module.End k Wc :=
  (TateModule.rep p Jc (AddMonoid.End Jc) (DistribSMul.toAddMonoidHom Jc b⁻¹)).baseChange k

omit [CharZero k] in
private theorem arithmeticNativeTateEquiv_intertwines (ι : ℚbar →ₐ[ℚ] ℂ)
    (a : Fa ≃ₐ[ℚbar] Fa) (b : Fc ≃ₐ[ℂ] Fc)
    (hb : ∀ x, complexFourierEmbedding ι Fq (a x) = b (complexFourierEmbedding ι Fq x)) :
    let e := (arithmeticNativeTateEquiv N Δ p ι).baseChange ℤ_[p] k _ _
    ∀ x : Wa, e (intermediateJacobianAutTate N Δ p k a x) = complexNativeAutTate N Δ p k b (e x) := by
  let e := arithmeticNativeTateEquiv N Δ p ι
  let Ua := JH.tateEnd N Δ p (DistribSMul.toAddMonoidHom Ja a⁻¹)
  let Uc := TateModule.rep p Jc (AddMonoid.End Jc) (DistribSMul.toAddMonoidHom Jc b⁻¹)
  have hb' (x : Fa) : complexFourierEmbedding ι Fq (a⁻¹ x) = b⁻¹ (complexFourierEmbedding ι Fq x) := by
    apply b.injective
    change b (complexFourierEmbedding ι Fq (a.symm x)) = b (b.symm (complexFourierEmbedding ι Fq x))
    rw [b.apply_symm_apply]
    have h := hb (a.symm x)
    simpa only [AlgEquiv.apply_symm_apply] using h.symm
  have he (x : TateModule p Ja) : e (Ua x) = Uc (e x) := by
    apply Subtype.ext
    funext j
    exact complexFourierPicardConorm_smul ι Fq (intermediateFourierFieldGenerators N Δ) a⁻¹ b⁻¹ hb'
      ((x : ℕ → Ja) j)
  change ∀ x : Wa, e.baseChange ℤ_[p] k _ _ (Ua.baseChange k x) =
    Uc.baseChange k (e.baseChange ℤ_[p] k _ _ x)
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c x => simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, he]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [CharZero k] in
private theorem finite_complexNativeTate : Module.Finite k Wc := by
  have hfg := (intermediateFourierFieldGenerators N Δ).2
  have : IsCurveOver ℂ Fc := by
    obtain ⟨f, hf, _⟩ := hfg
    exact isCurveOver_of_isAlgClosed_of_transcendental f hf
  have : Algebra.EssFiniteType ℂ Fc := by
    obtain ⟨f, hf, hfin⟩ := hfg
    exact essFiniteType_of_transcendental_of_finiteDimensional hf hfin
  have : HasCanonicalDivisor (K := ℂ) (F := Fc) := hasCanonicalDivisor_of_isCurveOver
  obtain ⟨top, chart, hman, hcomp, ht2, hconn, hF⟩ :=
    Place.exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex Fc hfg
  let : TopologicalSpace (Place ℂ Fc) := top
  let : ChartedSpace ℂ (Place ℂ Fc) := chart
  let := hman
  let := hcomp
  let := ht2
  let := hconn
  obtain ⟨L, hfree, hfinite, _, ⟨J⟩⟩ :=
    Pic0.exists_addEquiv_quotient_submodule_of_chartedSpace_complex Fc hfg hF
  let := hfree
  let := hfinite
  let B := Module.Free.chooseBasis ℤ L
  let : Fintype (Module.Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
  classical
  let t := (PeriodTate.tateEquivOfInjective (p := p) J.toAddMonoidHom J.injective
    (fun y _ => J.surjective y)).trans (PeriodTate.phi2 ℂ p L B).symm
  have : Module.Finite ℤ_[p] (TateModule p Jc) := Module.Finite.of_surjective t.symm.toLinearMap t.symm.surjective
  infer_instance

omit [CharZero k] in
/-- The coefficient-extended arithmetic intermediate Jacobian Tate module is finite-dimensional. -/
theorem finite_arithmeticJacobianTate (ι : ℚbar →ₐ[ℚ] ℂ) : Module.Finite k Wa := by
  let e := (arithmeticNativeTateEquiv N Δ p ι).baseChange ℤ_[p] k _ _
  let := finite_complexNativeTate N Δ p k
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

/-- A nonidentity arithmetic automorphism obeys the same fixed-rank bound as its complex extension. -/
theorem finrank_fixed_arithmeticJacobianTate_le (ι : ℚbar →ₐ[ℚ] ℂ)
    (hg : 2 ≤ TauCeti.genus ℂ Fc) (a : Fa ≃ₐ[ℚbar] Fa) (ha : a ≠ 1) :
    Module.finrank k (intermediateJacobianAutTate N Δ p k a - 1).ker ≤ TauCeti.genus ℂ Fc + 1 := by
  obtain ⟨b, hb⟩ := exists_complexAut_extends N Δ ι a
  have hbne : b ≠ 1 := by
    intro hb1
    apply ha
    apply AlgEquiv.ext
    intro x
    apply (complexFourierEmbedding ι Fq).injective
    simpa [hb1] using hb x
  have hfg := (intermediateFourierFieldGenerators N Δ).2
  have : IsCurveOver ℂ Fc := by
    obtain ⟨f, hf, _⟩ := hfg
    exact isCurveOver_of_isAlgClosed_of_transcendental f hf
  let e := (arithmeticNativeTateEquiv N Δ p ι).baseChange ℤ_[p] k _ _
  let K := (intermediateJacobianAutTate N Δ p k a - 1).ker
  let L := (complexNativeAutTate N Δ p k b - 1).ker
  have he : ∀ x : Wa, e (intermediateJacobianAutTate N Δ p k a x) = complexNativeAutTate N Δ p k b (e x) :=
    arithmeticNativeTateEquiv_intertwines N Δ p k ι a b hb
  have hle : K.map e.toLinearMap ≤ L := by
    rintro y ⟨x, hx, rfl⟩
    change intermediateJacobianAutTate N Δ p k a x - x = 0 at hx
    change complexNativeAutTate N Δ p k b (e x) - e x = 0
    rw [← he, ← map_sub, hx, map_zero]
  let : Module.Finite k Wc := finite_complexNativeTate N Δ p k
  calc
    Module.finrank k K = Module.finrank k (K.map e.toLinearMap) := (e.submoduleMap K).finrank_eq
    _ ≤ Module.finrank k L := Submodule.finrank_mono hle
    _ ≤ TauCeti.genus ℂ Fc + 1 := Paper60.finrank_fixed_nativeJacobianTate_le Fc hfg hg b hbne p k

/-- A subspace of rank exceeding `g + 1` detects geometric automorphisms on the
arithmetic Tate module of the intermediate Jacobian. -/
theorem arithmeticAut_eq_one_of_fixed_tate_rank (ι : ℚbar →ₐ[ℚ] ℂ)
    (hg : 2 ≤ TauCeti.genus ℂ Fc) (M : Submodule k Wa)
    (hrank : TauCeti.genus ℂ Fc + 1 < Module.finrank k M) (a : Fa ≃ₐ[ℚbar] Fa)
    (hfix : ∀ x ∈ M, intermediateJacobianAutTate N Δ p k a x = x) : a = 1 := by
  by_contra ha
  let : Module.Finite k Wa := finite_arithmeticJacobianTate N Δ p k ι
  have hle : M ≤ (intermediateJacobianAutTate N Δ p k a - 1).ker := fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hfix x hx, one_apply_eq_self, sub_self]
  exact (not_lt_of_ge ((Submodule.finrank_mono hle).trans
    (finrank_fixed_arithmeticJacobianTate_le N Δ p k ι hg a ha))) hrank

end

end Paper60.OggPort

#print axioms Paper60.OggPort.arithmeticNativeTateEquiv
#print axioms Paper60.OggPort.finite_arithmeticJacobianTate
#print axioms Paper60.OggPort.finrank_fixed_arithmeticJacobianTate_le
#print axioms Paper60.OggPort.arithmeticAut_eq_one_of_fixed_tate_rank
