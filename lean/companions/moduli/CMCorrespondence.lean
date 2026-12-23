import CMGraph
import Theorems.Thm_ModularCurve_heckeInputsHAlong
import Theorems.Thm_AlgebraicCurve_Divisor_pushforwardAlong_pullbackAlong_of_surjective
import CMSplit
import Theorems.Thm_AlgebraicCurve_finiteAlong_comp

/-! Algebraicity of a divisor correspondence on the Fourier Jacobian.
Both legs on the covering Jacobian are sums of ordinary pushforwards. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison

open Paper60.OggPort Paper60.SectionSeven AlgebraicCurve ModularCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open AlgebraicGeometry.RelPicard
open scoped Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)
local notation "compPt" => NeronModelInfra.schemeHomOverComp

open Cover
variable {F Z E : Type} [Field F] [Algebra Qbar F] [Field Z] [Algebra Qbar Z]
    [Field E] [Algebra Qbar E]

theorem PicModel.sum_push_hom [IsCurveOver Qbar F] [IsCurveOver Qbar Z]
    (J : PicModel Z) (I : PicModel F) {ι : Type} (s : Finset ι)
    (v : ι → F →ₐ[Qbar] Z) (hv : ∀ i, (v i).toRingHom.IsIntegral) :
    ∃ b : SchemeHomOver J.D.toBase I.D.toBase, Respects J.law I.law b ∧
      ∀ d : Divisor.degZero (K := Qbar) (F := Z),
        compPt (J.pts (Pic0.mk d)) b =
          I.pts (Pic0.mk (∑ i ∈ s, PicModel.push (v i) (hv i) d)) := by
  induction s using Finset.induction_on with
  | empty =>
    have one : I.pts 0 = I.law.one (𝟙 base) := by
      let := I.law.pointGroup (𝟙 base)
      apply mul_left_cancel (a := I.pts 0)
      change I.law.mul _ _ _ = I.law.mul _ _ _
      rw [← I.add, add_zero, I.law.mul_one]
    refine ⟨I.law.one J.D.toBase, ?_, ?_⟩
    · intro T t x y
      have h (z : SchemeHomOver t J.D.toBase) :
          compPt z (I.law.one J.D.toBase) = I.law.one t :=
        I.law.one_natural _ _ z.1 z.2
      rw [h, h, h, I.law.one_mul]
    · intro d
      rw [Finset.sum_empty, Pic0.mk_zero, one]
      exact I.law.one_natural _ _ _ (J.pts (Pic0.mk d)).2
  | @insert i t hi ih =>
    obtain ⟨a, ha, ea⟩ := J.push_hom I (v i) (hv i)
    obtain ⟨b, hb, eb⟩ := ih
    refine ⟨_, ha.prod hb I.comm, fun d => ?_⟩
    have act (z : SchemeHomOver (𝟙 base) J.D.toBase) :
        compPt z (I.law.mul J.D.toBase a b) = I.law.mul _ (compPt z a) (compPt z b) :=
      I.law.mul_natural _ _ z.1 z.2 a b
    rw [act, ea, eb, Finset.sum_insert hi, Pic0.mk_add, I.add]

theorem Cover.essAlong [Algebra.EssFiniteType Qbar F] (α : F →ₐ[Qbar] E)
    (hf : FiniteAlong Qbar α) : Algebra.EssFiniteType Qbar E := by
  let := algebraAlong α
  have := isScalarTower_along α
  have : Module.Finite F E := hf
  exact Algebra.EssFiniteType.comp Qbar F E

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "FΔ" => (xHFunctionFieldBar N Δ : Type)

theorem PicModel.algebraic_correspondence (I : PicModel FΔ)
    [HasPrincipalDivisors Qbar E]
    (β α : FΔ →ₐ[Qbar] E) (hβ : β.toRingHom.IsIntegral) (hα : α.toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong Qbar β hβ) (hf : FiniteAlong Qbar α)
    (hn : NormFormulaAlong Qbar α hf) :
    I.fourier.Algebraic (Pic0.correspondence β α hβ hα hFI hf hn) := by
  obtain ⟨hc, he⟩ := isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField Qbar N Δ
  have hc' : IsCurveOver Qbar FΔ := hc
  have he' : Algebra.EssFiniteType Qbar FΔ := he
  have hF : Cover.FunctionField FΔ := by
    obtain ⟨t, ht, hd, _⟩ := isCurveOver_iff_exists_transcendental_finiteDimensional.mp hc'
    exact ⟨t, ht, hd⟩
  have hE := Cover.essAlong α hf
  have hg := finiteAlong_of_isIntegral β hβ
  obtain ⟨Z, _, _, π, u, hp, hu, hs, hi⟩ := Cover.split β hg
  have hZ := hF.along π hp
  have hZ' := hZ.curve
  obtain ⟨J⟩ := hZ.model
  let v := fun i => (u i).comp α
  have hv : ∀ i, (v i).toRingHom.IsIntegral :=
    fun i => Cover.integral (finiteAlong_comp α (u i) hf (hu i))
  have hπ := Cover.integral hp
  obtain ⟨a, ha, ea⟩ := J.push_hom I π hπ
  obtain ⟨b, hb, eb⟩ := J.sum_push_hom I Finset.univ v hv
  apply I.fourier.algebraic_of_graph _ J.abelian a b ha hb
  · intro x
    obtain ⟨d, rfl⟩ := Pic0.mk_surjective x
    obtain ⟨t, rfl⟩ := Cover.push_surjective π hπ hp d
    exact ⟨_, ea t⟩
  · intro y x hy
    obtain ⟨z, rfl⟩ := J.pts.surjective y
    obtain ⟨d, rfl⟩ := Pic0.mk_surjective z
    have xx : Pic0.mk (PicModel.push π hπ d) = x := I.pts.injective ((ea d).symm.trans hy)
    rw [← xx, eb]
    apply congrArg I.pts
    apply congrArg Pic0.mk
    apply Subtype.ext
    rw [Pic0.coe_degZeroCorrespondence, Divisor.correspondence_apply]
    change _ = Divisor.pushforwardAlong α hα
      (Divisor.pullbackAlong β hβ (Divisor.pushforwardAlong π hπ d))
    rw [Cover.pull_push β π hβ hπ hg hp u hu hs hi, map_sum]
    change (Divisor.degZero (K := Qbar) (F := FΔ)).subtype
      (∑ i, push (v i) (hv i) d) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (Divisor.pushforwardAlong_pushforwardAlong α (u i) hα (Cover.integral (hu i)) (hv i) d).symm

/-- The actual two legs of the FLT Hecke correspondence at every positive index. -/
theorem PicModel.heckeAlong (I : PicModel FΔ) (n : ℕ) [NeZero n] :
    I.fourier.Algebraic (heckeOperatorHAlong Qbar N Δ n) := by
  obtain ⟨h0, ha, hb, hP, hfin, hFI, hn⟩ := heckeInputsHAlong Qbar N Δ n
  let _ := hP
  rw [heckeOperatorHAlong_eq h0 ha hb hFI hfin hn]
  exact I.algebraic_correspondence (heckeBetaHBar Qbar N Δ n) (heckeAlphaHBar Qbar N Δ n)
    hb ha hFI hfin hn

theorem PicModel.hecke (I : PicModel FΔ) {S : Set ℕ} (j : GoodIndex N S) :
    I.fourier.Algebraic (generator Δ (asGood j)) := by
  let : NeZero j.val := ⟨j.property.1.ne_zero⟩
  exact I.heckeAlong j.val

/-- An automorphism acts by pushforward along the inverse. -/
theorem PicModel.automorphism (I : PicModel FΔ) (σ : FΔ ≃ₐ[Qbar] FΔ) :
    I.fourier.Algebraic
      (DistribSMul.toAddMonoidHom (JH N Δ) (SemilinearAut.ofAlgAut σ)) := by
  have hc : IsCurveOver Qbar FΔ :=
    (isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField Qbar N Δ).1
  let φ := σ.symm.toAlgHom
  have hi : φ.toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ σ.symm.surjective
  obtain ⟨a, ha, h⟩ := I.push_hom I φ hi
  refine ⟨a, ha, fun x => ?_⟩
  obtain ⟨d, rfl⟩ := Pic0.mk_surjective x
  change compPt (I.pts _) a = I.pts (SemilinearAut.ofAlgAut σ • Pic0.mk d)
  rw [h, SemilinearAut.pic0_smul_mk]
  apply congrArg I.pts
  apply congrArg Pic0.mk
  apply Subtype.ext
  change Divisor.pushforwardAlong φ hi d = SemilinearAut.ofAlgAut σ • (d : Divisor Qbar FΔ)
  have he := Divisor.pushforwardAlong_pullbackAlong_of_surjective φ hi σ.symm.surjective
    (SemilinearAut.ofAlgAut σ • (d : Divisor Qbar FΔ))
  rw [Divisor.pullbackAlong_algEquiv_eq_ofAlgAut_smul σ.symm hi] at he
  change Divisor.pushforwardAlong φ hi ((SemilinearAut.ofAlgAut σ⁻¹) •
    SemilinearAut.ofAlgAut σ • (d : Divisor Qbar FΔ)) = _ at he
  rwa [map_inv, inv_smul_smul] at he

theorem PicModel.all_generators (I : PicModel FΔ) : I.fourier.HasGenerators := by
  rintro (j | d)
  · exact I.hecke (S := ∅) j
  · exact I.automorphism (diamondAutHBar N Δ d)

theorem PicModel.hasCM (I : PicModel FΔ) :
    ∃ A : CMOperator Δ, I.fourier.Algebraic A.op := by
  obtain ⟨A⟩ := exists_cm_operator Δ
  exact ⟨A, I.fourier.eval_algebraic I.all_generators A.evaluation⟩

#print axioms PicModel.algebraic_correspondence
#print axioms PicModel.all_generators
#print axioms PicModel.hasCM

end
end Paper60.CMComparison
