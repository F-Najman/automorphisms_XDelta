import Paper60.OpenAILevel16Work.Quintic
import Paper60.OpenAILevel16Work.QuinticIdentity
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Automorphism
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic

/-! The genus and intrinsic rational subfield of the meromorphic function field of X₁(16). -/

namespace Paper60.OpenAILevel16Work.QuadraticModel

open Model Polynomial
open Paper60.IndependentWork.X16Hyperelliptic (f16)
open Paper60.X13ModelWork.SexticExtension (ratFuncEmb ratFuncEmb_X)
open scoped IntermediateField

noncomputable section

def quintic : ℂ[X] := X * (X ^ 2 + 1) * (X ^ 2 + 2 * X - 1)

theorem quintic_squarefree : Squarefree quintic :=
  Quintic.result.1.squarefree

theorem quintic_natDegree : quintic.natDegree = 5 := by
  have h : quintic = X ^ 5 + 2 * X ^ 4 + 2 * X ^ 2 - X := by
    unfold quintic
    ring
  rw [h]
  compute_degree!

/-- The inclusion of the rational function field in the meromorphic field sends `X`
to the descended degree-two coordinate. -/
def ratFuncTo {f : F16curve} (hf : Extends16 f x16) : RatFunc ℂ →ₐ[ℂ] F16curve :=
  ratFuncEmb f (x_transcendental hf)

@[simp] theorem ratFuncTo_X {f : F16curve} (hf : Extends16 f x16) :
    ratFuncTo hf RatFunc.X = f :=
  ratFuncEmb_X _

private theorem ratFuncTo_quintic {f : F16curve} (hf : Extends16 f x16) :
    ratFuncTo hf (algebraMap (ℂ[X]) (RatFunc ℂ) quintic) = f16 f := by
  simp only [quintic, f16, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat,
    RatFunc.algebraMap_X, ratFuncTo_X]

variable {f g : F16curve} (hf : Extends16 f x16) (hg : Extends16 g y16)

private abbrev ratFuncAlgebra : Algebra (RatFunc ℂ) F16curve :=
  (ratFuncTo hf).toRingHom.toAlgebra

private theorem scalarTower :
    letI := ratFuncAlgebra hf
    IsScalarTower ℂ (RatFunc ℂ) F16curve :=
  letI := ratFuncAlgebra hf
  IsScalarTower.of_algebraMap_eq fun c ↦ (ratFuncTo hf).commutes c |>.symm

include hg in
private theorem adjoin_y :
    letI := ratFuncAlgebra hf
    (RatFunc ℂ)⟮g⟯ = ⊤ := by
  let : Algebra (RatFunc ℂ) F16curve := ratFuncAlgebra hf
  let : IsScalarTower ℂ (RatFunc ℂ) F16curve := scalarTower hf
  let E := (RatFunc ℂ)⟮g⟯
  have hx : f ∈ E := by
    rw [← ratFuncTo_X hf]
    exact IntermediateField.algebraMap_mem E RatFunc.X
  have hy : g ∈ E := IntermediateField.mem_adjoin_simple_self (RatFunc ℂ) g
  have h : ℂ⟮f, g⟯ ≤ E.restrictScalars ℂ := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz :
      z = f ∨ z = g) with rfl | rfl
    · exact hx
    · exact hy
  rw [coordinates_generate_field hf hg] at h
  exact top_unique (fun z hz ↦ h hz)

/-- The meromorphic function field of compact analytic `X₁(16)` has algebraic genus two. -/
theorem functionField_genus : TauCeti.genus ℂ F16curve = 2 := by
  obtain ⟨f, g, hf, hg⟩ := Genus16_CompactCoordinatesExist16
  let : Algebra (RatFunc ℂ) F16curve := ratFuncAlgebra hf
  let : IsScalarTower ℂ (RatFunc ℂ) F16curve := scalarTower hf
  have hs : g ^ 2 = algebraMap (RatFunc ℂ) F16curve (algebraMap ℂ[X] (RatFunc ℂ) quintic) := by
    change g ^ 2 = ratFuncTo hf _
    rw [ratFuncTo_quintic, QuinticIdentity.quintic_identity hf hg]
  rw [TauCeti.genus_eq_of_sq_eq two_ne_zero quintic_squarefree (by simp [quintic_natDegree])
    (adjoin_y hf hg) hs, quintic_natDegree]

/-- Every complex automorphism of the meromorphic function field of `X₁(16)`
preserves the rational subfield defined by its degree-two coordinate. -/
theorem map_adjoin_x {f : F16curve} (hf : Extends16 f x16)
    (σ : F16curve ≃ₐ[ℂ] F16curve) :
    ℂ⟮f⟯.map σ.toAlgHom = ℂ⟮f⟯ := by
  have hF : TauCeti.IsFunctionField ℂ F16curve :=
    ⟨f, x_transcendental hf, Module.finite_of_finrank_pos (by rw [x_function_field_degree hf]; decide)⟩
  exact TauCeti.map_adjoin_eq_self_of_finrank_adjoin_eq_two hF
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
    (by rw [functionField_genus]) (x_transcendental hf) (x_function_field_degree hf) σ

end

end Paper60.OpenAILevel16Work.QuadraticModel
