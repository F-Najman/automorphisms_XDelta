import S3Curve

/-! The induced maps are characterized uniquely by pushforward of
degree-zero divisors of geometric points, with the actual multiplicities. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SectionThree

open Paper60.OggPort Paper60.OggHecke Paper60.CMComparison
open AlgebraicCurve ModularCurve Paper60.SectionSeven
open scoped TensorProduct Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "J" => JH N Δ
local notation "EndJ" => AddMonoid.End (JH N Δ)
open CategoryTheory AlgebraicGeometry NeronModelInfra
local notation "compPt" => NeronModelInfra.schemeHomOverComp
local notation "Pic" => PicModel ↥(xHFunctionFieldBar N Δ)
local notation "D" => arithmeticDiamond N Δ

open Paper60.Arithmetic Paper60.Weighted Paper60.OneCorrespondence
open GoodReductionJacobian
variable {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver Arithmetic.base R.model.toBase
local notation "M" => R.fibre.model
local notation "c" => cyclotomicDiamondConj N Δ κ

variable (I : PicModel ↥(xHFunctionFieldBar N Δ))
local notation "Div0" => (Divisor.degZero (K := Qbar) (F := Fa))
local notation "E" => SchemeHomOver I.D.toBase I.D.toBase

def Induces (w : (Pt →₀ ℤ) → (Pt →₀ ℤ)) (f : E) : Prop :=
  Respects I.law I.law f ∧ ∀ d : Div0, ∃ e : Div0,
    w (Finsupp.mapDomain R.points d.val) = Finsupp.mapDomain R.points e.val ∧
    compPt (I.pts (Pic0.mk d)) f = I.pts (Pic0.mk e)

theorem induced_unique {w : (Pt →₀ ℤ) → (Pt →₀ ℤ)} {f g : E}
    (hf : Induces R I w f) (hg : Induces R I w g) : f = g := by
  apply hom_ext I
  intro x
  obtain ⟨d,rfl⟩ := Pic0.mk_surjective x
  obtain ⟨e,he,hf'⟩ := hf.2 d
  obtain ⟨e',he',hg'⟩ := hg.2 d
  have ee : e = e' := Subtype.ext (Finsupp.mapDomain_injective R.points.injective (he.symm.trans he'))
  rw [hf',hg',ee]

def induced (u : CurveAut R) : E := hom I (aut (pull R u))

theorem induced_spec (u : CurveAut R) :
    Induces R I (Finsupp.mapDomain (points R u)) (induced R I u) := by
  refine ⟨hom_add _ _, fun d => ?_⟩
  rw [points_pull, map_action, induced, hom_pts]
  refine ⟨SemilinearAut.degZeroSMulHom (push (pull R u)) d, rfl, ?_⟩
  exact congrArg I.pts (SemilinearAut.pic0_smul_mk (push (pull R u)) d)

variable (ℓ : ℕ) [Fact ℓ.Prime]
def heckeHom : E := hom I (hecke ℓ)

theorem hecke_spec : Induces R I (onPoints R ℓ) (heckeHom I ℓ) := by
  refine ⟨hom_add _ _, fun d => ?_⟩
  obtain ⟨e,he,he'⟩ := hecke_divisor ℓ d
  refine ⟨e, ?_, ?_⟩
  · change Finsupp.mapDomain R.points (native N ℓ Δ
      (Finsupp.mapDomain R.points.symm (Finsupp.mapDomain R.points d.val))) = _
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id, he]
  · rw [heckeHom, hom_pts]
    exact congrArg I.pts he'

variable (A : CMOperator Δ) (B : Factor I.fourier (complement A.scale A.op))
def onFactor (u : CurveAut R) := restriction I (aut (pull R u)) A B
def heckeFactor := restriction I (hecke ℓ) A B

theorem onFactor_spec (u : CurveAut R) :
    Respects B.law B.law (onFactor R I A B u) ∧
    compPt (onFactor R I A B u) B.incl = compPt B.incl (induced R I u) :=
  ⟨restriction_add _ _ _ _,restriction_incl _ _ _ _⟩

theorem heckeFactor_spec :
    Respects B.law B.law (heckeFactor I ℓ A B) ∧
    compPt (heckeFactor I ℓ A B) B.incl = compPt B.incl (heckeHom I ℓ) :=
  ⟨restriction_add _ _ _ _,restriction_incl _ _ _ _⟩

/-- Proposition 3.2, with no numerical CM hypothesis. -/
theorem geometric32 (u : CurveAut R) :
    (∀ s : Gal, levelCyclotomicCharacter N κ s = 1 →
      onFactor R I A B (conjugate R s u) = onFactor R I A B u) ∧
    (∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
      compPt (compPt (onFactor R I A B (diamond R d⁻¹)) (onFactor R I A B u))
        (onFactor R I A B (diamond R d)) = onFactor R I A B (conjugate R s u)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (hg : ¬ l ∣ N), ∀ s : Gal,
      levelCyclotomicCharacter N κ s = primeDiamond hg →
      compPt (onFactor R I A B u) (heckeFactor I l A B) =
      compPt (heckeFactor I l A B) (onFactor R I A B (conjugate R s u)) := by
  simp only [onFactor, heckeFactor, conjugate, diamond, pull_curve, map_inv, inv_inv]
  exact proposition32 I A B κ (pull R u)

variable (C : Factor I.fourier A.op) (g : ℕ) [SmoothOfRelativeDimension g C.b]
    (hcm : 2 * g < Analytic.genus (gammaDelta N Δ) - 1)

include A C hcm in
/-- Proposition 3.5, with the geometric CM dimension and a scheme automorphism. -/
theorem geometric35 (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : ¬ ℓ ∣ N) (u : CurveAut R) (s : Gal)
    (hsℓ : levelCyclotomicCharacter N κ s = primeDiamond hg) :
    compPt (induced R I u) (heckeHom I ℓ) =
    compPt (heckeHom I ℓ) (induced R I (conjugate R s u)) := by
  rw [induced, induced, conjugate, pull_curve]
  exact proposition35 ℓ hg hs κ I A C g hcm (pull R u) s hsℓ

#print axioms induced_unique
#print axioms induced_spec
#print axioms hecke_spec
#print axioms geometric32
#print axioms geometric35
end
end Paper60.SectionThree

