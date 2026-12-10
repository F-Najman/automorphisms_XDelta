import TauCeti.Analysis.Complex.Fuchsian.Compactification.Conj
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Signature
import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic

/-! Complex modular curves and the modularity predicate of §§1–2. -/

namespace Paper60
namespace Analytic

open Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups Manifold Pointwise ContDiff UpperHalfPlane

abbrev projectiveGroup (H : Subgroup SL(2, ℤ)) := H.map sl2zToPSL2R

/-- The compactified analytic quotient, including elliptic points and cusps. -/
abbrev Curve (H : Subgroup SL(2, ℤ)) := (projectiveGroup H).CompactifiedQuotient

abbrev Aut (H : Subgroup SL(2, ℤ)) := Curve H ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Curve H

noncomputable def genus (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] : ℕ :=
  letI := (Subgroup.isCofinite_map_sl2zToPSL2R H).finiteCWType_compactifiedQuotient
  RiemannSurface.genus (Curve H)

/-- The biholomorphism induced by a projective real normalizing matrix. -/
noncomputable def normalizerAut {H : Subgroup SL(2, ℤ)}
    (g : Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ))) : Aut H :=
  Subgroup.CompactifiedQuotient.conjBiholomorph (Subgroup.conjAct_pointwise_smul_eq_self g.property)

def IsModular {H : Subgroup SL(2, ℤ)} (u : Aut H) : Prop :=
  ∃ g, normalizerAut g = u

theorem normalizerAut_isModular {H : Subgroup SL(2, ℤ)}
    (g : Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ))) :
    IsModular (normalizerAut g) := ⟨g, rfl⟩

theorem modular_iff_on_upperHalfPlane {H : Subgroup SL(2, ℤ)} (u : Aut H) :
    IsModular u ↔ ∃ g : Subgroup.normalizer (projectiveGroup H : Set PSL(2, ℝ)),
      ∀ z : ℍ, u (.ofQuotient (Quotient.mk'' z)) =
        .ofQuotient (Quotient.mk'' ((g : PSL(2, ℝ)) • z)) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, fun _ => rfl⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    apply Diffeomorph.ext
    have h := (normalizerAut g).continuous.ext_on
      Subgroup.CompactifiedQuotient.dense_range_ofQuotient u.continuous (by
        rintro _ ⟨p, rfl⟩
        induction p using Quotient.inductionOn with
        | _ z => exact (hg z).symm)
    exact congrFun h

theorem modular_preserves_cusps {H : Subgroup SL(2, ℤ)} {u : Aut H}
    (hu : IsModular u) (c : (projectiveGroup H).CuspOrbit) :
    ∃ c', u (.ofCusp c) = .ofCusp c' := by
  obtain ⟨g, rfl⟩ := hu
  exact ⟨_, rfl⟩

end Analytic
end Paper60
