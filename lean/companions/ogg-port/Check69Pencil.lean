import Mathlib

/-! # A binary quartic and sextic for X₀(69)

The pencil parameter is t. An extra involution in the normalizer of the
Klein four would have to preserve both branch forms. The identity below is
a homogeneous Nullstellensatz certificate of degree eight. -/

namespace Paper60.OpusBases.X69.Pencil

noncomputable section

def quartic (x z : ℂ) : ℂ :=
  x^4 - 2*x^3*z - 5*x^2*z^2 + 6*x*z^3 - 3*z^4

def sextic (x z : ℂ) : ℂ :=
  x^6 + 4*x^5*z + 6*x^4*z^2 + 2*x^3*z^3 - 3*x^2*z^4 + 2*x*z^5 + 5*z^6

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem no_extra_involution (a b c u v : ℂ)
    (hdet : a^2 + b*c ≠ 0)
    (h4 : ∀ x z, quartic (a*x + b*z) (c*x - a*z) = u * quartic x z)
    (h6 : ∀ x z, sextic (a*x + b*z) (c*x - a*z) = v * sextic x z) :
    False := by
  have hu : u = quartic a c := by simpa [quartic] using (h4 1 0).symm
  have hv : v = sextic a c := by simpa [sextic] using (h6 1 0).symm
  subst u
  subst v
  have e0 := h4 (0) 1
  have e1 := h4 (1) 1
  have e2 := h4 (-1) 1
  have e4 := h6 (0) 1
  have e5 := h6 (1) 1
  have key : (116973406894196736 : ℂ) * (a^2 + b*c)^4 = 0 := by
    unfold quartic at e0 e1 e2
    unfold sextic at e4 e5
    linear_combination
      (8767243408115712*a^4 - 62370304007964288*a^3*b + 48171634087480872*a^2*b^2 +
        29896010640628178*a*b^3 - 10542288724537198*b^4 + 66143400513924736*a^3*c -
        245480458799614616*a^2*b*c - 211131030755850958*a*b^2*c + 21192099603048352*b^3*c -
        30044856315111096*a^2*c^2 - 51725264292954852*a*b*c^2 + 219641240432954746*b^2*c^2 +
        76033066328189072*a*c^3 - 220767258816680228*b*c^3 + 6153750503998776*c^4) * e0 +
      (-14621675861774592*a^4 + 20642052958802592*a^2*b^2 - 3938385126425056*a*b^3 -
        2175926519420440*b^4 - 108970379405626752*a^3*c - 39573676339008672*a^2*b*c +
        87038230491555007*a*b^2*c + 28430137966855371*b^3*c - 276094164698516640*a^2*c^2 +
        29278077522674559*a*b*c^2 - 72451317927708120*b^2*c^2 - 222433017368371188*a*c^3 +
        153326892037286961*b*c^3 + 86907662757521568*c^4) * e1 +
      (23091694743772550*a*b^3 + 15429948586367366*b^4 - 58705025996736589*a*b^2*c -
        61467776762012071*b^3*c + 20518731403291803*a*b*c^2 - 12192262518586776*b^2*c^2 +
        119260750160738610*a*c^3 + 40833177017250267*b*c^3 - 49023737980849710*c^4) * e2 +
      (17563297360976640*a^2 + 5103780110717184*a*b - 2711733342409728*b^2 -
        45044874628925184*a*c - 23366211019467264*b*c + 149434245905098752*c^2) * e4 +
      (-38365966099289088*c^2) * e5
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 4 hdet)) key

end
end Paper60.OpusBases.X69.Pencil

#print axioms Paper60.OpusBases.X69.Pencil.no_extra_involution
