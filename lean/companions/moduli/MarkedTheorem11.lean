import Paper60Sections
import Paper60Corollaries
import Paper60.ModularSubgroup

/-!
# Theorem 1.1 and the corollaries on the marked rational curves

`Arithmetic.RationalCurve N Δ κ` is a smooth proper curve over ℚ with an identification of its
geometric fibre over the algebraic closure with the curve of `F_Δ = xHFunctionFieldBar N Δ`.
Such curves exist (`Arithmetic.rationalCurve_nonempty`). By `Weber.arithmetic_descent` the
geometric points of each of them away from `j = ∞` are the marked pairs `(E, ±Δ·P)`, compatibly
with `j`, Galois, the diamonds and the Hecke correspondences at good primes.

`SectionThree.CurveAut R` is the set of automorphisms of the geometric fibre over `Spec Q̄`.
`SectionThree.pull R` is pullback to `F_Δ`. It is a bijection (`pullEquiv`) and turns
left-to-right composition into multiplication (`then_pull`). Here the group law on
`CurveAut R` is ordinary composition, `u * v = thenAut R v u` (`mul_def`), and pushforward
`push R u = (pull R u)⁻¹` is a group isomorphism onto `Aut(F_Δ / Q̄)` (`pushMulEquiv`).

An automorphism of the curve is *modular* when its pullback is modular in the sense of
`IsFourierModular`. In genus at least two this does not depend on the direction of the
identification (`isModular_iff_push`). The genus of the geometric fibre is the genus of its
function field `F_Δ`.

The results below transfer the classification (`Corollaries.arithmetic`) and Corollaries 1.2,
1.3, 10.4 and 10.6 along `pullEquiv`. Corollary 3.4 on the marked curve is
`SectionThree.marked34`. Corollary 10.4 and the last part of Corollary 1.2 compare
automorphisms of two marked curves through the inclusion `F_0 ⊆ F_Δ` of their function fields.
-/

set_option autoImplicit false

namespace Paper60.MarkedCurve

open AlgebraicCurve ModularCurve Paper60.Specialization Paper60.SectionSeven Paper60.OggPort
open ClaudeWork.CorollaryX1 ClaudeWork.Corollary105 NormalizerLean
open scoped MatrixGroups
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Fa" n:max d:max => xHFunctionFieldBar n d
local notation "Ga" n:max d:max => (Fa n d ≃ₐ[Qbar] Fa n d)

section Curve

variable (ι : Qbar →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : Arithmetic.RationalCurve N Δ κ)

/-- An automorphism of the geometric fibre is modular when its pullback to `F_Δ` is. -/
def IsModular (u : SectionThree.CurveAut R) : Prop :=
  IsFourierModular N Δ ι (SectionThree.pull R u)

/-- Pushforward to `F_Δ`, the inverse of the pullback. -/
def push (u : SectionThree.CurveAut R) : Ga N Δ := (SectionThree.pull R u)⁻¹

def pushEquiv : SectionThree.CurveAut R ≃ Ga N Δ where
  toFun := push R
  invFun a := SectionThree.curve R a⁻¹
  left_inv u := by simp only [push, inv_inv, SectionThree.curve_pull]
  right_inv a := by simp only [push, SectionThree.pull_curve, inv_inv]

/-- Composition of automorphisms, with the group laws transported by pushforward. -/
instance : Group (SectionThree.CurveAut R) := (pushEquiv R).group

theorem push_mul (u v : SectionThree.CurveAut R) : push R (u * v) = push R u * push R v :=
  (pushEquiv R).apply_symm_apply _

/-- The group law is composition of scheme automorphisms: `u * v` applies `v` first. -/
theorem mul_def (u v : SectionThree.CurveAut R) : u * v = SectionThree.thenAut R v u := by
  apply (pushEquiv R).injective
  change push R (u * v) = push R (SectionThree.thenAut R v u)
  rw [push_mul]
  simp only [push, SectionThree.then_pull, mul_inv_rev]

/-- Pushforward as an isomorphism of groups. -/
def pushMulEquiv : SectionThree.CurveAut R ≃* Ga N Δ :=
  { pushEquiv R with map_mul' := push_mul R }

theorem pushMulEquiv_apply (u : SectionThree.CurveAut R) : pushMulEquiv R u = push R u := rfl

/-- Codex's diamond automorphisms are the pushforward preimages of the arithmetic diamonds. -/
theorem diamond_eq (d : (ZMod N)ˣ) :
    SectionThree.diamond R d = (pushMulEquiv R).symm (arithmeticDiamond N Δ d) := rfl

/-- The diamond automorphisms of the marked curve. By `SectionThree.diamond_points` the diamond
`d` moves each marked pair `(E, s)` to `(E, d s)`. -/
def diamonds : Subgroup (SectionThree.CurveAut R) :=
  (arithmeticDiamond N Δ).range.map (pushMulEquiv R).symm.toMonoidHom

theorem mem_diamonds (u : SectionThree.CurveAut R) :
    u ∈ diamonds R ↔ ∃ d, SectionThree.diamond R d = u := by
  simp only [diamonds, Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨d, rfl⟩
  · rintro ⟨d, rfl⟩
    exact ⟨_, ⟨d, rfl⟩, rfl⟩

theorem isFourierModular_inv (hg : 2 ≤ genusFF Qbar (Fa N Δ)) (a : Ga N Δ) :
    IsFourierModular N Δ ι a⁻¹ ↔ IsFourierModular N Δ ι a := by
  rw [genusFF_eq_analyticGenus] at hg
  rw [isFourierModular_iff N Δ ι hg, isFourierModular_iff N Δ ι hg, map_inv]
  simpa only [Analytic.mem_modularAutSubgroup] using
    inv_mem_iff (H := Analytic.modularAutSubgroup (gammaDelta N Δ))
      (x := fourierAutEquiv N Δ ι hg a)

/-- Modularity does not depend on whether automorphisms act on functions by pullback or by
pushforward. -/
theorem isModular_iff_push (hg : 2 ≤ genusFF Qbar (Fa N Δ)) (u : SectionThree.CurveAut R) :
    IsModular ι R u ↔ IsFourierModular N Δ ι (push R u) :=
  (isFourierModular_inv ι hg _).symm

/-- In genus at least two the modular automorphisms of the curve form a subgroup, the preimage of
the analytic modular subgroup. -/
def modularSubgroup (hg : 2 ≤ genusFF Qbar (Fa N Δ)) : Subgroup (SectionThree.CurveAut R) :=
  (Analytic.modularAutSubgroup (gammaDelta N Δ)).comap ((pushMulEquiv R).trans
    (fourierAutEquiv N Δ ι (by rw [← genusFF_eq_analyticGenus]; exact hg))).toMonoidHom

theorem mem_modularSubgroup (hg : 2 ≤ genusFF Qbar (Fa N Δ)) (u : SectionThree.CurveAut R) :
    u ∈ modularSubgroup ι R hg ↔ IsModular ι R u := by
  rw [isModular_iff_push ι R hg,
    isFourierModular_iff N Δ ι (by rw [← genusFF_eq_analyticGenus]; exact hg)]
  rfl

theorem card_aut : Nat.card (SectionThree.CurveAut R) = Nat.card (Ga N Δ) :=
  Nat.card_congr (SectionThree.pullEquiv R)

theorem card_modular :
    Nat.card {u : SectionThree.CurveAut R // IsModular ι R u} =
      Nat.card {a : Ga N Δ // IsFourierModular N Δ ι a} :=
  Nat.card_congr ((SectionThree.pullEquiv R).subtypeEquiv fun _ => Iff.rfl)

theorem card_nonmodular :
    Nat.card {u : SectionThree.CurveAut R // ¬ IsModular ι R u} =
      Nat.card {a : Ga N Δ // ¬ IsFourierModular N Δ ι a} :=
  Nat.card_congr ((SectionThree.pullEquiv R).subtypeEquiv fun _ => Iff.rfl)

theorem exists_nonmodular_iff :
    (∃ u : SectionThree.CurveAut R, ¬ IsModular ι R u) ↔
      ∃ a : Ga N Δ, ¬ IsFourierModular N Δ ι a :=
  ⟨fun ⟨u, hu⟩ => ⟨SectionThree.pull R u, hu⟩,
    fun ⟨a, ha⟩ => ⟨SectionThree.curve R a, by rwa [IsModular, SectionThree.pull_curve]⟩⟩

/-- At the five exceptional pairs there is a nonmodular automorphism, and the modular ones are
half of all automorphisms. -/
theorem exceptional_index_two (he : IsExceptionalLevel N Δ) :
    (∃ u : SectionThree.CurveAut R, ¬ IsModular ι R u) ∧
      Nat.card (SectionThree.CurveAut R) =
        2 * Nat.card {u : SectionThree.CurveAut R // IsModular ι R u} := by
  obtain ⟨h1, h2⟩ := fourier_exceptional N Δ ι he
  exact ⟨(exists_nonmodular_iff ι R).mpr h1, by rw [card_aut, card_modular, h2]⟩

/-- An automorphism of the curve of `F_Δ` lies over a unique modular automorphism of the curve
of `F_0`, in the sense of the corollaries on the Fourier fields. -/
theorem lies_over_of_fourier {R₀ : Arithmetic.RationalCurve N ⊤ κ} (u : SectionThree.CurveAut R)
    (h : ∃! b : Ga N ⊤, IsFourierModular N ⊤ ι b ∧
      ∀ f : Fa N ⊤, SectionThree.pull R u (fourierForget N le_top f) =
        fourierForget N le_top (b f)) :
    ∃! v : SectionThree.CurveAut R₀, IsModular ι R₀ v ∧
      ∀ f : Fa N ⊤, SectionThree.pull R u (fourierForget N le_top f) =
        fourierForget N le_top (SectionThree.pull R₀ v f) := by
  obtain ⟨b, hb, hu⟩ := h
  refine ⟨SectionThree.curve R₀ b, ?_, fun v hv => ?_⟩
  · beta_reduce
    rw [IsModular, SectionThree.pull_curve]
    exact hb
  · rw [← hu _ hv, SectionThree.curve_pull]

end Curve

/-- Theorem 1.1 (`main_theorem` in manuscript `71261d1`) on the marked rational curves, for every
rational model. -/
def MarkedClassification (ι : Qbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)
    (R : Arithmetic.RationalCurve N Δ κ), -1 ∈ Δ → 2 ≤ genusFF Qbar (Fa N Δ) →
      ((∃ u : SectionThree.CurveAut R, ¬ IsModular ι R u) ↔ IsExceptionalLevel N Δ)

/-- The genus and the two automorphism counts of Theorem 1.1 at the intermediate level 63. -/
def MarkedLevel63 (ι : Qbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ (κ : CyclotomicField 63 ℚ →ₐ[ℚ] Qbar) (R : Arithmetic.RationalCurve 63 delta63 κ),
    genusFF Qbar (Fa 63 delta63) = 9 ∧ Nat.card (SectionThree.CurveAut R) = 96 ∧
      Nat.card {u : SectionThree.CurveAut R // IsModular ι R u} = 48

theorem theorem11 (ι : Qbar →ₐ[ℚ] ℂ) : MarkedClassification ι ∧ MarkedLevel63 ι := by
  obtain ⟨hc, hg, ht, hm, -⟩ := Corollaries.arithmetic ι
  exact ⟨fun N _ Δ κ R hs hgen => (exists_nonmodular_iff ι R).trans (hc N Δ hs hgen),
    fun κ R => ⟨hg, (card_aut R).trans ht, (card_modular ι R).trans hm⟩⟩

section Corollaries

variable (ι : Qbar →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

/-- Corollary 1.2 (`cor:X1`) on the marked curves `X₁(N)` and `X₀(N)`. The diamonds are
`diamonds R`; the Atkin–Lehner automorphisms are the pushforward preimages of FLT-side
`fourierAtkinLehner`. -/
theorem corollary12 (R : Arithmetic.RationalCurve N (pmOne N) κ)
    (R₀ : Arithmetic.RationalCurve N ⊤ κ) (hn : N = 13 ∨ 16 ≤ N) :
    Nat.card (SectionThree.CurveAut R) = 2 ^ N.primeFactors.card * (N.totient / 2) ∧
    (diamonds R).Normal ∧
    Nonempty (X1AtkinLehnerSystem N) ∧
    (∀ w : X1AtkinLehnerSystem N,
      Subgroup.closure ((diamonds R : Set (SectionThree.CurveAut R)) ∪
        Set.range (fun x => (pushMulEquiv R).symm (fourierAtkinLehner N ι hn w x))) = ⊤) ∧
    ∀ u : SectionThree.CurveAut R, IsModular ι R u ∧
      ∃! v : SectionThree.CurveAut R₀, IsModular ι R₀ v ∧
        ∀ f : Fa N ⊤, SectionThree.pull R u (fourierForget N le_top f) =
          fourierForget N le_top (SectionThree.pull R₀ v f) := by
  have hc := Corollaries.corollary12 N ι hn
  let e := (pushMulEquiv R).symm.toMonoidHom
  have he : Function.Surjective e := (pushMulEquiv R).symm.surjective
  refine ⟨(card_aut R).trans hc.card_aut, hc.diamonds_normal.map e he, hc.atkinLehner_exists,
    fun w => ?_, fun u => ?_⟩
  · have ht := congrArg (Subgroup.map e) (hc.generated w)
    rw [MonoidHom.map_closure, Set.image_union, Subgroup.map_top_of_surjective e he] at ht
    have h1 : (diamonds R : Set (SectionThree.CurveAut R)) =
        e '' Set.range (arithmeticDiamond N (pmOne N)) := by
      rw [diamonds, Subgroup.coe_map, MonoidHom.coe_range]
    have h2 : Set.range (fun x => (pushMulEquiv R).symm (fourierAtkinLehner N ι hn w x)) =
        e '' Set.range (fourierAtkinLehner N ι hn w) := by
      rw [← Set.range_comp]
      rfl
    rw [h1, h2, ht]
  · obtain ⟨hm, h⟩ := hc.modular_descends (SectionThree.pull R u)
    exact ⟨hm, lies_over_of_fourier ι R u h⟩

/-- Corollary 1.3 (`cor:sqfree`) on the marked curves. -/
theorem corollary13 (R : Arithmetic.RationalCurve N Δ κ) (hsq : Squarefree N) (hs : -1 ∈ Δ)
    (hg : 2 ≤ genusFF Qbar (Fa N Δ)) :
    (∃ u : SectionThree.CurveAut R, ¬ IsModular ι R u) ↔
      N = 37 ∧ (HEq Δ (⊤ : Subgroup (ZMod 37)ˣ) ∨ HEq Δ delta37) :=
  (exists_nonmodular_iff ι R).trans (Corollaries.corollary13 ι Δ hsq hs hg)

/-- Corollary 10.4 (`cor:order`) on the marked curves `X_Δ(N)` and `X₀(N)`. The last part, that
every automorphism lies over a unique modular automorphism of `X₀(N)`, is additional. -/
theorem corollary104 (R : Arithmetic.RationalCurve N Δ κ) (R₀ : Arithmetic.RationalCurve N ⊤ κ)
    (hs : -1 ∈ Δ) (hg : 2 ≤ genusFF Qbar (Fa N Δ)) (hex : ¬ IsExceptionalLevel N Δ)
    (hd : hDelta N Δ = hPart N) :
    NormG (GammaDeltaR N Δ) ≤ Norm0 N ∧
    Nat.card (SectionThree.CurveAut R) = Δ.index * sDelta N Δ ∧
    (¬ 4 ∣ N → ¬ 9 ∣ N → sDelta N Δ = sIota N Δ) ∧
    ∀ u : SectionThree.CurveAut R, ∃! v : SectionThree.CurveAut R₀, IsModular ι R₀ v ∧
      ∀ f : Fa N ⊤, SectionThree.pull R u (fourierForget N le_top f) =
        fourierForget N le_top (SectionThree.pull R₀ v f) := by
  obtain ⟨h1, h2, h3, h4⟩ := Corollaries.corollary104 ι Δ hs hg hex hd
  exact ⟨h1, (card_aut R).trans h2, h3,
    fun u => lies_over_of_fourier ι R u (h4 (SectionThree.pull R u))⟩

/-- Corollary 10.6 (`cor:aut`) on the marked curves. -/
theorem corollary106 (R : Arithmetic.RationalCurve N Δ κ) (hs : -1 ∈ Δ)
    (hg : 2 ≤ genusFF Qbar (Fa N Δ)) (hex : ¬ IsExceptionalLevel N Δ) :
    (Nat.card (SectionThree.CurveAut R) : ℚ) =
      Δ.index * (psi N / psi (nStar N Δ)) * wStar N Δ := by
  rw [card_aut R]
  exact Corollaries.corollary106 Δ hs hg hex

end Corollaries

#print axioms mul_def
#print axioms isModular_iff_push
#print axioms mem_modularSubgroup
#print axioms mem_diamonds
#print axioms exceptional_index_two
#print axioms theorem11
#print axioms corollary12
#print axioms corollary13
#print axioms corollary104
#print axioms corollary106

end
end Paper60.MarkedCurve
