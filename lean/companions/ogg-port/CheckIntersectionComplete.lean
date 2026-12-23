import CheckIntersectionGlobal

/-! # The finite-intersection trace formula in Proposition 4.1

Choose a common evaluation frame for both paths avoiding the fixed pole
and every intersection. Apply the residue theorem to the sum of the two
Cauchy differentials. The two constant terms are the products of the
projection degrees and the variable polar terms are the two traces.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open Paper60.OggPort.Cauchy

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "Y" => Analytic.Curve (sourceGroup N ℓ Δ)
local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "I" => complexHecke_isIntegral N Δ ℓ
local notation "topPt" => AlgebraicCurve.Place ℂ Lc
local notation "E" => analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)
local notation "P" => heckeSourcePoint N Δ ℓ hg
local notation "g" => AlgebraicCurve.genus ℂ Fc
local notation "hfg" => (intermediateFourierFieldGenerators N Δ).2

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := hfg
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : IsCurveOver ℂ Lc := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : HasCanonicalDivisor (K := ℂ) (F := Fc) := by
  obtain ⟨x, hx, hfd⟩ := hfg
  have := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  exact hasCanonicalDivisor_of_isCurveOver

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : CompactSpace Y := by
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  exact (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local notation "Aut" => Analytic.Aut (gammaDelta N Δ)
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => heckeBetaHBar ℂ N Δ ℓ
local notation "a" => firstProjection N ℓ Δ
local notation "b" => secondProjection N ℓ Δ hg
local notation "A" => firstTranslatedProjection N Δ ℓ
local notation "B" => translatedProjection N Δ ℓ
local notation "ℚbar" => AlgebraicClosure ℚ

private def autPostcompose (u : Aut) (r : FiniteHolomorphicMap Y X) :
    FiniteHolomorphicMap Y X :=
  FiniteHolomorphicMap.ofMDifferentiable ((u.mdifferentiable (by simp)).comp r.holomorphic)
    (by
      obtain ⟨x,y,h⟩ := r.nonconstant
      exact ⟨x,y,fun he => h (u.injective he)⟩)

/-- The Cauchy forms with the two orientations and the same normalization
give the incidence logarithm and the correction divisor on the Hecke cover. -/
theorem hecke_incidence_expansion (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (u v : Aut) (hfib : {x : X | ∃ y, y ∈ (pointDivisor N ℓ Δ hg x).support ∧
        v y ∈ (pointDivisor N ℓ Δ hg (u x)).support}.Finite) (o : X) :
    ∃ (f : Frame ℂ Fc g) (ω : OneForm Y), GoodFrame N Δ ℓ u v f ∧
      HasIncidenceExpansion a b (u ∘ a) (v ∘ b) ω (corrections N Δ ℓ hg u v f P o) := by
  classical
  let c := autPostcompose N Δ ℓ u a
  let d := autPostcompose N Δ ℓ v b
  have hc : {t : Y | ∃ y, a y = c t ∧ b y = d t}.Finite := by
    refine (hfib.preimage' (f := a) (fun x _ => (a).finite_fiber x)).subset ?_
    intro z hz
    exact ⟨b z, (mem_support_correspondencePointDivisor a b _ _).mpr ⟨z,rfl,rfl⟩,
      (mem_support_correspondencePointDivisor a b _ _).mpr hz⟩
  have hd : {t : Y | ∃ y, b y = d t ∧ a y = c t}.Finite :=
    hc.subset (by rintro t ⟨y,h₁,h₂⟩; exact ⟨y,h₂,h₁⟩)
  let t := (((c.finite_fiber o).union (d.finite_fiber o)).image (P).symm).toFinset
  obtain ⟨T, f, ht, hf, hgen, hsep⟩ :=
    exists_genericFrame_off_incidence N Δ ℓ hg u v hfib {E o} t
  have ho : ∀ i, f.point i ≠ E o := fun i => by simpa using hf i
  have hm (z : Y) (hz : (P).symm z ∉ T) : c z ≠ o ∧ d z ≠ o := by
    have hh : ¬ (c z = o ∨ d z = o) := fun h =>
      hz (ht ((((c.finite_fiber o).union (d.finite_fiber o)).image (P).symm).mem_toFinset.mpr ⟨z,h,rfl⟩))
    exact not_or.mp hh
  have hx := heckeKernelExpansion N Δ ℓ hg f T β α (A u) (B v) a b c d o ho
    hgen.forward hgen.good.1 (fun _ hw => hw.first)
    (heckeDerivative_second N Δ ℓ hg) (heckeDerivative_first N Δ ℓ hg)
    (heckeDerivative_firstTranslated N Δ ℓ hg u) (heckeDerivative_secondTranslated N Δ ℓ hg v)
    (heckeSourcePoint_secondTranslated N Δ ℓ hg v) hc
    (fun z hz => ⟨(hm z hz).2, by rintro ⟨y,hy,hy'⟩; exact hz (hsep y z hy hy').2⟩)
  have hy := heckeKernelExpansion N Δ ℓ hg f T α β (B v) (A u) b a d c o ho
    hgen.reverse hgen.good.2 (fun _ hw => hw.second)
    (heckeDerivative_first N Δ ℓ hg) (heckeDerivative_second N Δ ℓ hg)
    (heckeDerivative_secondTranslated N Δ ℓ hg v) (heckeDerivative_firstTranslated N Δ ℓ hg u)
    (heckeSourcePoint_firstTranslated N Δ ℓ hg u) hd
    (fun z hz => ⟨(hm z hz).1, by rintro ⟨y,hy,hy'⟩; exact hz (hsep y z hy' hy).2⟩)
  have he := hx.add hy hc
  rw [degree_firstProjection N ℓ Δ hg hs, degree_secondProjection N ℓ Δ hg hs,
    fibrePoles_aut_comp b d v o rfl, fibrePoles_aut_comp a c u o rfl,
    Nat.cast_add, Nat.cast_one, sub_add_sub_comm, ← smul_add, add_comm (fibrePoles b _)] at he
  exact ⟨f, _, hgen.good, he⟩

/-- The proper-intersection formula over the complex numbers, with
the actual sum of orders on the Hecke cover. -/
theorem heckeIntersectionNumber_add_differentialTrace
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (u v : Aut)
    (hfib : {x : X | ∃ y, y ∈ (pointDivisor N ℓ Δ hg x).support ∧
        v y ∈ (pointDivisor N ℓ Δ hg (u x)).support}.Finite) :
    (heckeIntersectionNumber N Δ ℓ hg u v : ℂ) +
        intersectionDifferentialSum N Δ ℓ u v = 2 * ((ℓ : ℂ) + 1)^2 := by
  let o := Classical.arbitrary X
  obtain ⟨f,ω,hf,hω⟩ := hecke_incidence_expansion N Δ ℓ hg hs u v hfib o
  exact heckeIntersectionNumber_of_expansion N Δ ℓ hg hs u v f P o hf hfib ω hω

/-- Proposition 4.1, the finite-intersection trace identity with positive
local multiplicities, after arbitrary extension of the Tate coefficients. -/
theorem finiteHeckeIntersectionFormula (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (ι : ℚbar →ₐ[ℚ] ℂ) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k] :
    FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι := by
  apply finiteHeckeIntersectionFormula_of_expansions N Δ ℓ hg hs P
  intro u v hfib
  let o := Classical.arbitrary X
  obtain ⟨f,ω,hf,hω⟩ := hecke_incidence_expansion N Δ ℓ hg hs u v hfib o
  exact ⟨f,o,ω,hf,hω⟩

#print axioms hecke_incidence_expansion
#print axioms heckeIntersectionNumber_add_differentialTrace
#print axioms finiteHeckeIntersectionFormula

end
end Paper60.OggPort
