import Paper60.X13ModelWork.SexticExtension.Result
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Automorphism
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.RatFunc.Mobius

/-! The Möbius action on the rational subfield of a hyperelliptic function field. -/

namespace Paper60.IndependentWork.QuadraticMobius

open Polynomial
open X13ModelWork.SexticExtension
open scoped IntermediateField

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A square root of the polynomial evaluated at a transcendental coordinate generates the
function field together with that coordinate. -/
structure Model (p : K[X]) (x y : F) : Prop where
  transcendental : Transcendental K x
  square : y ^ 2 = aeval x p
  generates : K⟮x, y⟯ = ⊤

namespace Model

variable {p : K[X]} {x y : F} (m : Model p x y)

include m in
private theorem generates_over_adjoin : K⟮x⟯⟮y⟯ = ⊤ := by
  apply top_unique
  intro z _
  change z ∈ (K⟮x⟯⟮y⟯).restrictScalars K
  rw [IntermediateField.adjoin_simple_adjoin_simple, m.generates]
  trivial

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem fieldRange : (ratFuncEmb x m.transcendental).fieldRange = K⟮x⟯ := by
  ext z
  exact mem_range_ratFuncEmb_iff m.transcendental z

private theorem not_isSquare (hp : Squarefree p) (hpos : 0 < p.natDegree) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) p) := by
  obtain ⟨q, hq, hqp⟩ := WfDvdMonoid.exists_irreducible_factor
    (Polynomial.not_isUnit_of_natDegree_pos p hpos) hp.ne_zero
  have hd : q.degree ≠ 0 := by
    rw [degree_eq_natDegree hq.ne_zero]
    exact_mod_cast hq.natDegree_pos.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hd
  have hrp : p.IsRoot r := hr.dvd hqp
  exact not_isSquare_ratFunc_of_separable
    ((PerfectField.separable_iff_squarefree).mpr hp) hrp

include m in
theorem finrank (hp : Squarefree p) (hpos : 0 < p.natDegree) :
    Module.finrank K⟮x⟯ F = 2 := by
  have h := finrank_adjoin_of_sq_eq (not_isSquare hp hpos) m.transcendental m.square
  rwa [m.generates_over_adjoin, IntermediateField.finrank_top'] at h

include m in
/-- The subgroup fixing the rational subfield has order two. -/
theorem card_fixing (hp : Squarefree p) (hpos : 0 < p.natDegree) :
    Nat.card K⟮x⟯.fixingSubgroup = 2 := by
  let E := K⟮x⟯
  have h₂ : Module.finrank E F = 2 := m.finrank hp hpos
  let : CharZero E := Algebra.charZero_of_charZero K E
  let : Algebra.IsQuadraticExtension E F := ⟨h₂⟩
  exact IntermediateField.natCard_fixingSubgroup_of_finrank_eq_two E h₂

include m in
private theorem notMem (hp : Squarefree p) (hpos : 0 < p.natDegree) : y ∉ K⟮x⟯ :=
  notMem_adjoin_of_sq_eq (not_isSquare hp hpos) m.transcendental m.square

private abbrev ratFuncAlgebra : Algebra (RatFunc K) F :=
  (ratFuncEmb x m.transcendental).toRingHom.toAlgebra

omit [CharZero K] [IsAlgClosed K] in
private theorem scalarTower :
    letI := m.ratFuncAlgebra
    IsScalarTower K (RatFunc K) F :=
  letI := m.ratFuncAlgebra
  IsScalarTower.of_algebraMap_eq fun c ↦ (ratFuncEmb x m.transcendental).commutes c |>.symm

include m in
omit [IsAlgClosed K] in
/-- The genus of the stated even- or odd-degree squarefree model. -/
theorem genus (hp : Squarefree p) (hpos : 0 < p.natDegree) :
    TauCeti.genus K F = (p.natDegree - 1) / 2 := by
  let : Algebra (RatFunc K) F := m.ratFuncAlgebra
  let : IsScalarTower K (RatFunc K) F := m.scalarTower
  have hsq : y ^ 2 = algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p) :=
    m.square.trans (ratFuncEmb_algebraMap m.transcendental p).symm
  have hgen : (RatFunc K)⟮y⟯ = ⊤ := by
    let E := (RatFunc K)⟮y⟯
    have hx : x ∈ E := by
      rw [← ratFuncEmb_X m.transcendental]
      exact IntermediateField.algebraMap_mem E RatFunc.X
    have hy : y ∈ E := IntermediateField.mem_adjoin_simple_self (RatFunc K) y
    have h : K⟮x, y⟯ ≤ E.restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz :
        z = x ∨ z = y) with rfl | rfl
      · exact hx
      · exact hy
    rw [m.generates] at h
    exact top_unique fun _ hz ↦ h hz
  exact TauCeti.genus_eq_of_sq_eq two_ne_zero hp hpos hgen hsq

variable (hp : Squarefree p) (hdeg : 5 ≤ p.natDegree)

include m hp hdeg in
theorem map_adjoin (σ : F ≃ₐ[K] F) :
    K⟮x⟯.map σ.toAlgHom = K⟮x⟯ := by
  have hpos : 0 < p.natDegree := by omega
  have h₂ := m.finrank hp hpos
  have hF : TauCeti.IsFunctionField K F :=
    ⟨x, m.transcendental, Module.finite_of_finrank_pos (by rw [h₂]; decide)⟩
  apply TauCeti.map_adjoin_eq_self_of_finrank_adjoin_eq_two hF
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed _ m.transcendental h₂ σ
  rw [m.genus hp hpos]
  omega

include m hp hdeg in
private theorem apply_mem_adjoin_iff (σ : F ≃ₐ[K] F) (z : F) :
    σ z ∈ K⟮x⟯ ↔ z ∈ K⟮x⟯ := by
  constructor
  · intro h
    rw [← m.map_adjoin hp hdeg σ] at h
    obtain ⟨w, hw, he⟩ := h
    rwa [← σ.injective he]
  · intro h
    rw [← m.map_adjoin hp hdeg σ]
    exact ⟨z, h, rfl⟩

include hp hdeg in
/-- Each automorphism sends the first coordinate by a linear fractional transformation. -/
theorem exists_mobius (σ : F ≃ₐ[K] F) :
    ∃ a b c d : K, a * d - b * c ≠ 0 ∧
      σ x = ratFuncEmb x m.transcendental (RatFunc.mobiusOf a b c d) := by
  let e := ratFuncEmb x m.transcendental
  have hx : σ x ∈ K⟮x⟯ :=
    (m.apply_mem_adjoin_iff hp hdeg σ _).mpr (IntermediateField.mem_adjoin_simple_self K x)
  rw [← m.fieldRange] at hx
  obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.mp hx
  have htop : K⟮r⟯ = ⊤ := by
    apply IntermediateField.map_injective e
    rw [IntermediateField.adjoin_map, Set.image_singleton, show e r = σ x from hr,
      ← AlgHom.fieldRange_eq_map, show e.fieldRange = K⟮x⟯ from m.fieldRange,
      ← m.map_adjoin hp hdeg σ, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  obtain ⟨a, b, c, d, hdet, hm⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top htop
  exact ⟨a, b, c, d, hdet, by rw [hm, hr]⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem apply_eq_neg_of_ne_one {E : IntermediateField K F}
    (hdeg : Module.finrank E F = 2) {z : F} (hz : z ∉ E) (hz2 : z ^ 2 ∈ E)
    {τ : F ≃ₐ[E] F} (hτ : τ ≠ 1) : τ z = -z := by
  have hs : τ z ^ 2 = z ^ 2 := by
    rw [← map_pow]
    exact τ.commutes ⟨_, hz2⟩
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left fun he ↦ hτ ?_
  have htop : E⟮z⟯ = ⊤ := by
    let : IsSimpleOrder (IntermediateField E F) :=
      IntermediateField.isSimpleOrder_of_finrank_prime E F (by rw [hdeg]; decide)
    exact (eq_bot_or_eq_top _).resolve_left fun hb ↦ hz <| by
      obtain ⟨r, rfl⟩ := IntermediateField.adjoin_simple_eq_bot_iff.mp hb
      exact r.property
  apply TauCeti.IntermediateField.algEquiv_ext_of_adjoin_eq_top htop
  intro w hw
  rw [Set.mem_singleton_iff] at hw
  subst w
  exact he

include hp hdeg in
/-- The image of the second coordinate is a rational-function multiple of that coordinate. -/
theorem exists_apply_y (σ : F ≃ₐ[K] F) :
    ∃ v : RatFunc K, σ y = ratFuncEmb x m.transcendental v * y := by
  let E := K⟮x⟯
  have hpos : 0 < p.natDegree := by omega
  have h₂ : Module.finrank E F = 2 := m.finrank hp hpos
  let : CharZero E := Algebra.charZero_of_charZero K E
  let : Algebra.IsQuadraticExtension E F := ⟨h₂⟩
  have hy : y ∉ E := m.notMem hp hpos
  have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ E.zero_mem)
  have hy2 : y ^ 2 ∈ E := by
    change y ^ 2 ∈ K⟮x⟯
    rw [m.square, ← m.fieldRange]
    exact AlgHom.mem_fieldRange.mpr
      ⟨algebraMap K[X] (RatFunc K) p, ratFuncEmb_algebraMap m.transcendental p⟩
  have hσy : σ y ∉ E := fun h ↦ hy ((m.apply_mem_adjoin_iff hp hdeg σ y).mp h)
  have hσy2 : σ y ^ 2 ∈ E := by
    rw [← map_pow]
    exact (m.apply_mem_adjoin_iff hp hdeg σ _).mpr hy2
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := E) (σ y / y)).mpr (by
    intro τ
    by_cases hτ : τ = 1
    · simp [hτ]
    rw [map_div₀, apply_eq_neg_of_ne_one h₂ hσy hσy2 hτ,
      apply_eq_neg_of_ne_one h₂ hy hy2 hτ, neg_div_neg_eq])
  have hr' : σ y / y ∈ (ratFuncEmb x m.transcendental).fieldRange := by
    rw [m.fieldRange, ← hr]
    exact r.property
  obtain ⟨v, hv⟩ := AlgHom.mem_fieldRange.mp hr'
  exact ⟨v, ((eq_div_iff hy0).mp hv).symm⟩

end Model

end

end Paper60.IndependentWork.QuadraticMobius
