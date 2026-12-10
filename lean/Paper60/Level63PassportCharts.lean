import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.RatFunc.Mobius
import Mathlib.Tactic

/-! # Rational coordinates adapted to the branch fibers -/
namespace Paper60.Level63.Passport
open TauCeti TauCeti.AlgebraicGeometry Polynomial Matrix
open scoped IntermediateField MatrixGroups Polynomial
noncomputable section

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

abbrev finitePlace (t : k) : Place k (RatFunc k) := Place.adicOfIrreducible (irreducible_X_sub_C t)

/-- A rational place on a genus-zero curve can be prescribed as the unique simple pole of
a rational coordinate. -/
theorem exists_chart_at_pole (hF : IsFunctionField k F) (hg : TauCeti.genus k F = 0)
    (P : Place k F) (hp : P.degree = 1) :
    ∃ e : F ≃ₐ[k] RatFunc k, P.map e = Place.infty k := by
  obtain ⟨z, hz⟩ := P.exists_poles_eq_natCast_zsmul_ofPoint hF
    (P.isIntegrallyClosedIn_of_degree_eq_one hp) (n := 1) (by simp [hg])
  have hd : Divisor.poles hF z = WeilDivisor.ofPoint P := by simpa using hz
  have ho : P.ord (z : F) = -1 := by
    have hc := congrArg (fun D : Divisor k F ↦ D.coeff P) hd
    rw [Divisor.coeff_poles, WeilDivisor.coeff_ofPoint_self] at hc
    omega
  have ht : Transcendental k (z : F) := by
    intro halg
    have := P.ord_eq_zero_of_isAlgebraic halg
    omega
  have : FiniteDimensional k⟮(z : F)⟯ F := hF.finiteDimensional_adjoin ht
  have ht' : k⟮(z : F)⟯ = ⊤ := by
    apply IntermediateField.finrank_eq_one_iff_eq_top.mp
    have h := Divisor.degree_poles hF z ht
    rw [hd, Divisor.degree_ofPoint, hp] at h
    exact_mod_cast h.symm
  let e : RatFunc k ≃ₐ[k] F := (RatFunc.algEquivOfTranscendental (z : F) ht).trans
    ((IntermediateField.equivOfEq ht').trans IntermediateField.topEquiv)
  have he : e RatFunc.X = (z : F) := by simp [e]
  refine ⟨e.symm, Place.X_notMem_integers_iff_eq_infty.mp ?_⟩
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_map, AlgEquiv.symm_symm, he, ho]
  decide

private def affineChart {a b : k} (h : a ≠ b) : RatFunc k ≃ₐ[k] RatFunc k :=
  (GeneralLinearGroup.mkOfDetNeZero !![b-a,a;0,1] (by
    simp [Matrix.det_fin_two, sub_ne_zero.mpr h.symm])).mobiusAut

private theorem affineChart_X {a b : k} (h : a ≠ b) : affineChart h RatFunc.X =
    RatFunc.C (b-a)*RatFunc.X+RatFunc.C a := by
  simp [affineChart, GeneralLinearGroup.mobiusAut_X, GeneralLinearGroup.mobius_def,
    RatFunc.mobiusOf_def, GeneralLinearGroup.mkOfDetNeZero]

private theorem affineChart_finite {a b : k} (h : a ≠ b) (t v : k)
    (hv : (b-a)*v+a = t) : (finitePlace t).map (affineChart h) = finitePlace v := by
  let u := affineChart h
  let P := (finitePlace t).map u
  have hba : b-a ≠ 0 := sub_ne_zero.mpr h.symm
  have hC : (RatFunc.C (b-a) : RatFunc k) ≠ 0 := (_root_.map_ne_zero _).mpr hba
  have hX := TauCeti.RatFunc.X_sub_C_ne_zero v
  have he : u (RatFunc.X - RatFunc.C t) = RatFunc.C (b-a) * (RatFunc.X-RatFunc.C v) := by
    rw [map_sub, show u RatFunc.X = _ from affineChart_X h,
      show u (RatFunc.C t) = RatFunc.C t from u.commutes t, ← hv, map_add, map_mul]
    ring
  have h1 : P.ord (u (RatFunc.X-RatFunc.C t)) = 1 :=
    ((finitePlace t).ord_map_apply u _).trans (Place.ord_adicOfIrreducible_X_sub_C_self t)
  rw [he, P.ord_mul hC hX, show P.ord (RatFunc.C (b-a)) = 0 from P.ord_algebraMap _, zero_add] at h1
  apply Place.ord_X_sub_C_pos_iff.mp
  exact h1.symm ▸ zero_lt_one

private theorem affineChart_infty {a b : k} (h : a ≠ b) :
    (Place.infty k).map (affineChart h) = Place.infty k := by
  let u := affineChart h
  let P := (Place.infty k).map u
  apply Place.X_notMem_integers_iff_eq_infty.mp
  intro hx
  have hmem : u RatFunc.X ∈ P.integers := by
    rw [show u RatFunc.X = _ from affineChart_X h]
    exact add_mem (mul_mem (P.algebraMap_mem_integers _) hx) (P.algebraMap_mem_integers _)
  have hbad : RatFunc.X ∈ (Place.infty k).integers := by
    simpa [P, Place.mem_integers_map_iff] using hmem
  exact Place.X_notMem_integers_iff_eq_infty.mpr rfl hbad

/-- An ordered triple of distinct rational places gives a chart with values ∞, 0, and 1. -/
theorem exists_chart_at_three_places (hF : IsFunctionField k F) (hg : TauCeti.genus k F = 0)
    (P Q R : Place k F) (hp : P.degree = 1) (hq : Q.degree = 1) (hr : R.degree = 1)
    (hqp : Q ≠ P) (hrp : R ≠ P) (hqr : Q ≠ R) :
    ∃ e : F ≃ₐ[k] RatFunc k, P.map e = Place.infty k ∧
      Q.map e = finitePlace 0 ∧ R.map e = finitePlace 1 := by
  obtain ⟨e, he⟩ := exists_chart_at_pole hF hg P hp
  have hf (T : Place k F) (ht : T.degree = 1) (hne : T ≠ P) :
      ∃ c : k, T.map e = finitePlace c := by
    apply (Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
      ((T.degree_map e).trans ht)).resolve_left
    intro hz
    exact hne ((Place.mapEquiv e).injective (hz.trans he.symm))
  obtain ⟨a, ha⟩ := hf Q hq hqp
  obtain ⟨b, hb⟩ := hf R hr hrp
  have hab : a ≠ b := by
    rintro rfl
    exact hqr ((Place.mapEquiv e).injective (ha.trans hb.symm))
  refine ⟨e.trans (affineChart hab), ?_, ?_, ?_⟩
  · rw [← Place.map_map, he, affineChart_infty]
  · rw [← Place.map_map, ha, affineChart_finite hab a 0 (by ring)]
  · rw [← Place.map_map, hb, affineChart_finite hab b 1 (by ring)]

section Tower
variable {B E : Type*} [Field B] [Field E] [Algebra k B] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E] [FiniteDimensional B E]

/-- In the chosen coordinates, the image of the source place `T` on the target line. -/
def targetPlace (b : B ≃ₐ[k] RatFunc k) (e : E ≃ₐ[k] RatFunc k)
    (T : Place k (RatFunc k)) : Place k (RatFunc k) :=
  ((T.map e.symm).restrict k B).map b

/-- The pullback of a target function, in the chosen coordinates on both lines. -/
def chartPullback (b : B ≃ₐ[k] RatFunc k) (e : E ≃ₐ[k] RatFunc k) :
    RatFunc k →ₐ[k] RatFunc k :=
  e.toAlgHom.comp ((IsScalarTower.toAlgHom k B E).comp b.symm.toAlgHom)

/-- Normalized orders of pullbacks in rational coordinates are ramification-index multiples. -/
theorem ord_chartPullback (b : B ≃ₐ[k] RatFunc k) (e : E ≃ₐ[k] RatFunc k)
    (T : Place k (RatFunc k)) (w : RatFunc k) :
    T.ord (chartPullback b e w) =
      Place.ramificationIdx B (T.map e.symm) * (targetPlace b e T).ord w := by
  change T.ord (e (algebraMap B E (b.symm w))) = _
  rw [← T.ord_map_apply e.symm, AlgEquiv.symm_apply_apply, Place.ord_algebraMap_restrict k B]
  rfl

open scoped Classical in
/-- A degree-`n` map between rational curves with a single place above infinity is
polynomial after putting that place at infinity. Its degree and all its finite geometric
root multiplicities are the actual ramification indices. -/
theorem polynomial_of_unique_pole (b : B ≃ₐ[k] RatFunc k) (e : E ≃ₐ[k] RatFunc k)
    (hpole : ∀ T, targetPlace b e T = Place.infty k ↔ T = Place.infty k) :
    ∃ p : k[X], algebraMap k[X] (RatFunc k) p = chartPullback b e RatFunc.X ∧
      p.natDegree = Place.ramificationIdx B ((Place.infty k).map e.symm) ∧
      ∀ a c : k, (p-C c).rootMultiplicity a =
        (if targetPlace b e (finitePlace a) = finitePlace c then
          Place.ramificationIdx B ((finitePlace a).map e.symm) else 0) := by
  classical
  obtain ⟨p,hp⟩ := Place.forall_ord_adicOfIrreducible_nonneg_iff.mp
    (show ∀ (q : k[X]) (hq : Irreducible q),
      0 ≤ (Place.adicOfIrreducible hq).ord (chartPullback b e RatFunc.X) from by
      intro q hq
      rw [ord_chartPullback]
      apply mul_nonneg (Int.natCast_nonneg _)
      apply (Place.mem_integers_iff_ord_nonneg _).mp
      by_contra hn
      exact Place.adicOfIrreducible_ne_infty hq ((hpole _).mp
        (Place.X_notMem_integers_iff_eq_infty.mp hn)))
  refine ⟨p, hp, ?_, ?_⟩
  · have hh := ord_chartPullback b e (Place.infty k) RatFunc.X
    rw [← hp, (hpole _).mpr rfl, Place.ord_infty, Place.ord_infty,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_X] at hh
    omega
  · intro a c
    have hmap : algebraMap k[X] (RatFunc k) (p-C c) = chartPullback b e (RatFunc.X-RatFunc.C c) := by
      rw [map_sub, hp, RatFunc.algebraMap_C, map_sub]
      exact congrArg _ ((chartPullback b e).commutes c).symm
    have hpc : p-C c ≠ 0 := by
      intro h
      rw [h, map_zero] at hmap
      exact (_root_.map_ne_zero _).mpr (TauCeti.RatFunc.X_sub_C_ne_zero c) hmap.symm
    have hh := ord_chartPullback b e (finitePlace a) (RatFunc.X-RatFunc.C c)
    rw [← hmap, Place.ord_adicOfIrreducible_algebraMap (irreducible_X_sub_C a)] at hh
    rw [Polynomial.rootMultiplicity_eq_multiplicity, ite_eq_right hpc]
    split_ifs with h
    · rw [h, Place.ord_adicOfIrreducible_X_sub_C_self, mul_one] at hh
      exact_mod_cast hh
    · rw [Place.ord_X_sub_C_eq_zero_of_ne c h (fun H ↦
        Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C a) ((hpole _).mp H)), mul_zero] at hh
      exact_mod_cast hh

end Tower
end
end Paper60.Level63.Passport
