import CheckIntersectionCauchyInterpolation
import Theorems.Thm_AlgebraicCurve_Place_exists_forall_ord_eq_finset
import Theorems.Thm_AlgebraicCurve_Place_ordDiff_D_eq_ord_sub_one
import Theorems.Thm_AlgebraicCurve_Place_ordDiff_eq_ordDifferential
import Theorems.Thm_AlgebraicCurve_Place_D_ne_zero_of_ord_ne_zero
import Theorems.Thm_AlgebraicCurve_Place_ord_add_eq_of_lt
import Theorems.Thm_AlgebraicCurve_Place_ord_algebraMap

/-! # Simple fibers through a prescribed place

Weak approximation and two generic shifts give a rational function with simple
zeros and poles away from any finite exceptional set and with a chosen zero.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof
open P2MW.S_AlgebraicCurve_exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero.ThirdKindResidueDivisor.Place
noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
  [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
local notation "Reg" => ↥(regularDifferentials K F)
local notation "ΩF" => Ω[F⁄K]


variable {n : ℕ} (f : Frame K F n)
variable (hfg : ∃ x : F, Transcendental K x ∧
  FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)

omit [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] in
private theorem bad_shift (t : F) (v : Place K F) :
    ∃ c : K, ∀ b : K, 0 < v.ord (t + algebraMap K F b) → b = c := by
  by_cases h : ∃ c : K, 0 < v.ord (t + algebraMap K F c)
  · obtain ⟨c,hc⟩ := h
    refine ⟨c,fun b hb ↦ ?_⟩
    by_contra he
    have hu : t + algebraMap K F c ≠ 0 := by
      intro hz
      rw [hz, v.ord_zero] at hc
      exact lt_irrefl _ hc
    have hh := v.ord_add_eq_of_lt ((map_ne_zero (algebraMap K F)).mpr (sub_ne_zero.mpr he)) hu
      (by rw [v.ord_algebraMap]; exact hc)
    rw [v.ord_algebraMap, map_sub,
      show algebraMap K F b - algebraMap K F c + (t + algebraMap K F c) =
        t + algebraMap K F b by ring] at hh
    exact hb.ne' hh
  exact ⟨0,fun b hb ↦ False.elim (h ⟨b,hb⟩)⟩

include hfg in
/-- A generic shift preserves the poles and has only simple zeros, away from a
prescribed finite set. The same shift also moves all the original zeros. -/
theorem exists_simple_shift (S : Finset (Place K F)) (t : F) (w : Place K F)
    (hw : w.ord t ≠ 0) :
    ∃ c : K, t + algebraMap K F c ≠ 0 ∧ ∀ v : Place K F,
      v.ord (t + algebraMap K F c) = min (v.ord t) 0 ∨
      (v.ord t = 0 ∧ v ∉ S ∧ v.ord (t + algebraMap K F c) = 1) := by
  classical
  obtain ⟨x,hx,hfd⟩ := hfg
  let : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  have ht : t ≠ 0 := by
    intro he
    exact hw (by rw [he,w.ord_zero])
  have hd : D K F t ≠ 0 := Place.D_ne_zero_of_ord_ne_zero x w hw
  let E := canonicalDivisorOf hd
  choose b hb using bad_shift (K := K) t
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (insert 0 ((S ∪ E.support).image b))
  rw [Finset.mem_insert, not_or] at hc
  have hc' : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc.1
  have hh : t + algebraMap K F c ≠ 0 := by
    intro he
    have h := congrArg (D K F) he
    rw [map_add, Derivation.map_algebraMap, add_zero, map_zero] at h
    exact hd h
  refine ⟨c,hh,fun v ↦ ?_⟩
  rcases lt_trichotomy (v.ord t) 0 with h|h|h
  · left
    rw [min_eq_left h.le, v.ord_add_eq_of_lt ht hc' (by rw [v.ord_algebraMap]; exact h)]
  · have hm := mem_of_ord_nonneg v (f := t) h.ge
    have hnn := ord_nonneg_of_mem v (add_mem hm (v.algebraMap_mem' c))
    rcases hnn.eq_or_lt with hz|hz
    · left
      rw [h,min_self,hz]
    · have hnot : v ∉ S ∪ E.support := fun he ↦
        hc.2 (Finset.mem_image.mpr ⟨v,he,(hb v c hz).symm⟩)
      rw [Finset.mem_union, not_or] at hnot
      refine Or.inr ⟨h,hnot.1,?_⟩
      have hzero : E v = 0 := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hnot.2)
      have hd' := Place.ordDiff_D_eq_ord_sub_one x v hz.ne'
      rw [map_add, Derivation.map_algebraMap, add_zero, v.ordDiff_eq_ordDifferential,
          ← canonicalDivisorOf_apply hd, hzero] at hd'
      omega
  · left
    rw [min_eq_right h.le, add_comm, v.ord_add_eq_of_lt hc' ht (by rw [v.ord_algebraMap]; exact h),
        v.ord_algebraMap]

include hfg in
/-- A pencil through a specified zero with no other base zeros has a member
with reduced zero divisor, avoiding the given finite set. -/
theorem exists_simple_zeros (S : Finset (Place K F)) (w : Place K F) (hw : w ∉ S) :
    ∃ y : F, y ≠ 0 ∧ w.ord y = 1 ∧ (∀ v : Place K F, v.ord y ≤ 1) ∧
      ∀ v ∈ S, v.ord y ≤ 0 := by
  classical
  let : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  let t := w.dCoordFn
  have ht : t ≠ 0 := dCoordFn_ne_zero w
  have htw : w.ord t = 1 := w.ord_dCoordFn
  obtain ⟨E,hE,_⟩ := HasPrincipalDivisors.exists_divisor (K := K) t ht
  obtain ⟨g,hg,hgv⟩ := Place.exists_forall_ord_eq_finset (insert w E.support)
    (fun v ↦ if v = w then 2 else 0)
  have hgw : w.ord g = 2 := by simpa using hgv w (Finset.mem_insert_self _ _)
  have hmin (v : Place K F) (hv : v ≠ w) : min (v.ord t) (v.ord g) ≤ 0 := by
    by_cases h : v.ord t = 0
    · exact min_le_of_left_le h.le
    have hmem : v ∈ E.support := Finsupp.mem_support_iff.mpr ((hE v).symm ▸ h)
    have hzero := hgv v (Finset.mem_insert_of_mem hmem)
    rw [ite_eq_right hv] at hzero
    exact min_le_of_right_le hzero.le
  let z := t / g
  have hz (v : Place K F) : v.ord z = v.ord t - v.ord g := by
    rw [show z = t * g⁻¹ from div_eq_mul_inv _ _, v.ord_mul ht (inv_ne_zero hg), v.ord_inv,
        sub_eq_add_neg]
  have hwz : w.ord z = -1 := by rw [hz,htw,hgw]; norm_num
  obtain ⟨c,hc,hcv⟩ := exists_simple_shift hfg S z w (by rw [hwz]; norm_num)
  let y := (z + algebraMap K F c) * g
  have hy (v : Place K F) :
      v.ord y = v.ord (z + algebraMap K F c) + v.ord g := v.ord_mul hc hg
  have hyw : w.ord y = 1 := by
    rw [hy, hgw]
    rcases hcv w with hv|⟨hv,_⟩ <;> omega
  refine ⟨y,mul_ne_zero hc hg,hyw,?_,?_⟩
  · intro v
    by_cases he : v = w
    · exact he.symm ▸ hyw.le
    have h := hmin v he
    have hh := hz v
    rw [hy]
    rcases hcv v with hv|⟨hv,_,hv'⟩ <;> omega
  · intro v hv
    have h := hmin v (by rintro rfl; contradiction)
    have hh := hz v
    rw [hy]
    rcases hcv v with hv'|⟨_,hnot,_⟩
    · omega
    · exact False.elim (hnot hv)

include hfg in
/-- There is a function with simple zeros and poles, with one prescribed zero
and with order zero at every place in the exceptional set. -/
theorem exists_simple_divisor (S : Finset (Place K F)) (w : Place K F) (hw : w ∉ S) :
    ∃ h : F, h ≠ 0 ∧ w.ord h = 1 ∧ (∀ v : Place K F, -1 ≤ v.ord h ∧ v.ord h ≤ 1) ∧
      ∀ v ∈ S, v.ord h = 0 := by
  obtain ⟨y,hy,hyw,hyv,hyS⟩ := exists_simple_zeros hfg S w hw
  obtain ⟨c,hc,hcv⟩ := exists_simple_shift hfg S y⁻¹ w (by rw [w.ord_inv,hyw]; norm_num)
  refine ⟨(y⁻¹ + algebraMap K F c)⁻¹, inv_ne_zero hc, ?_, ?_, ?_⟩
  · rw [w.ord_inv]
    have := w.ord_inv y
    rcases hcv w with hv|⟨hv,_⟩ <;> omega
  · intro v
    rw [v.ord_inv]
    have := v.ord_inv y
    have hh := hyv v
    rcases hcv v with hv|⟨_,_,hv⟩ <;> omega
  · intro v hv
    rw [v.ord_inv]
    have := v.ord_inv y
    have hh := hyS v hv
    rcases hcv v with hz|⟨_,hnot,_⟩
    · omega
    · exact False.elim (hnot hv)

omit [CharZero K] [HasCanonicalDivisor (K := K) (F := F)] in
/-- A function with reduced zeros and poles has equally many of each. -/
theorem simple_divisor_index {h : F} (hh : h ≠ 0)
    (hv : ∀ v : Place K F, -1 ≤ v.ord h ∧ v.ord h ≤ 1) :
    ∃ (d : ℕ) (P Q : Fin d → Place K F), Function.Injective P ∧ Function.Injective Q ∧
      (∀ i, (P i).ord h = -1) ∧ (∀ i, (Q i).ord h = 1) ∧
      (∀ v : Place K F, v.ord h = -1 → ∃ i, P i = v) ∧
      (∀ v : Place K F, v.ord h = 1 → ∃ i, Q i = v) := by
  classical
  let : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  obtain ⟨E,hE,hD⟩ := HasPrincipalDivisors.exists_divisor (K := K) h hh
  let A := E.support.filter fun v ↦ v.ord h = -1
  let B := E.support.filter fun v ↦ v.ord h = 1
  have hc : B.card = A.card := by
    have hs : Divisor.degree E = (B.card : ℤ) - (A.card : ℤ) := by
      dsimp only [A,B]
      rw [Divisor.degree_eq_sum_support, ← Finset.sum_boole, ← Finset.sum_boole,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hE, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
      have := hv v
      split_ifs <;> omega
    omega
  let a := A.equivFin.symm
  let b := (Finset.equivFinOfCardEq hc).symm
  refine ⟨A.card, fun i ↦ (a i).1, fun i ↦ (b i).1, Subtype.val_injective.comp a.injective,
    Subtype.val_injective.comp b.injective, fun i ↦ (Finset.mem_filter.mp (a i).2).2,
    fun i ↦ (Finset.mem_filter.mp (b i).2).2, ?_, ?_⟩
  · intro v he
    have ha : v ∈ A := Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (by rw [hE,he]; norm_num), he⟩
    exact ⟨a.symm ⟨v,ha⟩, congrArg Subtype.val (a.apply_symm_apply _)⟩
  · intro v he
    have hb : v ∈ B := Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (by rw [hE,he]; norm_num), he⟩
    exact ⟨b.symm ⟨v,hb⟩, congrArg Subtype.val (b.apply_symm_apply _)⟩

include hfg in
/-- The simple fibers used in interpolation exist through every admissible
moving place, with both fibers avoiding any further finite set. -/
theorem Frame.exists_simpleFibers_avoiding {o w : Place K F} (ho : ∀ i, f.point i ≠ o)
    (hw : ∀ i, f.point i ≠ w) (hwo : w ≠ o) (S : Finset (Place K F)) (hS : w ∉ S) :
    ∃ (d : ℕ) (P Q : Fin d → Place K F) (h : F) (j : Fin d), SimpleFibers f o P Q h ∧
      Q j = w ∧ (∀ i, P i ∉ S) ∧ ∀ i, Q i ∉ S := by
  classical
  let U := insert o (S ∪ Finset.univ.image f.point)
  have hu : w ∉ U := by
    simp [U,hwo,hS,hw]
  obtain ⟨h,hh,hw',hv,hU⟩ := exists_simple_divisor hfg U w hu
  obtain ⟨d,P,Q,hP,hQ,hp,hq,hp',hq'⟩ := simple_divisor_index hh hv
  obtain ⟨j,hj⟩ := hq' w hw'
  have hpn (i : Fin d) : P i ∉ U := by
    intro he
    have := hU _ he
    rw [hp] at this
    norm_num at this
  have hqn (i : Fin d) : Q i ∉ U := by
    intro he
    have := hU _ he
    rw [hq] at this
    norm_num at this
  simp only [U,Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, not_or, not_exists] at hpn hqn
  refine ⟨d,P,Q,h,j,⟨ho,fun i ↦ (hpn i).2.2, fun i ↦ (hqn i).2.2,
    fun i ↦ (hpn i).1, fun i ↦ (hqn i).1, hP,hQ,hh,hp,hq,?_⟩, hj,
    fun i ↦ (hpn i).2.1,fun i ↦ (hqn i).2.1⟩
  intro v he
  have := hv v
  by_contra hneg
  obtain ⟨i,hi⟩ := hp' v (by omega)
  exact he i hi.symm

#print axioms exists_simple_shift
#print axioms exists_simple_zeros
#print axioms exists_simple_divisor
#print axioms simple_divisor_index
#print axioms Frame.exists_simpleFibers_avoiding

end
end Paper60.OggPort.Cauchy
