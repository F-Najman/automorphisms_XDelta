import CheckSpecialFrobeniusTransport
import Definitions.Def_AlgebraicCurve_PlaceEvaluationAlgebra

/-! # Tame automorphisms preserving rational places

At a rational fixed place the linear term in a local parameter gives a character.
Its kernel acts trivially on every graded piece of the valuation filtration.
Summing the translates of a difference proves that the kernel is trivial in
a group of order prime to the characteristic. Commutation with coefficient
Frobenius forces the character values to be fixed by that Frobenius.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.Specialization

open AlgebraicCurve
open scoped Pointwise
noncomputable section

namespace Tangent

variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Place K F)
  (hv : v.IsRational)

include hv in
/-- Equivariance of evaluation in the residue field, also for the coefficient automorphism. -/
theorem eval_smul (g : SemilinearAut K F) (hg : g • v = v)
    {x : F} (hx : x ∈ v.toValuationSubring) :
    v.evalAt (g • x) = SemilinearAut.baseAut g (v.evalAt x) := by
  have hm : g • x ∈ (g • v).toValuationSubring :=
    ValuationSubring.smul_mem_pointwise_smul g x v.toValuationSubring hx
  have hr : (g • v).IsRational := hg.symm ▸ hv
  suffices (g • v).evalAt (g • x) = SemilinearAut.baseAut g (v.evalAt x) by
    rwa [hg] at this
  apply (g • v).algebraMap_residueField_injective
  rw [(g • v).algebraMap_evalAt hr hm,
    ← SemilinearAut.smulResidueRingEquiv_algebraMap, v.algebraMap_evalAt hv hx]
  change _ = IsLocalRing.ResidueField.mapEquiv
    (SemilinearAut.smulValuationSubringEquiv g v.toValuationSubring) _
  rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
  exact congrArg _ (Subtype.ext rfl)

theorem mem_smul (g : SemilinearAut K F) (hg : g • v = v)
    {x : F} (hx : x ∈ v.toValuationSubring) : g • x ∈ v.toValuationSubring := by
  have hm : g • x ∈ (g • v).toValuationSubring :=
    ValuationSubring.smul_mem_pointwise_smul g x v.toValuationSubring hx
  rwa [hg] at hm

theorem ord_ratio (g : SemilinearAut K F) (hg : g • v = v)
    {x : F} (hx : x ≠ 0) : v.ord (g • x / x) = 0 := by
  have he := SemilinearAut.ord_smul g v x
  rw [hg] at he
  rw [div_eq_mul_inv, v.ord_mul (show g • x ≠ 0 from (map_ne_zero (SemilinearAut.toRingAut g)).mpr hx)
    (inv_ne_zero hx), he, v.ord_inv, add_neg_cancel]

theorem ratio_mem (g : SemilinearAut K F) (hg : g • v = v)
    {x : F} (hx : x ≠ 0) : g • x / x ∈ v.toValuationSubring :=
  v.mem_toValuationSubring_of_ord_nonneg_alt
    (div_ne_zero ((map_ne_zero (SemilinearAut.toRingAut g)).mpr hx) hx)
    (ord_ratio v g hg hx).ge

/-- Leading coefficient of the action on a given nonzero function. -/
def ratio (g : SemilinearAut K F) (x : F) := v.evalAt (g • x / x)

include hv in
theorem ratio_ne_zero (g : SemilinearAut K F) (hg : g • v = v)
    {x : F} (hx : x ≠ 0) : ratio v g x ≠ 0 :=
  v.evalAt_ne_zero_of_ord_eq_zero hv
    (div_ne_zero ((map_ne_zero (SemilinearAut.toRingAut g)).mpr hx) hx)
    (ord_ratio v g hg hx)

include hv in
theorem ratio_mul (g : SemilinearAut K F) (hg : g • v = v)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ratio v g (x * y) = ratio v g x * ratio v g y := by
  unfold ratio
  rw [← v.evalAt_mul_of_mem hv (ratio_mem v g hg hx) (ratio_mem v g hg hy),
    SemilinearAut.smul_def, SemilinearAut.smul_def, SemilinearAut.smul_def, map_mul, div_mul_div_comm]

def coeff (g : SemilinearAut K F) (hg : g • v = v) : Fˣ →* Kˣ where
  toFun x := Units.mk0 _ (ratio_ne_zero v hv g hg x.ne_zero)
  map_one' := Units.ext (by
    change ratio v g (1 : F) = 1
    rw [ratio, SemilinearAut.smul_def, map_one, div_one, v.evalAt_one])
  map_mul' x y := Units.ext (ratio_mul v hv g hg x.ne_zero y.ne_zero)

include hv in
theorem ratio_of_ord_zero (g : SemilinearAut K F) (hg : g • v = v)
    (hb : SemilinearAut.baseAut g = 1) {x : F} (hx : x ≠ 0) (ho : v.ord x = 0) :
    ratio v g x = 1 := by
  have hm := v.mem_toValuationSubring_of_ord_nonneg_alt hx ho.ge
  apply mul_right_cancel₀ (v.evalAt_ne_zero_of_ord_eq_zero hv hx ho)
  rw [ratio, ← v.evalAt_mul_of_mem hv (ratio_mem v g hg hx) hm, div_mul_cancel₀ _ hx,
    eval_smul v hv g hg hm, hb, one_mul]
  rfl

include hv in
theorem ratio_of_param (g : SemilinearAut K F) (hg : g • v = v)
    (hb : SemilinearAut.baseAut g = 1) {t : F} (ht : t ≠ 0) (ho : v.ord t = 1)
    {x : F} (hx : x ≠ 0) : ratio v g x = ratio v g t ^ v.ord x := by
  let m := v.ord x
  have hn := zpow_ne_zero m ht
  have hu : v.ord (x / t ^ m) = 0 := by
    rw [div_eq_mul_inv, v.ord_mul hx (inv_ne_zero hn), v.ord_inv, v.ord_zpow, ho, mul_one]
    exact add_neg_cancel _
  have hp := congrArg (fun u : Kˣ => (u : K)) (map_zpow (coeff v hv g hg) (Units.mk0 t ht) m)
  simp only [Units.val_zpow_eq_zpow_val, coeff, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0] at hp
  have h := ratio_mul v hv g hg (div_ne_zero hx hn) hn
  rw [div_mul_cancel₀ _ hn, ratio_of_ord_zero v hv g hg hb (div_ne_zero hx hn) hu, one_mul] at h
  exact h.trans hp

variable {G : Type} [Group G] (i : G →* (F ≃ₐ[K] F))
  (hs : ∀ g, SemilinearAut.ofAlgAut (i g) • v = v)
  {t : F} (ht : t ≠ 0)

local notation "A" => SemilinearAut.ofAlgAut

include hv hs ht in
theorem ratio_product (g h : G) :
    ratio v (A (i (g * h))) t = ratio v (A (i g)) t * ratio v (A (i h)) t := by
  have hm := ratio_mem v _ (hs h) ht
  have he := eval_smul v hv _ (hs g) hm
  rw [SemilinearAut.baseAut_ofAlgAut] at he
  change _ = v.evalAt _ at he
  unfold ratio
  rw [← he, ← v.evalAt_mul_of_mem hv (ratio_mem v _ (hs g) ht) (mem_smul v _ (hs g) hm),
    map_mul, SemilinearAut.ofAlgAut_smul, AlgEquiv.mul_apply, SemilinearAut.ofAlgAut_smul,
    SemilinearAut.ofAlgAut_smul, SemilinearAut.ofAlgAut_smul, map_div₀]
  have hn : i g t ≠ 0 := (map_ne_zero _).mpr ht
  field_simp

def character : G →* Kˣ where
  toFun g := Units.mk0 _ (ratio_ne_zero v hv _ (hs g) ht)
  map_one' := Units.ext (by
    change ratio v (A (i 1)) t = 1
    rw [ratio, map_one, map_one, one_smul, div_self ht, v.evalAt_one])
  map_mul' g h := Units.ext (ratio_product v hv i hs ht g h)

include hv in
theorem eval_sum (n : ℕ) (f : ℕ → F) (hf : ∀ m, f m ∈ v.toValuationSubring) :
    v.evalAt (∑ m ∈ Finset.range n, f m) = ∑ m ∈ Finset.range n, v.evalAt (f m) := by
  apply v.algebraMap_residueField_injective
  rw [v.algebraMap_evalAt hv (sum_mem fun m _ => hf m), map_sum]
  simp_rw [fun m => v.algebraMap_evalAt hv (hf m)]
  rw [← map_sum]
  exact congrArg _ (Subtype.ext (by simp))

include hv hs ht in
theorem character_injective (hi : Function.Injective i) (ho : v.ord t = 1)
    (htame : (Nat.card G : K) ≠ 0) : Function.Injective (character v hv i hs ht) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply hi
  rw [map_one]
  ext x
  change i g x = x
  by_contra hn
  let y := i g x - x
  have hy : y ≠ 0 := sub_ne_zero.mpr hn
  let f := fun m : ℕ => i (g ^ m) y / y
  have hm (m : ℕ) : f m ∈ v.toValuationSubring := ratio_mem v _ (hs (g ^ m)) hy
  have he (m : ℕ) : v.evalAt (f m) = 1 := by
    change ratio v (A (i (g ^ m))) y = 1
    rw [ratio_of_param v hv _ (hs _) (SemilinearAut.baseAut_ofAlgAut _) ht ho hy]
    have hr : character v hv i hs ht (g ^ m) = 1 := by rw [map_pow, hg, one_pow]
    have hr' : ratio v (A (i (g ^ m))) t = 1 := congrArg Units.val hr
    rw [hr', one_zpow]
  have hzero : (∑ m ∈ Finset.range (Nat.card G), f m) = 0 := by
    have htel (m : ℕ) : f m = i (g ^ (m+1)) x / y - i (g ^ m) x / y := by
      unfold f
      rw [← sub_div, pow_succ, map_mul, AlgEquiv.mul_apply, show y = i g x - x from rfl, map_sub]
    simp_rw [htel]
    rw [Finset.sum_range_sub (fun m => i (g ^ m) x / y), pow_card_eq_one', pow_zero, sub_self]
  have hsum := eval_sum v hv (Nat.card G) f hm
  rw [hzero] at hsum
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  apply htame
  rw [← hsum]
  apply v.algebraMap_residueField_injective
  rw [v.algebraMap_evalAt hv (zero_mem _), map_zero]
  exact map_zero _

include hv hs ht in
theorem char_fixed (ho : v.ord t = 1)
    (φ : SemilinearAut K F) (hp : φ • v = v)
    (hcomm : ∀ g x, φ • (i g x) = i g (φ • x)) (g : G) :
    SemilinearAut.baseAut φ (ratio v (A (i g)) t) = ratio v (A (i g)) t := by
  have hn : φ • t ≠ 0 := (map_ne_zero (SemilinearAut.toRingAut φ)).mpr ht
  have he := SemilinearAut.ord_smul φ v t
  rw [hp, ho] at he
  have hh := ratio_of_param v hv _ (hs g) (SemilinearAut.baseAut_ofAlgAut _) ht ho hn
  rw [he, zpow_one] at hh
  refine Eq.trans ?_ hh
  unfold ratio
  rw [← eval_smul v hv _ hp (ratio_mem v _ (hs g) ht),
    SemilinearAut.ofAlgAut_smul, SemilinearAut.ofAlgAut_smul]
  change v.evalAt ((SemilinearAut.toRingAut φ) (i g t / t)) = _
  rw [map_div₀]
  exact congrArg v.evalAt (congrArg (· / (φ • t)) (hcomm g t))

include hv hs in
/-- The order of a tame group fixing a rational place divides the size of
the multiplicative group of the residue constants fixed by Frobenius. -/
theorem inertia_dvd [Finite G] (hi : Function.Injective i)
    (htame : (Nat.card G : K) ≠ 0) {q : ℕ} (φ : SemilinearAut K F) (hp : φ • v = v)
    (hφ : ∀ a, SemilinearAut.baseAut φ a = a ^ (q + 1))
    (hcomm : ∀ g x, φ • (i g x) = i g (φ • x)) :
    Nat.card G ∣ q := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have ht : (π : F) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have ho := v.ord_coe_irreducible hπ
  let χ := character v hv i hs ht
  have hinj : Function.Injective χ := character_injective v hv i hs ht hi ho htame
  have : Finite χ.range := Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  have : IsCyclic G := isCyclic_of_injective χ.rangeRestrict
    (fun a b e => hinj (congrArg Subtype.val e))
  rw [← IsCyclic.exponent_eq_card, Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro g
  apply hinj
  rw [map_pow, map_one]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  apply mul_right_cancel₀ (χ g).ne_zero
  rw [← pow_succ, one_mul, ← hφ]
  exact char_fixed v hv i hs ht ho φ hp hcomm g

end Tangent

/-- Orbit–stabilizer on the Frobenius-fixed places. If there are `n` such places,
a tame finite group commuting with the `q+1` power Frobenius has order dividing `n*q`. -/
theorem card_dvd_fixed_mul (G : Type) [Group G] [Finite G]
    {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
    (i : G →* (F ≃ₐ[K] F)) (hi : Function.Injective i) {q n : ℕ}
    (φ : SemilinearAut K F) (hφ : ∀ a, SemilinearAut.baseAut φ a = a ^ (q+1))
    (hcomm : ∀ g x, φ • (i g x) = i g (φ • x))
    (hcard : Nat.card {v : Place K F // φ • v = v} = n)
    (htame : (Nat.card G : K) ≠ 0) : Nat.card G ∣ n * q := by
  classical
  let X := {v : Place K F // φ • v = v}
  by_cases hn : n = 0
  · rw [hn, zero_mul]; exact dvd_zero _
  have : Finite X := Nat.finite_of_card_ne_zero (hcard ▸ hn)
  have hc (g : G) : φ * SemilinearAut.ofAlgAut (i g) = SemilinearAut.ofAlgAut (i g) * φ := by
    apply Subtype.ext
    apply Prod.ext
    · apply RingEquiv.ext
      exact hcomm g
    · rfl
  let : MulAction G X := {
    smul := fun g x => ⟨SemilinearAut.ofAlgAut (i g) • x.val,
      by rw [← mul_smul, hc, mul_smul, x.property]⟩
    one_smul := fun x => Subtype.ext (by
      change SemilinearAut.ofAlgAut (i 1) • x.val = x.val
      rw [map_one, map_one, one_smul])
    mul_smul := fun g h x => Subtype.ext (by
      change SemilinearAut.ofAlgAut (i (g*h)) • x.val =
        SemilinearAut.ofAlgAut (i g) • (SemilinearAut.ofAlgAut (i h) • x.val)
      rw [map_mul, map_mul, mul_smul]) }
  have hd (x : X) : Nat.card G ∣ Nat.card (MulAction.orbit G x) * q := by
    let H := MulAction.stabilizer G x
    have hs (g : H) : SemilinearAut.ofAlgAut (i g.val) • x.val = x.val :=
      congrArg Subtype.val (show g.val • x = x from g.property)
    have ht : (Nat.card H : K) ≠ 0 := by
      obtain ⟨m, hm⟩ := H.card_subgroup_dvd_card
      intro hz
      apply htame
      rw [hm, Nat.cast_mul, hz, zero_mul]
    have hv : x.val.IsRational := (Place.isRational_iff_deg_eq_one _).mpr
      (IsCurveOver.deg_eq_one_of_isAlgClosed x.val)
    have hd := Tangent.inertia_dvd x.val hv (i.comp H.subtype) hs
      (hi.comp H.subtype_injective) ht φ x.property hφ (fun g => hcomm g.val)
    rw [← Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x), Nat.card_prod]
    exact mul_dvd_mul_left _ hd
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  rw [← hcard, Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma, Finset.sum_mul]
  exact Finset.dvd_sum fun _ _ => hd _

#print axioms card_dvd_fixed_mul

end
end Paper60.Specialization
