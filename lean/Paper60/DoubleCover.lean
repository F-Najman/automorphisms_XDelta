import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Lifts to a quadratic cover

For the function-field argument in Proposition 9.1, write the quadratic extension
as `K(√d)`. In characteristic different from two, an automorphism of `K` lifts
precisely when it fixes the square class of `d`. Each such automorphism has two
lifts, and they commute with the covering involution.

The calculation also applies to the split quadratic algebra when `d` is a nonzero
square. For nonsquare `d`, mathlib makes `QuadraticAlgebra K d 0` a field.
-/

namespace Paper60.DoubleCover

open QuadraticAlgebra

variable {K : Type*} [Field K] {d : K} (σ : K ≃+* K)

abbrev Cover (d : K) := QuadraticAlgebra K d 0

/-- Automorphisms of an extension `L/K` lying over the specified automorphism of `K`. -/
def ExtensionLifts (L : Type*) [CommRing L] [Algebra K L] (σ : K ≃+* K) :=
  {e : L ≃+* L // ∀ x : K, e (algebraMap K L x) = algebraMap K L (σ x)}

/-- Ring automorphisms of the quadratic algebra inducing a prescribed base automorphism. -/
def Lifts (d : K) (σ : K ≃+* K) :=
  {e : Cover d ≃+* Cover d // ∀ x : K, e (.C x) = .C (σ x)}

/-- In the basis `1, √d`, a lift with multiplier `c` sends `x + y √d` to
`σ(x) + c σ(y) √d`. -/
def liftOfMultiplier (c : K) (hc : c ≠ 0) (hs : σ d = d * c ^ 2) : Lifts d σ :=
  ⟨{
    toFun := fun z => ⟨σ z.re, c * σ z.im⟩
    invFun := fun z => ⟨σ.symm z.re, σ.symm (z.im / c)⟩
    left_inv := by
      intro z
      ext <;> simp [hc]
    right_inv := by
      intro z
      ext <;> simp [mul_comm c, hc]
    map_add' := by
      intro z w
      ext <;> simp [mul_add]
    map_mul' := by
      intro z w
      ext <;> simp [hs] <;> ring }, by
    intro x
    ext <;> simp⟩

private theorem omega_sq : (omega : Cover d) * omega = .C d :=
  omega_mul_omega_eq_mk

private theorem image_omega_im_ne_zero (e : Lifts d σ) : (e.val omega).im ≠ 0 := by
  intro him
  have he : e.val omega = e.val (.C (σ.symm (e.val omega).re)) := by
    rw [e.property]
    ext <;> simp [him]
  have h := congrArg QuadraticAlgebra.im (e.val.injective he)
  simp at h

private theorem image_omega_re_eq_zero (h₂ : (2 : K) ≠ 0) (e : Lifts d σ) :
    (e.val omega).re = 0 := by
  have he : e.val omega * e.val omega = .C (σ d) := by
    rw [← map_mul, omega_sq, e.property]
  have him := congrArg QuadraticAlgebra.im he
  have hz : (2 : K) * (e.val omega).re * (e.val omega).im = 0 := by
    rw [two_mul, add_mul]
    simpa only [im_mul, zero_mul, zero_add, add_zero, im_C, mul_comm (e.val omega).im] using him
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (image_omega_im_ne_zero σ e))).resolve_left h₂

private theorem image_omega_eq (h₂ : (2 : K) ≠ 0) (e : Lifts d σ) :
    σ d = d * (e.val omega).im ^ 2 := by
  have he : e.val omega * e.val omega = .C (σ d) := by
    rw [← map_mul, omega_sq, e.property]
  have hr := congrArg QuadraticAlgebra.re he
  simpa [image_omega_re_eq_zero σ h₂ e, sq, mul_assoc] using hr.symm

private theorem ext_on_omega {e f : Lifts d σ} (h : e.val omega = f.val omega) : e = f := by
  apply Subtype.ext
  apply RingEquiv.ext
  rintro ⟨x, y⟩
  have repr : (⟨x, y⟩ : Cover d) = .C x + .C y * omega := by ext <;> simp
  rw [repr, map_add, map_add, map_mul, map_mul, e.property, e.property,
    f.property, f.property, h]

/-- Lifts correspond bijectively to the square roots of `σ(d)/d`. -/
def liftsEquivMultipliers (h₂ : (2 : K) ≠ 0) (hd : d ≠ 0) :
    Lifts d σ ≃ {c : K // σ d = d * c ^ 2} where
  toFun e := ⟨(e.val omega).im, image_omega_eq σ h₂ e⟩
  invFun c := liftOfMultiplier σ c.val (by
    intro hc
    have hz : σ d = 0 := by simpa [hc] using c.property
    exact hd (σ.injective (hz.trans (map_zero σ).symm))) c.property
  left_inv e := by
    apply ext_on_omega
    ext <;> simp [liftOfMultiplier, image_omega_re_eq_zero σ h₂ e]
  right_inv c := by
    apply Subtype.ext
    simp [liftOfMultiplier]

/-- Function-field form of the lifting criterion for an étale double cover. -/
theorem exists_lift_iff_isSquare (h₂ : (2 : K) ≠ 0) (hd : d ≠ 0) :
    Nonempty (Lifts d σ) ↔ IsSquare (σ d / d) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨c, hc⟩ := liftsEquivMultipliers σ h₂ hd e
    exact ⟨c, (div_eq_iff hd).mpr (by rw [hc]; ring)⟩
  · rintro ⟨c, hc⟩
    exact ⟨(liftsEquivMultipliers σ h₂ hd).symm ⟨c, by
      rw [(div_eq_iff hd).mp hc]
      ring⟩⟩

/-- Every lift commutes with the nontrivial deck transformation `√d ↦ -√d`. -/
theorem lift_commutes_deck (h₂ : (2 : K) ≠ 0) (hd : d ≠ 0)
    (e : Lifts d σ) (z : Cover d) : e.val (star z) = star (e.val z) := by
  let E := liftsEquivMultipliers σ h₂ hd
  obtain ⟨c, rfl⟩ := E.symm.surjective e
  change (⟨σ (star z).re, c.val * σ (star z).im⟩ : Cover d) =
    star (⟨σ z.re, c.val * σ z.im⟩ : Cover d)
  ext <;> simp [re_star, im_star]

/-- Every liftable base automorphism has precisely two lifts. -/
theorem card_lifts_of_isSquare (h₂ : (2 : K) ≠ 0) (hd : d ≠ 0)
    (hs : IsSquare (σ d / d)) : Nat.card (Lifts d σ) = 2 := by
  obtain ⟨e⟩ := (exists_lift_iff_isSquare σ h₂ hd).mpr hs
  let E := liftsEquivMultipliers σ h₂ hd
  obtain ⟨c, hc⟩ := E e
  have hc0 : c ≠ 0 := by
    intro hc0
    have hz : σ d = 0 := by simpa [hc0] using hc
    exact hd (σ.injective (hz.trans (map_zero σ).symm))
  have hneg : c ≠ -c := by
    intro heq
    have hz : (2 : K) * c = 0 := by rw [two_mul, ← sub_neg_eq_add, heq.symm, sub_self]
    exact (mul_ne_zero h₂ hc0) hz
  let f : Bool → {u : K // σ d = d * u ^ 2}
    | false => ⟨c, hc⟩
    | true => ⟨-c, by simpa using hc⟩
  have hinj : Function.Injective f := by
    intro x y heq
    have hv := congrArg Subtype.val heq
    cases x <;> cases y <;> simp_all [f]
  have hsurj : Function.Surjective f := by
    rintro ⟨u, hu⟩
    have hsq : u ^ 2 = c ^ 2 := mul_left_cancel₀ hd (hu.symm.trans hc)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩
  rw [Nat.card_congr (E.trans (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm)]
  simp

variable {L M : Type*} [Field L] [Algebra K L]

/-- Conjugate lifts through a presentation of the extension as a `K`-algebra. -/
def transportLifts [CommRing M] [Algebra K M] (p : L ≃ₐ[K] M) :
    ExtensionLifts L σ ≃ ExtensionLifts M σ where
  toFun e := ⟨p.symm.toRingEquiv.trans (e.val.trans p.toRingEquiv), by
    intro x
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, e.property]⟩
  invFun e := ⟨p.toRingEquiv.trans (e.val.trans p.symm.toRingEquiv), by
    intro x
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, e.property]⟩
  left_inv e := by
    apply Subtype.ext
    ext
    simp
  right_inv e := by
    apply Subtype.ext
    ext
    simp

/-- Complete the square in a quadratic field extension and obtain a nonsquare radicand. -/
theorem exists_kummer_presentation [Algebra.IsQuadraticExtension K L] (h₂ : (2 : K) ≠ 0) :
    ∃ d : K, ¬ IsSquare d ∧ Nonempty (L ≃ₐ[K] Cover d) := by
  obtain ⟨a, b, ⟨q⟩⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra
    (R := K) (A := L)
  let d := 4 * a + b ^ 2
  let p : L ≃ₐ[K] Cover d := q.trans
    (changeGeneratorEquiv a b (Units.mk0 2 h₂) (-b) (by dsimp [d]; ring)
      (by change 0 = (2 : K) * b + 2 * -b; ring)).symm
  refine ⟨d, ?_, ⟨p⟩⟩
  let : IsDomain (Cover d) := p.symm.toRingEquiv.toMulEquiv.isDomain
  rintro ⟨c, hc⟩
  have hr : (omega : Cover d) ^ 2 = (.C c) ^ 2 := by rw [sq, omega_sq, ← C_pow, sq, hc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h | h <;>
    simpa using congrArg QuadraticAlgebra.im h

/-- For every quadratic function-field extension, one nonsquare class controls all lifts
of base automorphisms and counts each nonempty fiber. -/
theorem quadratic_extension_lifting [Algebra.IsQuadraticExtension K L] (h₂ : (2 : K) ≠ 0) :
    ∃ d : K, ¬ IsSquare d ∧ Nonempty (L ≃ₐ[K] Cover d) ∧ ∀ σ : K ≃+* K,
      (Nonempty (ExtensionLifts L σ) ↔ IsSquare (σ d / d)) ∧
      (IsSquare (σ d / d) → Nat.card (ExtensionLifts L σ) = 2) := by
  obtain ⟨d, hn, ⟨p⟩⟩ := exists_kummer_presentation (L := L) h₂
  have hd : d ≠ 0 := by rintro rfl; exact hn ⟨0, by simp⟩
  refine ⟨d, hn, ⟨p⟩, fun σ => ?_⟩
  let equiv : ExtensionLifts L σ ≃ Lifts d σ := transportLifts σ p
  exact ⟨equiv.nonempty_congr.trans (exists_lift_iff_isSquare σ h₂ hd),
    fun hs => (Nat.card_congr equiv).trans (card_lifts_of_isSquare σ h₂ hd hs)⟩

variable {k : Type*} [Field k] [Algebra k K] [Algebra k L] [IsScalarTower k K L]

/-- Lifts among the automorphisms fixing the constant field `k`. -/
def GeometricLifts (L : Type*) [Field L] [Algebra k L] [Algebra K L] (a : K ≃ₐ[k] K) :=
  {e : L ≃ₐ[k] L // ∀ x : K, e (algebraMap K L x) = algebraMap K L (a x)}

/-- A lift automatically fixes the constants when its restriction does. -/
def geometricLiftsEquiv (a : K ≃ₐ[k] K) :
    GeometricLifts L a ≃ ExtensionLifts L a.toRingEquiv where
  toFun e := ⟨e.val.toRingEquiv, e.property⟩
  invFun e := ⟨AlgEquiv.ofRingEquiv (f := e.val) (by
    intro r
    rw [IsScalarTower.algebraMap_apply k K L, e.property]
    exact congrArg (algebraMap K L) (a.commutes r)), e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Proposition 9.1's lifting criterion on function fields over a common constant field. -/
theorem geometric_quadratic_extension_lifting [Algebra.IsQuadraticExtension K L]
    (h₂ : (2 : K) ≠ 0) :
    ∃ d : K, ¬ IsSquare d ∧ Nonempty (L ≃ₐ[K] Cover d) ∧ ∀ a : K ≃ₐ[k] K,
      (Nonempty (GeometricLifts L a) ↔ IsSquare (a d / d)) ∧
      (IsSquare (a d / d) → Nat.card (GeometricLifts L a) = 2) := by
  obtain ⟨d, hn, hp, hall⟩ := quadratic_extension_lifting (L := L) h₂
  refine ⟨d, hn, hp, fun a => ?_⟩
  obtain ⟨hiff, hcard⟩ := hall a.toRingEquiv
  let equiv := geometricLiftsEquiv (L := L) a
  exact ⟨equiv.nonempty_congr.trans hiff, fun hs => (Nat.card_congr equiv).trans (hcard hs)⟩

end Paper60.DoubleCover
