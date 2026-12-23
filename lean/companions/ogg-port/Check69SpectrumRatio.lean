import Mathlib
import Paper60.Level63LiftFrobenius

/-! Quadratic traces and their Frobenius eigenvalue ratios.

The norm of the degree-four ratio polynomial from ℚ(√5) gives a degree-eight
integer polynomial. An auxiliary split prime detects the small cyclotomic
factors of this polynomial. -/

namespace Paper60.X69.Spectrum

open Polynomial
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {R : Type*} [CommRing R]

def ratio (p s t : R) : R[X] :=
  C p * X^4 - C (s*t) * X^3 + C (s^2+t^2-2*p) * X^2 - C (s*t) * X + C p

def rePart (p a b c d : R) : R[X] :=
  C p * X^4 - C (a*c + 5*b*d) * X^3 +
    C (a^2+5*b^2+c^2+5*d^2-2*p) * X^2 - C (a*c + 5*b*d) * X + C p

def imPart (a b c d : R) : R[X] :=
  -C (a*d + b*c) * X^3 + C (2*a*b + 2*c*d) * X^2 - C (a*d + b*c) * X

def normRatio (p a b c d : R) : R[X] :=
  (rePart p a b c d)^2 - 5*(imPart a b c d)^2

theorem normRatio_factor (p a b c d r : R) (hr : r^2 = 5) :
    normRatio p a b c d =
      ratio p (a+b*r) (c+d*r) * ratio p (a-b*r) (c-d*r) := by
  have hr' : C r ^2 = (5 : R[X]) := by rw [← map_pow, hr, map_ofNat]
  have h1 : ratio p (a+b*r) (c+d*r) = rePart p a b c d + C r * imPart a b c d := by
    simp only [ratio, rePart, imPart, map_mul, map_add, map_sub, map_pow, map_ofNat]
    linear_combination (-C b*C d*X^3 + (C b^2 + C d^2)*X^2 - C b*C d*X)*hr'
  have h2 : ratio p (a-b*r) (c-d*r) = rePart p a b c d - C r * imPart a b c d := by
    simp only [ratio, rePart, imPart, map_mul, map_add, map_sub, map_pow, map_ofNat]
    linear_combination (-C b*C d*X^3 + (C b^2 + C d^2)*X^2 - C b*C d*X)*hr'
  rw [h1, h2, ← sq_sub_sq, mul_pow, hr']
  rfl

theorem normRatio_map {S : Type*} [CommRing S] (f : R →+* S) (p a b c d : R) :
    (normRatio p a b c d).map f = normRatio (f p) (f a) (f b) (f c) (f d) := by
  simp only [normRatio, rePart, imPart, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_neg, map_X, map_C, map_mul, map_pow,
    map_add, map_sub, map_ofNat, Polynomial.map_ofNat]

theorem normRatio_degree (p a b c d : ℤ) : (normRatio p a b c d).natDegree ≤ 8 := by
  unfold normRatio rePart imPart
  compute_degree!

variable {K : Type*} [Field K]

def Good (P : K[X]) : Prop :=
  P ≠ 0 ∧ P.Splits ∧ ∀ z : K, P.IsRoot z → z^4 = 1 → z = 1

theorem Good.mul {P Q : K[X]} (hP : Good P) (hQ : Good Q) : Good (P*Q) := by
  refine ⟨mul_ne_zero hP.1 hQ.1, hP.2.1.mul hQ.2.1, ?_⟩
  intro z hz h4
  rw [IsRoot.def, eval_mul, mul_eq_zero] at hz
  exact hz.elim (fun h => hP.2.2 z h h4) (fun h => hQ.2.2 z h h4)

theorem Good.of_dvd {P Q : K[X]} (hQ : Good Q) (hd : P ∣ Q) : Good P :=
  ⟨ne_zero_of_dvd_ne_zero hQ.1 hd, hQ.2.1.of_dvd hQ.1 hd,
    fun z hz => hQ.2.2 z (hz.dvd hd)⟩

theorem good_linear {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (he : x^4 = y^4 → x = y) :
    Good (C y * X - C x) := by
  refine ⟨?_, Splits.of_natDegree_le_one (by compute_degree!), ?_⟩
  · intro h
    apply hx
    simpa using congrArg (eval 0) h
  · intro z hz hz4
    rw [IsRoot.def, eval_sub, eval_mul, eval_C, eval_C, eval_X, sub_eq_zero] at hz
    have e : x = y := he (by rw [← hz, mul_pow, hz4, mul_one])
    exact mul_left_cancel₀ hy (by rw [hz, e, mul_one])

theorem good_ratio {p s t x u y v : K}
    (hs : x+u=s) (ht : y+v=t) (hx : x*u=p) (hy : y*v=p) (hp : p ≠ 0)
    (hxy : x^4 = y^4 → x=y) (hxv : x^4 = v^4 → x=v)
    (huy : u^4 = y^4 → u=y) (huv : u^4 = v^4 → u=v) :
    Good (ratio p s t) := by
  have ⟨hx0,hu0⟩ := mul_ne_zero_iff.mp (hx.symm ▸ hp : x*u ≠ 0)
  have ⟨hy0,hv0⟩ := mul_ne_zero_iff.mp (hy.symm ▸ hp : y*v ≠ 0)
  have hg := ((good_linear hx0 hy0 hxy).mul (good_linear hx0 hv0 hxv)).mul
    ((good_linear hu0 hy0 huy).mul (good_linear hu0 hv0 huv))
  refine hg.of_dvd ⟨C p, ?_⟩
  have line (w : K) :
      (C y * X - C w) * (C v * X - C w) = C p*X^2 - C t*C w*X + C w^2 := by
    rw [← hy, ← ht, map_mul, map_add]
    ring
  rw [line x, line u, ← hx, ← hs]
  simp only [ratio, map_add, map_mul, map_sub, map_pow, map_ofNat]
  ring

theorem ratio_root {p s t a b : K} (hp : p ≠ 0)
    (ha : a^2 - s*a + p = 0) (hb : b^2 - t*b + p = 0) :
    (ratio p s t).IsRoot (a / b) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp [hp] at hb
  let z := a / b
  have hab : z*b = a := div_mul_cancel₀ _ hb0
  have ha' : z^2*b^2 - s*z*b + p = 0 := by
    calc
      _ = (z*b)^2 - s*(z*b) + p := by ring
      _ = 0 := by rw [hab]; exact ha
  let c := t*z^2 - s*z
  let d := z^2 - 1
  have hcd : c*b = p*d := by
    dsimp [c,d]
    linear_combination ha' - z^2 * hb
  have heq : c^2*b^2 - t*c*(c*b) + p*c^2 = 0 := by
    linear_combination c^2 * hb
  rw [← mul_pow, hcd] at heq
  have hres : p*d^2 - t*c*d + c^2 = 0 := by
    apply mul_left_cancel₀ hp
    linear_combination heq
  change eval z (ratio p s t) = 0
  simp only [ratio, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  dsimp [c,d] at hres
  linear_combination hres


theorem ratio_norm_root (p a b c d : ℤ) (hp : (p : K) ≠ 0) (r : K) (hr : r^2 = 5)
    {x y : K} (hx : x^2 - (a+b*r)*x + p = 0) (hy : y^2 - (c+d*r)*y + p = 0) :
    aeval (x/y) (normRatio p a b c d) = 0 := by
  rw [aeval_def, ← eval_map, normRatio_map, normRatio_factor _ _ _ _ _ r hr, eval_mul]
  exact mul_eq_zero_of_left (ratio_root hp hx hy) _

variable [CharZero K]
theorem ratio_order_one {q : ℕ} [Fact q.Prime] (hq : 9 < q)
    (hsmall : ∀ n < q, n ∣ q-1 → n.totient ≤ 8 → n ∣ 4)
    {z : K} {n : ℕ} (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (P : ℤ[X]) (hdeg : P.natDegree ≤ 8)
    (hroot : aeval z P = 0) (hg : Good (P.map (Int.castRingHom (ZMod q)))) : n = 1 := by
  let f := Int.castRingHom ℚ
  have hfinj : Function.Injective f := Int.cast_injective
  have hroot' : aeval z (P.map f) = 0 := by
    change aeval z (P.map (algebraMap ℤ ℚ)) = 0
    rw [aeval_map_algebraMap]
    exact hroot
  have hdvd : cyclotomic n ℚ ∣ P.map f := by
    rw [cyclotomic_eq_minpoly_rat hz hn]
    exact minpoly.dvd ℚ z hroot'
  have hP : P ≠ 0 := by intro h; exact hg.1 (by rw [h, Polynomial.map_zero])
  have hPn : P.map f ≠ 0 :=
    fun h => hP (Polynomial.map_injective _ hfinj (h.trans (Polynomial.map_zero f).symm))
  have hn8 : n.totient ≤ 8 := by
    rw [← natDegree_cyclotomic n ℚ]
    exact (natDegree_le_of_dvd hdvd hPn).trans (natDegree_map_le.trans hdeg)
  have hdvd' : cyclotomic n ℤ ∣ P := by
    apply (Polynomial.map_dvd_map f hfinj (cyclotomic.monic n ℤ)).mp
    rw [map_cyclotomic]
    exact hdvd
  let : NeZero (n : ZMod q) := ⟨by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hp
    have hh := Nat.totient_dvd_of_dvd hp
    rw [Nat.totient_prime (Fact.out : q.Prime)] at hh
    have := Nat.le_of_dvd (Nat.totient_pos.mpr hn) hh
    omega⟩
  have hcc : Good (cyclotomic n (ZMod q)) := by
    apply hg.of_dvd
    have h := Polynomial.map_dvd (Int.castRingHom (ZMod q)) hdvd'
    rwa [map_cyclotomic] at h
  have card : (roots (cyclotomic n (ZMod q))).card ≠ 0 := by
    rw [← hcc.2.1.natDegree_eq_card_roots, natDegree_cyclotomic]
    exact (Nat.totient_pos.mpr hn).ne'
  have roots_ne : (roots (cyclotomic n (ZMod q))) ≠ 0 := by
    intro h
    simp [h] at card
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero roots_ne
  have hr := (mem_roots hcc.1).mp hx
  have hxPrim := isRoot_cyclotomic_iff.mp hr
  have hd : n ∣ q-1 := hxPrim.eq_orderOf.symm ▸ ZMod.orderOf_dvd_card_sub_one (hxPrim.ne_zero hn.ne')
  have hm := hsmall n (by have := Nat.le_of_dvd (by omega : 0 < q-1) hd; omega) hd hn8
  have hx4 : x^4 = 1 := by
    obtain ⟨k, hk⟩ := hm
    rw [hk, pow_mul, hxPrim.pow_eq_one, one_pow]
  simpa only [hcc.2.2 x hr hx4, orderOf_one] using hxPrim.eq_orderOf

end
end Paper60.X69.Spectrum
