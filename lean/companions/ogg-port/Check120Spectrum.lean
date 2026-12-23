import Check69SpectrumLinear

/-! # Spectral separation for X₀(120) at 127 and 149

The traces are rational integers. A ratio of Frobenius roots satisfies a
quartic. Modulo the reduction prime p its roots are 0 and the two quotients
of the traces. A primitive m-th root among the ratios must have φ(m) ≤ 4
and m dividing p−1. It follows that m divides 6 at 127 and 4 at 149.
The corresponding powers distinguish the traces in the prime field. -/

namespace Paper60.X120
open Polynomial Paper60.X69.Spectrum
noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem map_ratio {R : Type*} [CommRing R] (p s t : ℤ) :
    (ratio p s t).map (Int.castRingHom R) = ratio (p : R) (s : R) (t : R) := by
  simp only [ratio, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_add, map_C, map_X, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
    Int.cast_sub, Int.cast_add, Int.cast_ofNat]

private theorem ratio_zero {R : Type*} [CommRing R] (s t : R) :
    ratio 0 s t = X * (C s * X - C t) * (C s - C t * X) := by
  simp only [ratio, map_pow, map_add, map_sub, map_mul, map_zero, map_ofNat]
  ring

private theorem small_order {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {z : K}
    (hn : 0 < n) (hz : IsPrimitiveRoot z n) (P : ℤ[X]) (hdeg : P.natDegree ≤ 4)
    (hroot : aeval z P = 0)
    (hg : (P.map (Int.castRingHom (ZMod p))) ≠ 0)
    (hs : (P.map (Int.castRingHom (ZMod p))).Splits) :
    ∃ x : ZMod p, IsPrimitiveRoot x n ∧
      (P.map (Int.castRingHom (ZMod p))).IsRoot x ∧ n.totient ≤ 4 := by
  let f := Int.castRingHom ℚ
  have hfinj : Function.Injective f := Int.cast_injective
  have hroot' : aeval z (P.map f) = 0 := by
    change aeval z (P.map (algebraMap ℤ ℚ)) = 0
    rw [aeval_map_algebraMap]
    exact hroot
  have hdvd : cyclotomic n ℚ ∣ P.map f := by
    rw [cyclotomic_eq_minpoly_rat hz hn]
    exact minpoly.dvd ℚ z hroot'
  have hP : P ≠ 0 := by intro h; exact hg (by rw [h, Polynomial.map_zero])
  have hPn : P.map f ≠ 0 :=
    fun h => hP (Polynomial.map_injective _ hfinj (h.trans (Polynomial.map_zero f).symm))
  have hn4 : n.totient ≤ 4 := by
    rw [← natDegree_cyclotomic n ℚ]
    exact (natDegree_le_of_dvd hdvd hPn).trans (natDegree_map_le.trans hdeg)
  have hdvd' : cyclotomic n ℤ ∣ P := by
    apply (Polynomial.map_dvd_map f hfinj (cyclotomic.monic n ℤ)).mp
    rw [map_cyclotomic]
    exact hdvd
  let : NeZero (n : ZMod p) := ⟨by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro h
    have hh := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime (Fact.out : p.Prime)] at hh
    have := Nat.le_of_dvd (Nat.totient_pos.mpr hn) hh
    omega⟩
  have hd : cyclotomic n (ZMod p) ∣ P.map (Int.castRingHom (ZMod p)) := by
    have h := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hdvd'
    rwa [map_cyclotomic] at h
  have card : (roots (cyclotomic n (ZMod p))).card ≠ 0 := by
    rw [← (hs.of_dvd hg hd).natDegree_eq_card_roots, natDegree_cyclotomic]
    exact (Nat.totient_pos.mpr hn).ne'
  have roots_ne : (roots (cyclotomic n (ZMod p))) ≠ 0 := by
    intro h
    simp [h] at card
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero roots_ne
  have hr := (mem_roots ((cyclotomic.monic n (ZMod p)).ne_zero)).mp hx
  exact ⟨x, isRoot_cyclotomic_iff.mp hr, hr.dvd hd, hn4⟩

private theorem ratios {p k : ℕ} [Fact p.Prime] (hp : 5 < p)
    (hsmall : ∀ n < p, n ∣ p-1 → n.totient ≤ 4 → n ∣ k)
    (a : I → ℤ) (hne : ∀ i, (a i : ZMod p) ≠ 0)
    (hsep : ∀ i j, (a i : ZMod p)^k = (a j : ZMod p)^k → i = j)
    {K : Type*} [Field K] [CharZero K] (i j : I) {u v : K}
    (hu : u^2 - a i*u + p = 0) (hv : v^2 - a j*v + p = 0)
    (hfin : IsOfFinOrder (u/v)) : (u/v)^1 = 1 := by
  let s : ZMod p := a i
  let t : ZMod p := a j
  let P := ratio (p : ℤ) (a i) (a j)
  have hroot : aeval (u/v) P = 0 := by
    rw [aeval_def, ← eval_map]
    change eval (u/v) (P.map (Int.castRingHom K)) = 0
    rw [map_ratio, Int.cast_natCast]
    exact ratio_root (by exact_mod_cast (show p ≠ 0 by omega)) hu hv
  have hred : P.map (Int.castRingHom (ZMod p)) =
      X * (C s * X - C t) * (C s - C t * X) := by
    rw [map_ratio, Int.cast_natCast, ZMod.natCast_self, ratio_zero]
  have hg : P.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [hred]
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) ?_
    · intro h
      apply hne j
      simpa [t] using congrArg (eval 0) h
    · intro h
      apply hne i
      simpa [s] using congrArg (eval 0) h
  have hsplit : (P.map (Int.castRingHom (ZMod p))).Splits := by
    rw [hred]
    refine (Splits.X.mul (Splits.of_natDegree_le_one ?_)).mul (Splits.of_natDegree_le_one ?_)
    all_goals compute_degree!
  let n := orderOf (u/v)
  have hn : 0 < n := orderOf_pos_iff.mpr hfin
  have hz : IsPrimitiveRoot (u/v) n := IsPrimitiveRoot.orderOf _
  obtain ⟨x, hx, hr, h4⟩ := small_order hp hn hz P
    (by unfold P ratio; compute_degree!) hroot hg hsplit
  have hd : n ∣ p-1 := hx.eq_orderOf.symm ▸ ZMod.orderOf_dvd_card_sub_one (hx.ne_zero hn.ne')
  have hk := hsmall n (by have := Nat.le_of_dvd (by omega : 0 < p-1) hd; omega) hd h4
  have hxk : x^k = 1 := by
    obtain ⟨b, hb⟩ := hk
    rw [hb, pow_mul, hx.pow_eq_one, one_pow]
  have he (r l : I) (h : (a r : ZMod p)*x = a l) : x = 1 := by
    have hrl : r = l := hsep r l (by rw [← h, mul_pow, hxk, mul_one])
    subst l
    exact mul_left_cancel₀ (hne r) (by rw [h, mul_one])
  rw [hred, IsRoot.def, eval_mul, eval_mul, eval_X, eval_sub, eval_sub, eval_mul,
    eval_mul, eval_X, eval_C, eval_C, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hr
  have hx1 : x = 1 := by
    rcases hr with (h|h)|h
    · exact (hx.ne_zero hn.ne' h).elim
    · exact he i j h
    · exact he j i h.symm
  have hn1 : n = 1 := by simpa only [hx1, orderOf_one] using hx.eq_orderOf
  rw [← hn1]
  exact hz.pow_eq_one

private theorem fixed {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F H : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (hFH : Commute F H) (p k : ℕ) [Fact p.Prime] (hp : 5 < p)
    (hsmall : ∀ n < p, n ∣ p-1 → n.totient ≤ 4 → n ∣ k)
    (a : I → ℤ) (hne : ∀ i, (a i : ZMod p) ≠ 0)
    (hsep : ∀ i j, (a i : ZMod p)^k = (a j : ZMod p)^k → i = j)
    (hd : ∀ i, 4*(p : ℤ) - (a i)^2 ≠ 0)
    (hq : F^2 - H*F + algebraMap K (Module.End K V) p = 0)
    (hc : aeval H (hecke (fun i => (a i : K))) = 0)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (g : G) : σ g = g := by
  refine fixed_of_traces F H p (fun i => (a i : K)) hFH hq hc ρ σ
    (by exact_mod_cast (show p ≠ 0 by omega)) ?_ ?_ (ratios hp hsmall a hne hsep) hfaith heq g
  · intro i j hij he
    have h : a i = a j := Int.cast_injective (α := K) (sub_eq_zero.mp he)
    exact hij (hsep i j (by rw [h]))
  · intro i
    exact_mod_cast hd i

private def a127 : I → ℤ := ![20,2,-4,-8,-12]

theorem fixed_of_hecke127 {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F H : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 127 = 0)
    (hc : (H - 20) * (H - 2) * (H + 4) * (H + 8) * (H + 12) = 0)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (g : G) : σ g = g := by
  let : Fact (Nat.Prime 127) := ⟨by decide⟩
  refine fixed F H ρ σ hFH 127 6 (by decide) (by decide +kernel)
    a127 (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ hfaith heq g
  · simpa only [Nat.cast_ofNat, map_ofNat] using hq
  · norm_num [hecke, a127, sub_neg_eq_add, map_ofNat]
    exact hc

-- Multiplication by X − 3 lets the same five-factor lemma handle the quartic.
private def a149 : I → ℤ := ![22,14,-6,-10,3]

theorem fixed_of_hecke149 {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F H : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 149 = 0)
    (hc : (H - 22) * (H - 14) * (H + 6) * (H + 10) = 0)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (g : G) : σ g = g := by
  let : Fact (Nat.Prime 149) := ⟨by decide⟩
  refine fixed F H ρ σ hFH 149 4 (by decide) (by decide +kernel)
    a149 (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ hfaith heq g
  · simpa only [Nat.cast_ofNat, map_ofNat] using hq
  · norm_num [hecke, a149, sub_neg_eq_add, map_ofNat]
    rw [hc, zero_mul]

end
end Paper60.X120

#print axioms Paper60.X120.fixed_of_hecke127
#print axioms Paper60.X120.fixed_of_hecke149
