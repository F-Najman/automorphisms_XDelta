import Check69SpectrumLinear

/-! Spectral separation for the good reductions of X₀(69) at 17 and 41.

The five distinct traces at each prime belong to ℚ(√5). The ratio
certificate, residue-field data and linear algebra are proved separately.
-/
namespace Paper60.X69
open Polynomial Spectrum
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {K : Type*} [Field K] [CharZero K]

private theorem linear_ne {r : K} (hr : r^2 = 5) (a b : ℤ)
    (h : a^2 - 5*b^2 ≠ 0) : (a : K) + b*r ≠ 0 := by
  intro hn
  apply h
  apply Int.cast_injective (α := K)
  push_cast
  linear_combination ((a:K) - b*r)*hn + (b:K)^2*hr

private theorem distinct {r : K} (hr : r^2 = 5) (a b : I → ℤ)
    (h : ∀ i j, i ≠ j → (a i - a j)^2 - 5*(b i - b j)^2 ≠ 0)
    (i j : I) (hij : i ≠ j) :
    ((a i : K) + b i*r) - (a j + b j*r) ≠ 0 := by
  intro he
  apply linear_ne hr _ _ (h i j hij)
  push_cast
  linear_combination he

private theorem disc {r : K} (hr : r^2 = 5) (p : ℤ) (a b : I → ℤ)
    (h : ∀ i, (4*p - (a i)^2 - 5*(b i)^2)^2 - 5*(-2*a i*b i)^2 ≠ 0)
    (i : I) : 4*(p:K) - ((a i : K) + b i*r)^2 ≠ 0 := by
  intro he
  apply linear_ne hr _ _ (h i)
  push_cast
  linear_combination he + (b i:K)^2*hr

omit [CharZero K] in
private theorem conjugate_pair {r : K} (hr : r^2 = 5) (a b : K) :
    (X - C (a + b*r)) * (X - C (a - b*r)) =
      X^2 - C (2*a)*X + C (a^2 - 5*b^2) := by
  have hr' : C r ^2 = (5 : K[X]) := by rw [← map_pow, hr, map_ofNat]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  linear_combination -(C b)^2*hr'

omit [CharZero K] in
private theorem hecke17 {r : K} (hr : r^2 = 5) :
    hecke (s17 r) = (X - 4)*(X^2 - 6*X + 4)*(X^2 + 10*X + 20) := by
  have h : hecke (s17 r) = (X - C 4) *
      ((X - C (3+1*r)) * (X - C (3-1*r))) *
      ((X - C (-5+1*r)) * (X - C (-5-1*r))) := by
    norm_num [hecke, s17, a17, b17]
    ring
  rw [h, conjugate_pair hr, conjugate_pair hr]
  simp only [map_mul, map_sub, map_pow, map_neg, map_ofNat, map_one]
  ring

omit [CharZero K] in
private theorem hecke41 {r : K} (hr : r^2 = 5) :
    hecke (s41 r) = (X - 2)*(X^2 - 2*X - 19)*(X^2 + 4*X - 76) := by
  have h : hecke (s41 r) = (X - C 2) *
      ((X - C (1+2*r)) * (X - C (1-2*r))) *
      ((X - C (-2+4*r)) * (X - C (-2-4*r))) := by
    norm_num [hecke, s41, a41, b41]
    ring
  rw [h, conjugate_pair hr, conjugate_pair hr]
  simp only [map_mul, map_sub, map_pow, map_neg, map_ofNat, map_one]
  ring

theorem fixed_of_hecke17 {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F H : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 17 = 0)
    (hc : (H - 4) * (H^2 - 6*H + 4) * (H^2 + 10*H + 20) = 0)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (g : G) : σ g = g := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by decide : 0 < 2)
  have hc' : aeval H (hecke (s17 r)) = 0 := by
    simpa only [hecke17 hr, map_mul, map_add, map_sub, map_pow, map_ofNat, aeval_X] using hc
  have hq' : F^2 - H*F + algebraMap K (Module.End K V) 17 = 0 := by rw [map_ofNat]; exact hq
  refine fixed_of_traces F H 17 (s17 r) hFH hq' hc' ρ σ (by norm_num)
    (distinct hr a17 b17 (by decide +kernel)) ?_ (ratios17 hr) hfaith heq g
  simpa only [s17, Int.cast_ofNat] using disc hr 17 a17 b17 (by decide +kernel)

theorem fixed_of_hecke41 {K V G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [Finite G]
    (F H : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (hFH : Commute F H) (hq : F ^ 2 - H * F + 41 = 0)
    (hc : (H - 2) * (H^2 - 2*H - 19) * (H^2 + 4*H - 76) = 0)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (g : G) : σ g = g := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by decide : 0 < 2)
  have hc' : aeval H (hecke (s41 r)) = 0 := by
    simpa only [hecke41 hr, map_mul, map_add, map_sub, map_pow, map_ofNat, aeval_X] using hc
  have hq' : F^2 - H*F + algebraMap K (Module.End K V) 41 = 0 := by rw [map_ofNat]; exact hq
  refine fixed_of_traces F H 41 (s41 r) hFH hq' hc' ρ σ (by norm_num)
    (distinct hr a41 b41 (by decide +kernel)) ?_ (ratios41 hr) hfaith heq g
  simpa only [s41, Int.cast_ofNat] using disc hr 41 a41 b41 (by decide +kernel)

end
end Paper60.X69
#print axioms Paper60.X69.fixed_of_hecke17
#print axioms Paper60.X69.fixed_of_hecke41
