import Check69SpectrumData

/-! A five-trace Frobenius criterion for the reduction of X₀(69). -/

namespace Paper60.X69.Spectrum

open Polynomial
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {K : Type*} [Field K]

def quad (p s : K) : K[X] := X ^ 2 - C s * X + C p

private theorem combination {a b p r : K[X]} {c : K}
    (hc : c ≠ 0) (h : a * p + b * r = C c) : IsCoprime p r := by
  refine ⟨C c⁻¹ * a, C c⁻¹ * b, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hc, C_1]

private theorem quad_sep (p s : K) (h : 4*p - s^2 ≠ 0) : (quad p s).Separable := by
  apply combination (a := 4) (b := -(2 * X - C s)) h
  simp only [quad, derivative_add, derivative_mul, derivative_X_pow,
    derivative_X, derivative_C, map_sub, map_pow, map_mul, map_ofNat]
  norm_num
  rw [map_ofNat C 2]
  ring

private theorem quad_coprime (p s t : K) (hp : p ≠ 0) (h : t - s ≠ 0) :
    IsCoprime (quad p s) (quad p t) := by
  apply combination (a := C t - X) (b := X - C s) (mul_ne_zero hp h)
  simp only [quad, map_sub, map_mul]
  ring

def decic (p : K) (s : I → K) : K[X] :=
  quad p (s 0) * quad p (s 1) * quad p (s 2) * quad p (s 3) * quad p (s 4)

def hecke (s : I → K) : K[X] :=
  (X - C (s 0)) * (X - C (s 1)) * (X - C (s 2)) * (X - C (s 3)) * (X - C (s 4))

theorem decic_separable (p : K) (s : I → K) (hp : p ≠ 0)
    (hs : ∀ i j, i ≠ j → s i - s j ≠ 0) (hm : ∀ i, 4*p - (s i)^2 ≠ 0) :
    (decic p s).Separable := by
  have h (i : I) := quad_sep p (s i) (hm i)
  unfold decic
  refine (((h 0).mul (h 1) ?_).mul (h 2) (IsCoprime.mul_left ?_ ?_)).mul (h 3)
    (IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_) |>.mul (h 4)
      (IsCoprime.mul_left (IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) ?_) ?_)
  all_goals exact quad_coprime _ _ _ hp (hs _ _ (by decide))

section
variable {V : Type*} [AddCommGroup V] [Module K V] (F H : Module.End K V)
  (p : K) (s : I → K)
  (hFH : Commute F H) (hq : F^2 - H*F + algebraMap K (Module.End K V) p = 0)
  (hc : aeval H (hecke s) = 0)

include hFH hq hc in
private theorem annihilates : aeval F (decic p s) = 0 := by
  let ascalar := algebraMap K (Module.End K V)
  have he : F^2 + ascalar p = H*F := by
    change F^2 - H*F + ascalar p = 0 at hq
    rw [← sub_eq_zero, ← hq]
    abel
  have hq' (t : K) : aeval F (quad p t) = (H - ascalar t)*F := by
    simp only [quad, map_add, map_sub, map_mul, aeval_X_pow, aeval_X, aeval_C]
    change F^2 - ascalar t*F + ascalar p = _
    rw [sub_mul, ← he]
    abel
  have comm (t : K) : Commute F (H - ascalar t) :=
    hFH.sub_right (Algebra.commutes t F).symm
  have step (a b c : Module.End K V) (hab : Commute b c) :
      a * b * (c * F) = a * c * (b * F) := by
    rw [← mul_assoc, mul_assoc a b c, hab.eq, ← mul_assoc, mul_assoc (a * c)]
  simp only [decic, map_mul, hq']
  simp only [hecke, map_mul, map_sub, aeval_X, aeval_C] at hc
  change (H - ascalar (s 0)) * (H - ascalar (s 1)) * (H - ascalar (s 2)) *
    (H - ascalar (s 3)) * (H - ascalar (s 4)) = 0 at hc
  rw [step _ _ _ (comm (s 1)), step _ _ _ ((comm (s 2)).mul_left (comm (s 2))),
    step _ _ _ (((comm (s 3)).mul_left (comm (s 3))).mul_left (comm (s 3))),
    step _ _ _ ((((comm (s 4)).mul_left (comm (s 4))).mul_left (comm (s 4))).mul_left (comm (s 4))),
    hc, zero_mul]

include hFH hq hc in
private theorem quad_of_eigenvalue {μ : K} (hμ : F.HasEigenvalue μ) :
    ∃ i : I, μ^2 - s i * μ + p = 0 := by
  obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
  have h := Module.End.aeval_apply_of_mem_apply_eq_smul (p := decic p s)
    (Module.End.mem_eigenspace_iff.mp hx)
  rw [annihilates F H p s hFH hq hc, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h
  have ht := h.resolve_right hx0
  simp only [decic, quad, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C,
    mul_eq_zero] at ht
  rcases ht with (((h|h)|h)|h)|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩

include hFH hq hc in
theorem fixed_of_traces [FiniteDimensional K V] [IsAlgClosed K]
    {G : Type*} [Group G] [Finite G] (ρ : G →* Module.End K V) (σ : G ≃* G)
    (hp : p ≠ 0) (hs : ∀ i j, i ≠ j → s i - s j ≠ 0)
    (hm : ∀ i, 4*p - (s i)^2 ≠ 0)
    (hr : ∀ i j, ∀ {x y : K}, x^2 - s i*x + p = 0 → y^2 - s j*y + p = 0 →
      IsOfFinOrder (x/y) → (x/y)^1 = 1)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (g : G) : σ g = g := by
  have hss := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (decic_separable p s hp hs hm).squarefree (annihilates F H p s hFH hq hc)
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, ← Module.End.eigenspace_zero]
    by_contra h
    obtain ⟨_, hh⟩ := quad_of_eigenvalue F H p s hFH hq hc h
    simp [hp] at hh
  have hbound : Frobenius.EigenvalueRatioBound F 1 := by
    intro x y hx hy _ hfin
    obtain ⟨i,hi⟩ := quad_of_eigenvalue F H p s hFH hq hc hx
    obtain ⟨j,hj⟩ := quad_of_eigenvalue F H p s hFH hq hc hy
    exact hr i j hi hj hfin
  exact Frobenius.iterate_eq_of_finite ρ σ hss (LinearMap.injective_iff_surjective.mp hinj)
    hbound hfaith heq g

end
end
end Paper60.X69.Spectrum

#print axioms Paper60.X69.Spectrum.fixed_of_traces
