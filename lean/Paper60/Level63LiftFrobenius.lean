import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.Module.Submodule.EqLocus

/-! # Frobenius powers and descent of a faithful action

If raising the eigenvalues of a diagonalizable operator to the `k`-th power only
identifies eigenvalues with the same `d`-th power, then its `d`-th power is a
polynomial in its `k`-th power. This controls Frobenius on a faithfully represented
group whose elements have finite Frobenius orbits. -/

namespace Paper60.Frobenius

open Polynomial Module
open scoped Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {F : End K V}

/-- Lagrange interpolation on the distinct powered eigenvalues. -/
theorem exists_polynomial_power (hspan : (⨆ μ : K, F.eigenspace μ) = ⊤)
    {k d : ℕ} (h : ∀ μ ν : K, F.HasEigenvalue μ → F.HasEigenvalue ν →
      μ ^ k = ν ^ k → μ ^ d = ν ^ d) :
    ∃ p : K[X], F ^ d = aeval (F ^ k) p := by
  classical
  let nodes := F.finite_hasEigenvalue.toFinset.image (fun μ : K ↦ μ ^ k)
  let val (a : K) := if ha : ∃ μ : K, F.HasEigenvalue μ ∧ μ ^ k = a then ha.choose ^ d else 0
  let p := Lagrange.interpolate nodes id val
  have heval {μ : K} (hμ : F.HasEigenvalue μ) : p.eval (μ ^ k) = μ ^ d := by
    have ha : ∃ ν : K, F.HasEigenvalue ν ∧ ν ^ k = μ ^ k := ⟨μ, hμ, rfl⟩
    have hn : μ ^ k ∈ nodes := Finset.mem_image.mpr ⟨μ, by simpa using hμ, rfl⟩
    change p.eval (id (μ ^ k)) = _
    rw [show p.eval (id (μ ^ k)) = val (μ ^ k) from
      Lagrange.eval_interpolate_at_node val (fun _ _ _ _ he ↦ he) hn]
    simp only [val, dite_eq_left ha]
    exact h _ _ ha.choose_spec.1 hμ ha.choose_spec.2
  refine ⟨p, LinearMap.eqLocus_eq_top.mp (top_unique ?_)⟩
  rw [← hspan]
  refine iSup_le fun μ x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hμ : F.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩
  have hpow (n : ℕ) : (F ^ n) x = μ ^ n • x := by
    simpa using Module.End.aeval_apply_of_mem_apply_eq_smul
      (p := (X : K[X]) ^ n) (Module.End.mem_eigenspace_iff.mp hx)
  change (F ^ d) x = (aeval (F ^ k) p) x
  rw [hpow d, Module.End.aeval_apply_of_mem_apply_eq_smul (hpow k), heval hμ]

/-- Every endomorphism commuting with a power commutes with every interpolated power. -/
theorem commute_power_of_collisions (hspan : (⨆ μ : K, F.eigenspace μ) = ⊤)
    {k d : ℕ} (h : ∀ μ ν : K, F.HasEigenvalue μ → F.HasEigenvalue ν →
      μ ^ k = ν ^ k → μ ^ d = ν ^ d) {u : End K V} (hu : Commute u (F ^ k)) :
    Commute u (F ^ d) := by
  obtain ⟨p, hp⟩ := exists_polynomial_power hspan h
  rw [hp]
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add_right hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
    exact (Algebra.commute_algebraMap_right a u).mul_right (hu.pow_right n)

/-- A finite-order quotient of eigenvalues has order dividing `d`. -/
def EigenvalueRatioBound (F : End K V) (d : ℕ) : Prop :=
  ∀ μ ν : K, F.HasEigenvalue μ → F.HasEigenvalue ν → ν ≠ 0 →
    IsOfFinOrder (μ / ν) → (μ / ν) ^ d = 1

omit [FiniteDimensional K V] in
theorem EigenvalueRatioBound.power_eq (h : EigenvalueRatioBound F d)
    {μ ν : K} (hμ : F.HasEigenvalue μ) (hν : F.HasEigenvalue ν)
    {k : ℕ} (hk : 0 < k) (he : μ ^ k = ν ^ k) : μ ^ d = ν ^ d := by
  by_cases hn : ν = 0
  · subst ν
    rw [zero_pow hk.ne'] at he
    have hz : μ = 0 := (pow_eq_zero_iff hk.ne').mp he
    rw [hz]
  have hk1 : (μ / ν) ^ k = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hn)]
  have hd := h μ ν hμ hν hn (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hk1⟩)
  rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hn)] at hd

/-- Under the ratio bound, every endomorphism commuting with some positive power of
semisimple Frobenius commutes with its `d`-th power. -/
theorem commute_power_of_ratioBound [IsAlgClosed K] (hss : F.IsSemisimple)
    {d k : ℕ} (h : EigenvalueRatioBound F d) (hk : 0 < k)
    {u : End K V} (hu : Commute u (F ^ k)) : Commute u (F ^ d) :=
  commute_power_of_collisions hss.iSup_eigenspace_eq_top
    (fun _ _ hμ hν he ↦ h.power_eq hμ hν hk he) hu

/-- A certificate about roots of a characteristic polynomial supplies the spectral hypothesis. -/
theorem eigenvalueRatioBound_of_charpoly {P : K[X]} (hP : F.charpoly = P) {d : ℕ}
    (h : ∀ μ ν : K, P.IsRoot μ → P.IsRoot ν → ν ≠ 0 →
      IsOfFinOrder (μ / ν) → (μ / ν) ^ d = 1) : EigenvalueRatioBound F d := by
  subst P
  exact fun μ ν hμ hν ↦ h μ ν ((F.hasEigenvalue_iff_isRoot_charpoly μ).mp hμ)
    ((F.hasEigenvalue_iff_isRoot_charpoly ν).mp hν)

section Descent

variable {G : Type*} [Group G] (ρ : G →* End K V) (σ : G ≃* G)

omit [FiniteDimensional K V] in
private theorem equivariant_power
    (heq : ∀ g, F * ρ g = ρ (σ g) * F) (n : ℕ) (g : G) :
    F ^ n * ρ g = ρ (σ^[n] g) * F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, heq, mul_assoc, Function.iterate_succ_apply']

/-- In a faithful Frobenius-equivariant representation, every point periodic under
Frobenius is fixed by its `d`-th iterate. -/
theorem iterate_eq_of_periodic [IsAlgClosed K] (hss : F.IsSemisimple)
    (hsurj : Function.Surjective F) {d : ℕ} (hr : EigenvalueRatioBound F d)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (g : G) {k : ℕ} (hk : 0 < k) (hg : σ^[k] g = g) : σ^[d] g = g := by
  have hcomm : Commute (ρ g) (F ^ k) := by
    simpa [Commute, SemiconjBy, hg] using (equivariant_power ρ σ heq k g).symm
  have hd := (commute_power_of_ratioBound hss hr hk hcomm).eq
  have hmul := (equivariant_power ρ σ heq d g).symm.trans hd.symm
  apply hfaith
  ext x
  have hsurjd : Function.Surjective (F ^ d) := by
    simpa only [Function.Surjective, pow_apply_eq_iterate] using hsurj.iterate d
  obtain ⟨y, rfl⟩ := hsurjd x
  exact DFunLike.congr_fun hmul y

/-- For a finite geometric automorphism group, the equivariance and spectral hypotheses
suffice for every automorphism to be fixed by the `d`-th power of Frobenius. -/
theorem iterate_eq_of_finite [IsAlgClosed K] [Finite G] (hss : F.IsSemisimple)
    (hsurj : Function.Surjective F) {d : ℕ} (hr : EigenvalueRatioBound F d)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (g : G) : σ^[d] g = g := by
  let e : Equiv.Perm G := σ.toEquiv
  apply iterate_eq_of_periodic ρ σ hss hsurj hr hfaith heq g (orderOf_pos e)
  have hp := congrArg (fun t : Equiv.Perm G ↦ t g) (pow_orderOf_eq_one e)
  simp only [Equiv.Perm.coe_pow, Equiv.Perm.one_apply] at hp
  change ((σ.toEquiv : G → G)^[orderOf e]) g = g at hp
  exact hp

end Descent
end Paper60.Frobenius
