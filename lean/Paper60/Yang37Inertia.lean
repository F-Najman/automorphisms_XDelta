import TauCeti.Geometry.Diffeomorphism.Group
import Paper60.Yang37Descent
import Paper60.Yang37FibreLabels

/-! # The two elliptic stabilizers and injectivity on cuspidal classes

The lower-right entries of the matrices in `Yang37.inertia_candidates` are
8³ and 8⁴. Their quotient generates Δ₃₇. A function cutting out a pullback
of a cusp divisor has order zero at the elliptic fixed points, so both
transformations preserve the function. This removes the factor of six that
would occur in a norm argument. -/

noncomputable section

namespace Paper60.Yang37.Descent

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open TauCeti.AlgebraicGeometry WeilDivisor
open Analytic ClaudeWork.DescentModular CongruenceSubgroup
open Matrix Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups Manifold UpperHalfPlane

local instance compact37 (D : Subgroup (ZMod 37)ˣ) : CompactSpace (X D) :=
  (gammaDelta 37 D).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local notation "D" => NormalizerLean.pmOne 37

private def A : Gamma0 37 :=
  ⟨⟨!![6,-1;37,-6], inertia_candidates.1⟩, Gamma0_mem.mpr (by decide)⟩

private def B₃ : Gamma0 37 :=
  ⟨⟨!![10,-3;37,-11], inertia_candidates.2.1⟩, Gamma0_mem.mpr (by decide)⟩

private theorem generation (T : Subgroup (Gamma0 37))
    (hker : (gamma0UnitMap 37).ker ≤ T) (ha : A ∈ T) (hb : B₃ ∈ T)
    (g : Gamma0 37) (hg : gamma0UnitMap 37 g ∈ delta37) : g ∈ T := by
  have he : gamma0UnitMap 37 (B₃ * A⁻¹) = unitEight37 := by
    rw [map_mul, map_inv]
    exact (show gamma0UnitMap 37 B₃ * (gamma0UnitMap 37 A)⁻¹ = unitEight37 by decide)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hm := T.zpow_mem (T.mul_mem hb (T.inv_mem ha)) k
  have h : g * ((B₃ * A⁻¹) ^ k)⁻¹ ∈ (gamma0UnitMap 37).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, he, hk, mul_inv_cancel]
  simpa using T.mul_mem (hker h) hm

private def pt (z : ℍ) : X D := ofQuotient (Quotient.mk'' z)

private def stabilizer (f : K D) : Subgroup (Gamma0 37) where
  carrier := {g | ∀ z : ℍ, f (pt ((g : SL(2, ℤ)) • z)) = f (pt z)}
  one_mem' := by intro z; simp
  mul_mem' := by
    intro a b ha hb z
    rw [Subgroup.coe_mul, mul_smul, ha, hb]
  inv_mem' := by
    intro a ha z
    simpa using (ha ((a : SL(2, ℤ))⁻¹ • z)).symm

private theorem ker_le (f : K D) : (gamma0UnitMap 37).ker ≤ stabilizer f := by
  intro g hg z
  have h : (g : SL(2, ℤ)) ∈ gammaDelta 37 D :=
    mem_gammaDelta_iff.mpr ⟨g.property, 1, (D).one_mem,
      congrArg Units.val (MonoidHom.mem_ker.mp hg).symm⟩
  apply congrArg f
  apply congrArg ofQuotient
  apply Quotient.sound
  exact ⟨⟨sl2zToPSL2R g.val, Subgroup.mem_map_of_mem _ h⟩,
    UpperHalfPlane.sl2zToPSL2R_smul _ _⟩

private theorem fixed (a : SL(2, ℤ)) (ht : a 0 0 + a 1 1 = 0 ∨ a 0 0 + a 1 1 = -1) :
    ∃ z : ℍ, a • z = z := by
  let m := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a
  let M : GL (Fin 2) ℝ := m
  have hp : 0 < M.val.det := by
    change 0 < (m : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [m.det_coe]; norm_num
  have he : M.IsElliptic := by
    change (m : Matrix (Fin 2) (Fin 2) ℝ).discr < 0
    rw [Matrix.discr_fin_two, m.det_coe, trace_fin_two]
    have ht' : m 0 0 + m 1 1 = 0 ∨ m 0 0 + m 1 1 = -1 := by
      simp only [m, map_apply_coe, Matrix.map_apply, Int.coe_castRingHom]
      exact_mod_cast ht
    rcases ht' with h|h <;> rw [h] <;> norm_num
  exact ⟨UpperHalfPlane.fixedPt M he,
    (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hp he).mpr rfl⟩

private theorem mem_of_elliptic (f : K D) (hf : f ≠ 0)
    (hu : ∀ (u : Γ delta37) x, order (deck D u x) f = order x f)
    (hz : ∀ z, order (pt z) f = 0)
    (a : Gamma0 37) (ha : gamma0UnitMap 37 a ∈ delta37)
    (ht : a.val 0 0 + a.val 1 1 = 0 ∨ a.val 0 0 + a.val 1 1 = -1) :
    a ∈ stabilizer f := by
  have hm : a.val ∈ gammaDelta 37 delta37 :=
    mem_gammaDelta_iff.mpr ⟨a.property, _, ha, rfl⟩
  let u : Γ delta37 := ⟨sl2zToPSL2R a.val, Subgroup.mem_map_of_mem _ hm⟩
  have he (z : ℍ) : deck D u (pt z) = pt (a.val • z) :=
    congrArg (fun w : ℍ => pt w) (UpperHalfPlane.sl2zToPSL2R_smul a.val z)
  obtain ⟨p, hp⟩ := fixed a.val ht
  have hp' : deck D u (pt p) = pt p := by rw [he, hp]
  intro z
  exact (congrArg f (he z).symm).trans (invariant_of_fixed f hf _ (hu u) _ hp' (hz p) (pt z))

private theorem all_invariant (f : K D) (hf : f ≠ 0)
    (hu : ∀ (u : Γ delta37) x, order (deck D u x) f = order x f)
    (hz : ∀ z, order (pt z) f = 0) :
    ∀ (u : Γ delta37) (x : X D), f (deck D u x) = f x := by
  have ha : A ∈ stabilizer f :=
    mem_of_elliptic f hf hu hz A (show gamma0UnitMap 37 A ∈ delta37 from
      ⟨3, by decide⟩) (by decide)
  have hb : B₃ ∈ stabilizer f :=
    mem_of_elliptic f hf hu hz B₃ (show gamma0UnitMap 37 B₃ ∈ delta37 from
      ⟨4, by decide⟩) (by decide)
  rintro ⟨_, a, h, rfl⟩
  let u : Γ delta37 := ⟨sl2zToPSL2R a, Subgroup.mem_map_of_mem _ h⟩
  let g : Gamma0 37 := ⟨a, gammaDelta_le_gamma0 37 delta37 h⟩
  have hg : gamma0UnitMap 37 g ∈ delta37 := by
    obtain ⟨_, w, hw, he⟩ := mem_gammaDelta_iff.mp h
    exact (show gamma0UnitMap 37 g = w from Units.ext he.symm).symm ▸ hw
  have hm := generation _ (ker_le f) ha hb g hg
  have he : f ∘ deck D u = f := by
    apply (f.continuous.comp (deck D u).continuous).ext_on dense_range_ofQuotient f.continuous
    rintro _ ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | _ z =>
      change f (pt (sl2zToPSL2R a • z)) = f (pt z)
      rw [UpperHalfPlane.sl2zToPSL2R_smul]
      exact hm z
  exact congrFun he

/-- Injectivity of pullback on divisor classes represented by cusp divisors.
The support condition means vanishing of the coefficient at every interior point. -/
theorem cuspidal_class_zero_iff (C : WeilDivisor (X delta37))
    (hC : ∀ z : ℍ, coeff C (ofQuotient (Quotient.mk'' z)) = 0) :
    (orderSystem (X D)).divisorClass (divisorPullback (forget pmOne_le_delta37) C) = 0 ↔
      (orderSystem (X delta37)).divisorClass C = 0 := by
  let π := forget pmOne_le_delta37
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (orderSystem (X D)).divisorClass_eq_zero_iff.mp h
    let f : K D := v.toMul
    have hf : f ≠ 0 := v.toMul.ne_zero
    have ho (x : X D) : order x f =
        (((localMultiplicity π x : ℤ) * coeff C (π x) : ℤ) : WithTop ℤ) := by
      have hh := coe_coeff_principalDivisor_orderSystem v x
      change (orderSystem (X D)).principalDivisor v = divisorPullback π C at hv
      rw [hv, coeff_divisorPullback] at hh
      exact hh.symm
    apply class_zero_of_invariant pmOne_le_delta37 C f hf hv
    apply all_invariant f hf
    · intro u x
      have he := localMultiplicity_forget_apply pmOne_le_delta37 (deck D u)
        (1 : Analytic.Aut (gammaDelta 37 delta37)) (deck_over pmOne_le_delta37 u) x
      rw [ho, ho, show localMultiplicity π (deck D u x) = localMultiplicity π x from he,
        show π (deck D u x) = π x from deck_over pmOne_le_delta37 u x]
    · intro z
      rw [ho, show coeff C (π (pt z)) = 0 from hC z, mul_zero, WithTop.coe_zero]
  · intro h
    obtain ⟨v, hv⟩ := (orderSystem (X delta37)).divisorClass_eq_zero_iff.mp h
    apply (orderSystem (X D)).divisorClass_eq_zero_iff.mpr
    rw [← hv]
    exact ⟨_, principalDivisor_comap π v.toMul⟩

/-- The order of a cuspidal class on the intermediate curve is exactly
the order of its pullback, including the case of infinite order. -/
theorem cuspidal_order (C : WeilDivisor (X delta37))
    (hC : ∀ z : ℍ, coeff C (ofQuotient (Quotient.mk'' z)) = 0) :
    addOrderOf ((orderSystem (X delta37)).divisorClass C) =
      addOrderOf ((orderSystem (X D)).divisorClass
        (divisorPullback (forget pmOne_le_delta37) C)) := by
  have he (n : ℕ) :
      n • (orderSystem (X D)).divisorClass (divisorPullback (forget pmOne_le_delta37) C) = 0 ↔
        n • (orderSystem (X delta37)).divisorClass C = 0 := by
    rw [← map_nsmul, ← map_nsmul, ← map_nsmul]
    apply cuspidal_class_zero_iff
    intro z
    simp [WeilDivisor.coeff, Finsupp.smul_apply, show C (ofQuotient (Quotient.mk'' z)) = 0 from hC z]
  exact Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((he _).mp
    (addOrderOf_nsmul_eq_zero _))) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((he _).mpr
    (addOrderOf_nsmul_eq_zero _)))

end Paper60.Yang37.Descent
