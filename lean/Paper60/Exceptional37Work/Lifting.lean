import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.AdjoinRoot

/-! Lifting a field automorphism to a cubic Kummer extension `K(w)`, `w ^ 3 = h`, when
`σ h * h` is a cube. -/

namespace Paper60
namespace Level37

open Polynomial
open scoped IntermediateField

/-- Kummer data for a cubic extension `L / K`. -/
structure Kummer (K L : Type*) [Field K] [Field L] [Algebra K L] where
  w : L
  h : K
  h_ne : h ≠ 0
  finrank_eq : Module.finrank K L = 3
  pow_eq : w ^ 3 = algebraMap K L h
  top_eq : K⟮w⟯ = ⊤

namespace Kummer

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  (kd : Kummer K L)

theorem w_ne : kd.w ≠ 0 := by
  intro h0
  have := kd.pow_eq
  rw [h0] at this
  have h1 : algebraMap K L kd.h = 0 := by rw [← this]; norm_num
  exact kd.h_ne ((map_eq_zero _).mp h1)

theorem minpoly_eq : minpoly K kd.w = X ^ 3 - C kd.h := by
  have hint : IsIntegral K kd.w := .of_finite K kd.w
  have hdvd : minpoly K kd.w ∣ X ^ 3 - C kd.h :=
    minpoly.dvd K kd.w (by simp [kd.pow_eq])
  have hdeg : (minpoly K kd.w).natDegree = 3 := by
    rw [← IntermediateField.adjoin.finrank hint, kd.top_eq, IntermediateField.finrank_top',
      kd.finrank_eq]
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_X_pow_sub_C kd.h (by norm_num)) hdvd (by rw [natDegree_X_pow_sub_C, hdeg])).symm

/-- The presentation of `L` as `K[X] / (X ^ 3 - h)`. -/
noncomputable def psi : AdjoinRoot (minpoly K kd.w) ≃ₐ[K] L :=
  (IntermediateField.adjoinRootEquivAdjoin K (IsIntegral.of_finite K kd.w)).trans
    ((IntermediateField.equivOfEq kd.top_eq).trans IntermediateField.topEquiv)

theorem psi_root : kd.psi (AdjoinRoot.root _) = kd.w := by
  rw [psi]
  simp only [AlgEquiv.trans_apply, IntermediateField.adjoinRootEquivAdjoin_apply_root]
  rfl

variable (σ : K ≃+* K) (u : K) (hu : σ kd.h * kd.h = u ^ 3)

/-- The twisted radical `u / w`. -/
noncomputable def w' : L := algebraMap K L u / kd.w

include hu in
theorem w'_pow : kd.w' u ^ 3 = algebraMap K L (σ kd.h) := by
  have hh : algebraMap K L kd.h ≠ 0 := by
    intro h0; exact kd.h_ne ((map_eq_zero _).mp h0)
  rw [w', div_pow, kd.pow_eq, ← map_pow, ← hu, map_mul, mul_div_cancel_right₀ _ hh]

include hu in
theorem eval₂_w' : (minpoly K kd.w).eval₂ ((algebraMap K L).comp σ.toRingHom) (kd.w' u) = 0 := by
  rw [kd.minpoly_eq]
  simp [eval₂_sub, w'_pow kd σ u hu]

/-- The lift of `σ` sending `w` to `u / w`. -/
noncomputable def twist : L →+* L :=
  (AdjoinRoot.lift ((algebraMap K L).comp σ.toRingHom) (kd.w' u) (eval₂_w' kd σ u hu)).comp
    kd.psi.symm.toRingEquiv.toRingHom

theorem twist_algebraMap (k : K) : kd.twist σ u hu (algebraMap K L k) = algebraMap K L (σ k) := by
  have : kd.psi.symm (algebraMap K L k) = AdjoinRoot.of _ k := by
    rw [AlgEquiv.commutes]; rfl
  change AdjoinRoot.lift ((algebraMap K L).comp σ.toRingHom) (kd.w' u) (eval₂_w' kd σ u hu)
    (kd.psi.symm (algebraMap K L k)) = _
  rw [this, AdjoinRoot.lift_of]; rfl

theorem twist_w : kd.twist σ u hu kd.w = kd.w' u := by
  have : kd.psi.symm kd.w = AdjoinRoot.root _ := by
    have h1 := kd.psi.symm_apply_apply (AdjoinRoot.root (minpoly K kd.w))
    rwa [kd.psi_root] at h1
  change AdjoinRoot.lift ((algebraMap K L).comp σ.toRingHom) (kd.w' u) (eval₂_w' kd σ u hu)
    (kd.psi.symm kd.w) = _
  rw [this, AdjoinRoot.lift_root]

/-- Two ring endomorphisms of `L` that agree on `K` and on `w` are equal. -/
theorem ringHom_ext (f g : L →+* L) (hk : ∀ k, f (algebraMap K L k) = g (algebraMap K L k))
    (hw : f kd.w = g kd.w) : f = g := by
  have hcomp : f.comp kd.psi.toAlgHom.toRingHom = g.comp kd.psi.toAlgHom.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · ext k
      have : kd.psi (AdjoinRoot.of _ k) = algebraMap K L k := by
        have := kd.psi.commutes k
        rwa [AdjoinRoot.algebraMap_eq] at this
      show f (kd.psi (AdjoinRoot.of _ k)) = g (kd.psi (AdjoinRoot.of _ k))
      rw [this]; exact hk k
    · show f (kd.psi (AdjoinRoot.root _)) = g (kd.psi (AdjoinRoot.root _))
      rw [kd.psi_root]; exact hw
  ext y
  obtain ⟨a, rfl⟩ := kd.psi.surjective y
  exact congrArg (fun F : AdjoinRoot (minpoly K kd.w) →+* L => F a) hcomp

theorem exists_lift (σ : K ≃+* K) (u : K) (hu : σ kd.h * kd.h = u ^ 3) :
    ∃ τ : L ≃+* L, ∀ k, τ (algebraMap K L k) = algebraMap K L (σ k) := by
  have hu' : σ.symm kd.h * kd.h = (σ.symm u) ^ 3 := by
    have := congrArg σ.symm hu
    simpa [map_mul, map_pow, mul_comm] using this
  have hh : algebraMap K L kd.h ≠ 0 := fun h0 => kd.h_ne ((map_eq_zero _).mp h0)
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at hu
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hu
    rcases mul_eq_zero.mp hu with h1 | h1
    · exact kd.h_ne (σ.injective (by simpa using h1))
    · exact kd.h_ne h1
  have hu0' : σ.symm u ≠ 0 := fun h0 => hu0 (σ.symm.injective (by simpa using h0))
  have hwu : algebraMap K L u ≠ 0 := fun h0 => hu0 ((map_eq_zero _).mp h0)
  have hwu' : algebraMap K L (σ.symm u) ≠ 0 := fun h0 => hu0' ((map_eq_zero _).mp h0)
  let f := kd.twist σ u hu
  let g := kd.twist σ.symm (σ.symm u) hu'
  have hfa := kd.twist_algebraMap σ u hu
  have hga := kd.twist_algebraMap σ.symm (σ.symm u) hu'
  have hfw := kd.twist_w σ u hu
  have hgw := kd.twist_w σ.symm (σ.symm u) hu'
  have hgf : g.comp f = RingHom.id L := by
    apply kd.ringHom_ext
    · intro k
      change g (f (algebraMap K L k)) = algebraMap K L k
      rw [hfa, hga]; simp
    · change g (f kd.w) = kd.w
      have hw0 := kd.w_ne
      rw [hfw]
      show g (algebraMap K L u / kd.w) = kd.w
      rw [map_div₀, hga, hgw]
      show algebraMap K L (σ.symm u) / (algebraMap K L (σ.symm u) / kd.w) = kd.w
      field_simp
  have hfg : f.comp g = RingHom.id L := by
    apply kd.ringHom_ext
    · intro k
      change f (g (algebraMap K L k)) = algebraMap K L k
      rw [hga, hfa]; simp
    · change f (g kd.w) = kd.w
      have hw0 := kd.w_ne
      rw [hgw]
      show f (algebraMap K L (σ.symm u) / kd.w) = kd.w
      rw [map_div₀, hfa, hfw]
      simp only [RingEquiv.apply_symm_apply]
      show algebraMap K L u / (algebraMap K L u / kd.w) = kd.w
      field_simp
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, hfa⟩

end Kummer

#print axioms Kummer.exists_lift

end Level37
end Paper60
