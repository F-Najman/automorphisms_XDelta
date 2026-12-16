import CheckIntersectionPeriodTrace
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Positive forms and the Tate representation of a period quotient

A single integral basis compares the Tate and real actions entry by entry.
After transporting coefficients to the complex numbers, change to a real
orthonormal basis for the given positive form.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace Paper60.OggHecke
open PeriodTate TensorProduct
open scoped TensorProduct Matrix
noncomputable section

private theorem positiveBasis {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsymm : ∀ x y, g x y = g y x) (hpos : ∀ x : V, x ≠ 0 → 0 < g x x) :
    ∃ d : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V, ∀ i, d.coord i = g (d i) := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := g) ⟨hsymm⟩
  let r i := Real.sqrt (g (b i) (b i))
  have hr (i) : r i ≠ 0 := (Real.sqrt_pos.mpr (hpos _ (b.ne_zero i))).ne'
  let w i : ℝˣ := (Units.mk0 (r i) (hr i))⁻¹
  let d := b.unitsSMul w
  refine ⟨d, fun i => d.ext fun j => ?_⟩
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hd (l) : d l = (r l)⁻¹ • b l := Module.Basis.unitsSMul_apply l
  rw [hd, hd, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    have hsq : r i * r i = g (b i) (b i) :=
      Real.mul_self_sqrt (hpos _ (b.ne_zero i)).le
    rw [ite_eq_left rfl, ← hsq, inv_mul_cancel_left₀ (hr i), inv_mul_cancel₀ (hr i)]
  · have hz : g (b i) (b j) = 0 := hb hij
    simp [Ne.symm hij, hz]

private theorem matrixBasisChange {V : Type} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (b d : Module.Basis (Fin n) ℝ V) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ,
      (∀ X, (C X).trace = X.trace) ∧ ∀ U : Module.End ℝ V,
        C (Complex.ofRealHom.mapMatrix (LinearMap.toMatrix b b U)) =
          Complex.ofRealHom.mapMatrix (LinearMap.toMatrix d d U) := by
  let S := Complex.ofRealHom.mapMatrix (LinearMap.toMatrix b d LinearMap.id)
  let R := Complex.ofRealHom.mapMatrix (LinearMap.toMatrix d b LinearMap.id)
  have hSR : S * R = 1 := by
    unfold S R
    rw [← map_mul, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id, map_one]
  have hRS : R * S = 1 := by
    unfold S R
    rw [← map_mul, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id, map_one]
  refine ⟨{ toFun := fun X => S * X * R
            map_one' := by rw [mul_one, hSR]
            map_zero' := by rw [mul_zero, zero_mul]
            map_add' := fun X Y => by rw [mul_add, add_mul]
            map_mul' := fun X Y => by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc R S, hRS, one_mul] }, ?_, ?_⟩
  · intro X
    change (S * X * R).trace = _
    rw [Matrix.trace_mul_cycle, hRS, one_mul]
  · intro U
    change S * _ * R = _
    unfold S R
    rw [← map_mul, ← map_mul, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp,
      LinearMap.id_comp, LinearMap.comp_id]

variable {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup A]

private theorem commonPeriodBasis (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (q : V →+ A) (hq : Function.Surjective q) (hker : ∀ x : V, q x = 0 ↔ x ∈ L)
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k] (τ : k ≃+* ℂ) :
    ∃ (B : Module.Basis (Fin (Module.finrank ℝ V)) k (k ⊗[ℤ_[p]] TateModule p A))
      (bR : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V),
      ∀ (u : AddMonoid.End A) (U : Module.End ℝ V), (∀ x, u (q x) = q (U x)) →
      τ.toRingHom.mapMatrix (LinearMap.toMatrix B B
        ((TateModule.rep p A (AddMonoid.End A) u).baseChange k)) =
        Complex.ofRealHom.mapMatrix (LinearMap.toMatrix bR bR U) := by
  classical
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.finBasisOfFinrankEq ℤ L (ZLattice.rank ℝ L)
  have he : q.toIntLinearMap.ker = L := Submodule.ext hker
  have hquot : ∃ J : A ≃+ V ⧸ L, ∀ x : V, J (q x) = Submodule.Quotient.mk x := by
    subst L
    exact ⟨(q.toIntLinearMap.quotKerEquivOfSurjective hq).symm.toAddEquiv,
      fun x => q.toIntLinearMap.quotKerEquivOfSurjective_symm_apply hq x⟩
  obtain ⟨J, hJ⟩ := hquot
  let e := (tateEquivOfInjective (p := p) J.toAddMonoidHom J.injective
    (fun y _ => J.surjective y)).trans (phi2 ℝ p L b).symm
  let E := (LinearEquiv.baseChange ℤ_[p] k _ _ e).trans
    (AlgebraTensorModule.cancelBaseChange ℤ ℤ_[p] k k L)
  refine ⟨(Algebra.TensorProduct.basis k b).map E.symm, b.ofZLatticeBasis ℝ L, ?_⟩
  intro u U hu
  have hs : ∀ x ∈ L, U x ∈ L := by
    intro x hx
    rw [← hker, ← hu, (hker _).mpr hx, map_zero]
  let T : Module.End ℤ L :=
    LinearMap.codRestrict L ((U.restrictScalars ℤ).comp L.subtype) (fun x => hs _ x.2)
  have hU (a : A) : J (u a) = quotEnd ℝ L U hs (J a) := by
    obtain ⟨x, rfl⟩ := hq a
    rw [hu, hJ, hJ, quotEnd_mk]
  let f := TateModule.rep p A (AddMonoid.End A) u
  have hT (z : TateModule p A) : e (f z) = T.baseChange ℤ_[p] (e z) := by
    apply assemble ℝ p L b U hs T (fun _ => rfl) J.toAddMonoidHom J.injective
      (fun y _ => J.surjective y) u hU z (f z)
    intro i
    rfl
  have hE (z : k ⊗[ℤ_[p]] TateModule p A) :
      E ((f.baseChange k) z) = (T.baseChange k) (E z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a t =>
      simp only [E, LinearEquiv.trans_apply, LinearMap.baseChange_tmul,
        LinearEquiv.baseChange_tmul, hT]
      generalize e t = w
      induction w using TensorProduct.inductionOn with
      | tmul b l => simp
      | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | add z w hz hw => simp [hz, hw]
  ext i j
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_repr,
    Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.symm_symm, hE,
    LinearEquiv.apply_symm_apply, Algebra.TensorProduct.basis_apply, LinearMap.baseChange_tmul,
    Algebra.TensorProduct.basis_repr_tmul, Module.Basis.ofZLatticeBasis_apply]
  have hUj : U (b j) = (T (b j) : V) := rfl
  rw [hUj, Module.Basis.ofZLatticeBasis_repr_apply]
  simp

/-- The complex matrix realization of the Tate module can be chosen once for
all adjoint pairs of maps lifted to the period space. It preserves the trace
of every endomorphism after transport of coefficients by `τ`. -/
theorem exists_positive_period_rep (L : Submodule ℤ V) [DiscreteTopology L]
    (hspan : Submodule.span ℝ (L : Set V) = ⊤)
    (q : V →+ A) (hq : Function.Surjective q) (hker : ∀ x : V, q x = 0 ↔ x ∈ L)
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ x y, g x y = g y x)
    (hpos : ∀ x : V, x ≠ 0 → 0 < g x x)
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k] (τ : k ≃+* ℂ) :
    ∃ (n : ℕ) (ρ : Module.End k (k ⊗[ℤ_[p]] TateModule p A) →+* Matrix (Fin n) (Fin n) ℂ),
      (∀ F, (ρ F).trace = τ (LinearMap.trace k (k ⊗[ℤ_[p]] TateModule p A) F)) ∧
      ∀ (u v : AddMonoid.End A) (U V' : Module.End ℝ V),
        (∀ x, u (q x) = q (U x)) → (∀ x, v (q x) = q (V' x)) →
        (∀ x y, g (U x) y = g x (V' y)) →
        (ρ ((TateModule.rep p A (AddMonoid.End A) u).baseChange k))ᴴ =
          ρ ((TateModule.rep p A (AddMonoid.End A) v).baseChange k) := by
  let : IsZLattice ℝ L := ⟨hspan⟩
  obtain ⟨B, bR, hB⟩ := commonPeriodBasis L q hq hker p k τ
  obtain ⟨d, hd⟩ := positiveBasis g hsymm hpos
  obtain ⟨C, htr, hC⟩ := matrixBasisChange bR d
  let ρ := C.comp (τ.toRingHom.mapMatrix.comp (LinearMap.toMatrixAlgEquiv B).toRingHom)
  have he (F : Module.End k (k ⊗[ℤ_[p]] TateModule p A)) :
      ρ F = C (τ.toRingHom.mapMatrix (LinearMap.toMatrix B B F)) := rfl
  refine ⟨_, ρ, ?_, ?_⟩
  · intro F
    rw [he, htr, LinearMap.trace_eq_matrix_trace k B, RingHom.mapMatrix_apply]
    exact (AddMonoidHom.map_trace τ.toRingHom _).symm
  · intro u v U V' hu hv hadj
    rw [he, he, hB u U hu, hB v V' hv, hC, hC]
    ext i j
    rw [Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      ← Module.Basis.coord_apply, ← Module.Basis.coord_apply, hd, hd,
      hsymm (d j) (U (d i)), hadj]
    exact Complex.conj_ofReal _

#print axioms exists_positive_period_rep

end
end Paper60.OggHecke
