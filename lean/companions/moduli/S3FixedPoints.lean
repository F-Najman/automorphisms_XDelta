import S3FixedTate
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero

/-! # Paper 60, Lemma 3.3, the geometric dimension

A pointwise fixed abelian subvariety is enough, even when only the injective
additive map on geometric points is supplied. We work over an arbitrary
algebraically closed field of characteristic zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Fixed
open AlgebraicCurve ModularCurve
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
local notation "base" => Spec (CommRingCat.of K)
variable {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle K f) (d : ℕ) [SmoothOfRelativeDimension d f]
local notation "Pts" => SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f

include hc hA d in
/-- The rational Tate rank of an abelian scheme given by an additive model
of its geometric points. The rank follows from counting the actual torsion. -/
theorem rank_of_points {M : Type} [AddCommGroup M] (e : Pts ≃ M)
    (hadd : ∀ x y, e (L.mul (𝟙 base) x y) = e x + e y) (p : ℕ) [Fact p.Prime] :
    Module.finrank ℚ_[p] (RationalTateModule p M) = 2 * d := by
  have one : e (L.one (𝟙 base)) = 0 := by
    apply add_left_cancel (a := e (L.one (𝟙 base)))
    rw [← hadd, L.one_mul, add_zero]
  have nsmul (n : ℕ) (x : Pts) : e (L.nsmul (𝟙 base) n x) = n • e x := by
    induction n with
    | zero => rw [L.nsmul_zero, one, zero_smul]
    | succ n ih => rw [L.nsmul_succ, hadd, ih, succ_nsmul]
  have card (n : ℕ) (hn : n ≠ 0) :
      Nat.card (Submodule.torsionBy ℤ M (n : ℤ)) = n ^ (2 * d) := by
    have h := RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero
      K f L hc hA d n (by exact_mod_cast hn)
    rw [← h]
    apply Eq.symm
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e ?_
    intro x
    change L.nsmul (𝟙 base) n x = L.one (𝟙 base) ↔ (n : ℤ) • e x = 0
    rw [← e.injective.eq_iff, nsmul, one, natCast_zsmul]
  exact (TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq p M (2*d)
    (fun n => card _ (pow_ne_zero n (Fact.out : p.Prime).ne_zero))).2.2.2

variable {F : Type} [Field F] [Algebra K F]

include hc hA d in
/-- Lemma 3.3 for a curve presented by its function field. Here `σ` acts
on divisor classes. Either direction of the automorphism can be used, since
a point is fixed if and only if it is fixed by the inverse. -/
theorem lemma33 (hF : TauCeti.IsFunctionField K F) (hg : 2 ≤ genusFF K F)
    (σ : F ≃ₐ[K] F) (hne : σ ≠ 1)
    (i : Pts → Pic0 K F) (hi : Function.Injective i)
    (hadd : ∀ x y, i (L.mul (𝟙 base) x y) = i x + i y)
    (hfix : ∀ x, σ • i x = i x) :
    2 * d ≤ genusFF K F + 1 := by
  have one : i (L.one (𝟙 base)) = 0 := by
    apply add_left_cancel (a := i (L.one (𝟙 base)))
    rw [← hadd, L.one_mul, add_zero]
  let U : AddSubgroup (Pic0 K F) :=
    { carrier := Set.range i
      zero_mem' := ⟨_, one⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨_, hadd x y⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        refine ⟨L.inv (𝟙 base) x, eq_neg_of_add_eq_zero_left ?_⟩
        rw [← hadd, L.inv_mul_cancel, one] }
  have hu : ∀ x ∈ U, σ • x = x := by
    rintro _ ⟨x, rfl⟩
    exact hfix x
  let e : Pts ≃ U := Equiv.ofInjective i hi
  have he (x y : Pts) : e (L.mul (𝟙 base) x y) = e x + e y :=
    Subtype.ext (hadd x y)
  exact (rank_of_points L hc hA d e he 2).symm.le.trans (fixed_tate_bound hF hg σ hne U hu 2)

#print axioms rank_of_points
#print axioms lemma33

end
end Paper60.Fixed
