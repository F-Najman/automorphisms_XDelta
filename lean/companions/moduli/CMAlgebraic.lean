import CMScheme

/-! Algebraic realization of a polynomial in the integral correspondences. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false
namespace Paper60.CMComparison

open Paper60.OggPort Paper60.SectionSeven AlgebraicCurve ModularCurve
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)
local notation "compPt" => NeronModelInfra.schemeHomOverComp

variable {X Y Z : Scheme.{0}} {f : X ⟶ base} {g : Y ⟶ base} {h : Z ⟶ base}

def Respects (L : RelativeGroupLaw Qbar f) (M : RelativeGroupLaw Qbar g)
    (a : SchemeHomOver f g) : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ base) (x y : SchemeHomOver t f),
    compPt (L.mul t x y) a = M.mul t (compPt x a) (compPt y a)

variable {L : RelativeGroupLaw Qbar f} {M : RelativeGroupLaw Qbar g}
    {P : RelativeGroupLaw Qbar h} {a : SchemeHomOver f g} {b : SchemeHomOver g h}

theorem Respects.comp (hb : Respects M P b) (ha : Respects L M a) :
    Respects L P (compPt a b) := by
  intro T t x y
  rw [← schemeHomOverComp_assoc, ha, hb, schemeHomOverComp_assoc, schemeHomOverComp_assoc]

theorem Respects.one (ha : Respects L M a) {T : Scheme.{0}} (t : T ⟶ base) :
    compPt (L.one t) a = M.one t := by
  let := M.pointGroup t
  apply mul_left_cancel (a := compPt (L.one t) a)
  change M.mul t _ _ = M.mul t _ _
  rw [← ha, L.one_mul, M.mul_one]

theorem Respects.prod {a' : SchemeHomOver f g} (ha : Respects L M a)
    (ha' : Respects L M a') (hc : M.IsCommutative) : Respects L M (M.mul f a a') := by
  intro T t x y
  have act (z : SchemeHomOver t f) :
      compPt z (M.mul f a a') = M.mul t (compPt z a) (compPt z a') :=
    M.mul_natural f t z.1 z.2 a a'
  rw [act, act, act, ha, ha', M.mul_assoc, ← M.mul_assoc t (compPt y a),
    hc t (compPt y a) (compPt x a'), M.mul_assoc, ← M.mul_assoc]

theorem compPt_inv (M : RelativeGroupLaw Qbar g) (a : SchemeHomOver f g)
    {T : Scheme.{0}} {t : T ⟶ base} (z : SchemeHomOver t f) :
    compPt z (M.inv f a) = M.inv t (compPt z a) := by
  let := M.pointGroup t
  apply eq_inv_of_mul_eq_one_left
  exact (M.mul_natural f t z.1 z.2 _ _).symm.trans (by
    rw [M.inv_mul_cancel, M.one_natural]; rfl)

theorem Respects.inv (ha : Respects L M a) (hc : M.IsCommutative) :
    Respects L M (M.inv f a) := by
  intro T t x y
  rw [compPt_inv, compPt_inv, compPt_inv, ha, hc]
  let := M.pointGroup t
  exact mul_inv_rev _ _

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}

/-- The ambient Jacobian data used by the comparison. The point identification
is a group equivalence. A separate hypothesis below specifies the actual correspondences. -/
structure JacobianPoints (Δ : Subgroup (ZMod N)ˣ) (L : RelativeGroupLaw Qbar f) where
  abelian : AbelianSchemePropertyBundle Qbar f
  comm : L.IsCommutative
  pts : JH N Δ ≃ SchemeHomOver (𝟙 base) f
  add : ∀ x y, pts (x + y) = L.mul (𝟙 base) (pts x) (pts y)

namespace JacobianPoints
variable (E : JacobianPoints Δ L)

def Algebraic (u : AddMonoid.End (JH N Δ)) : Prop :=
  ∃ a : SchemeHomOver f f, Respects L L a ∧ ∀ x, compPt (E.pts x) a = E.pts (u x)

omit [NeZero N] in
theorem one : E.pts 0 = L.one (𝟙 base) := by
  let := L.pointGroup (𝟙 base)
  apply mul_left_cancel (a := E.pts 0)
  change L.mul _ _ _ = L.mul _ _ _
  rw [← E.add, add_zero, L.mul_one]

omit [NeZero N] in
theorem neg (x : JH N Δ) : E.pts (-x) = L.inv (𝟙 base) (E.pts x) := by
  let := L.pointGroup (𝟙 base)
  apply eq_inv_of_mul_eq_one_left
  exact (E.add _ _).symm.trans (by rw [neg_add_cancel, E.one]; rfl)

omit [NeZero N] in
theorem alg_id : E.Algebraic 1 :=
  ⟨schemeHomOverId f, by intro T t x y; simp, fun x => schemeHomOverComp_id_right _⟩

omit [NeZero N] in
theorem alg_zero : E.Algebraic 0 := by
  refine ⟨L.one f, ?_, ?_⟩
  · intro T t x y
    have act (z : SchemeHomOver t f) : compPt z (L.one f) = L.one t :=
      L.one_natural f t z.1 z.2
    rw [act, act, act, L.one_mul]
  · intro x
    exact (L.one_natural f _ (E.pts x).1 (E.pts x).2).trans E.one.symm

variable {E} {u v : AddMonoid.End (JH N Δ)}

omit [NeZero N] in
theorem Algebraic.add (hu : E.Algebraic u) (hv : E.Algebraic v) : E.Algebraic (u + v) := by
  obtain ⟨a, ha, h⟩ := hu
  obtain ⟨a', ha', h'⟩ := hv
  refine ⟨L.mul f a a', ha.prod ha' E.comm, fun x => ?_⟩
  change compPt _ _ = E.pts (u x + v x)
  rw [E.add, ← h, ← h']
  exact L.mul_natural f _ (E.pts x).1 (E.pts x).2 a a'

omit [NeZero N] in
theorem Algebraic.neg (hu : E.Algebraic u) : E.Algebraic (-u) := by
  obtain ⟨a, ha, h⟩ := hu
  refine ⟨L.inv f a, ha.inv E.comm, fun x => ?_⟩
  change compPt _ _ = E.pts (-(u x))
  rw [E.neg, compPt_inv, h]

omit [NeZero N] in
theorem Algebraic.mul (hu : E.Algebraic u) (hv : E.Algebraic v) : E.Algebraic (u * v) := by
  obtain ⟨a, ha, h⟩ := hu
  obtain ⟨a', ha', h'⟩ := hv
  refine ⟨compPt a' a, ha.comp ha', fun x => ?_⟩
  rw [← schemeHomOverComp_assoc, h', h]
  rfl

omit [NeZero N] in
theorem Algebraic.zsmul (hu : E.Algebraic u) (m : ℤ) : E.Algebraic (m • u) := by
  have aux (n : ℕ) : E.Algebraic (n • u) := by
    induction n with
    | zero => rw [zero_nsmul]; exact E.alg_zero
    | succ n ih => rw [succ_nsmul]; exact ih.add hu
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact aux n
  | negSucc n =>
    have e : Int.negSucc n • u = -((n+1) • u) := by
      rw [Int.negSucc_eq, ← Nat.cast_succ]
      exact (neg_zsmul u (↑(n+1) : ℤ)).trans (congrArg Neg.neg (natCast_zsmul u (n+1)))
    rw [e]
    exact (aux _).neg

variable (E)

/-- The only compatibility needed is for the good generators on geometric points. -/
def HasGenerators : Prop := ∀ j, E.Algebraic (generator Δ j)

omit [NeZero N] in
theorem eval_algebraic (H : E.HasGenerators) {Q : PolynomialAt N} (hu : Evaluates Δ Q u) :
    E.Algebraic u := by
  induction hu with
  | constant m => exact E.alg_id.zsmul m
  | add _ _ h k => exact h.add k
  | step j _ h => exact (H j).mul h

theorem both_algebraic (H : E.HasGenerators) (A : CMOperator Δ) :
    E.Algebraic A.op ∧ E.Algebraic (complement A.scale A.op) := by
  have hu := E.eval_algebraic H A.evaluation
  refine ⟨hu, ?_⟩
  rw [complement, sub_eq_add_neg]
  exact (E.alg_id.zsmul A.scale).add hu.neg

end JacobianPoints
#print axioms JacobianPoints.both_algebraic

end
end Paper60.CMComparison
