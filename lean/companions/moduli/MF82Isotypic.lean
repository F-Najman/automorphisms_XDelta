import MF82Cross

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.Descent Paper60.OggPort Paper60.OggHecke Paper60.SectionSeven
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped MatrixGroups Classical

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "K" d:max => ↥(twistedInvariants N d κ)

open Paper60.CMComparison GoodReductionJacobian
local notation "compPt" => NeronModelInfra.schemeHomOverComp
local notation "Pic" => PicModel ↥(xHFunctionFieldBar N Δ)
local notation "EndJ" => AddMonoid.End (JH N Δ)
local notation "H" => Deck.group N Δ Δ'
local notation "Ga" => ((B Δ) ≃ₐ[Qbar] (B Δ))

open scoped TensorProduct
namespace Blocks

section Ring
variable {A : Type} [Ring A] (p q : A) (m n : ℤ)
private theorem square_other (h : p*p = m • p) :
    (m • 1 - p) * (m • 1 - p) = m • (m • 1 - p) := by
  rw [sub_mul, mul_sub p, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h,
    sub_self, sub_zero]
private theorem central_other (h : p*q = q*p) :
    (m • 1 - p) * q = q * (m • 1 - p) := by
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
private theorem square_prod (hp : p*p = m • p) (hq : q*q = n • q) (h : q*p = p*q) :
    (p*q) * (p*q) = (m*n) • (p*q) := by
  rw [mul_assoc, ← mul_assoc q, h, mul_assoc p, hq,
    mul_smul_comm, mul_smul_comm, ← mul_assoc, hp, smul_mul_assoc, smul_smul, mul_comm n]
theorem split_op : p*q + p*(n • 1 - q) = n • p := by
  rw [← mul_add, add_sub_cancel, mul_smul_comm, mul_one]
private theorem other_zero (h : p*p = m • p) : p * (m • 1 - p) = 0 := by
  rw [mul_sub, mul_smul_comm, mul_one, h, sub_self]
end Ring


/-- A central idempotent of the geometric endomorphism algebra over ℚ,
represented by an integral geometric endomorphism and a nonzero denominator.
Centrality is tested against *all* geometric group endomorphisms. -/
structure Cut (I : PicModel ↥(xHFunctionFieldBar N Δ)) where
  op : AddMonoid.End (JH N Δ)
  scale : ℤ
  nz : scale ≠ 0
  alg : I.fourier.Algebraic op
  square : op * op = scale • op
  central : ∀ v, I.fourier.Algebraic v → op * v = v * op

variable {I : PicModel ↥(xHFunctionFieldBar N Δ)}
namespace Cut
variable (P Q : Cut I)

/-- A geometric isotypic component is the image of a primitive central idempotent.
A primitive idempotent is nonzero and has no proper central splitting. -/
def Primitive : Prop :=
  P.op ≠ 0 ∧ ∀ Q : Cut I, P.op * Q.op = 0 ∨ P.op * Q.op = Q.scale • P.op

/-- Nonzero projections to both the trivial and the nontrivial deck parts. -/
def Shared (Δ' : Subgroup (ZMod N)ˣ) : Prop :=
  Images.norm N Δ Δ' * P.op ≠ 0 ∧ Images.complement N Δ Δ' * P.op ≠ 0

def whole (I : PicModel ↥(xHFunctionFieldBar N Δ)) : Cut I where
  op := 1
  scale := 1
  nz := one_ne_zero
  alg := I.fourier.alg_id
  square := by simp
  central := by simp

def other : Cut I where
  op := P.scale • (1 : AddMonoid.End (JH N Δ)) - P.op
  scale := P.scale
  nz := P.nz
  alg := by
    rw [sub_eq_add_neg]
    exact (I.fourier.alg_id.zsmul _).add P.alg.neg
  square := square_other P.op P.scale P.square
  central v h := central_other P.op v P.scale (P.central v h)

def meet : Cut I where
  op := P.op * Q.op
  scale := P.scale * Q.scale
  nz := mul_ne_zero P.nz Q.nz
  alg := P.alg.mul Q.alg
  square := square_prod P.op Q.op P.scale Q.scale P.square Q.square (Q.central _ P.alg)
  central v h := by
    rw [mul_assoc, Q.central v h, ← mul_assoc, P.central v h, mul_assoc]

omit [NeZero N] in
theorem meet_left : (P.meet Q).op.range ≤ P.op.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨Q.op x, rfl⟩

omit [NeZero N] in
theorem meet_right : (P.meet Q).op.range ≤ Q.op.range := by
  change (P.op * Q.op).range ≤ Q.op.range
  rw [P.central _ Q.alg]
  exact Q.meet_left P

theorem split_le : P.op.range ≤ (P.meet Q).op.range ⊔ (P.meet Q.other).op.range := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := CMOperator.divisible Q.scale Q.nz x
  have he : (P.meet Q).op + (P.meet Q.other).op = Q.scale • P.op := by
    change P.op * Q.op + P.op * (Q.scale • 1 - Q.op) = _
    exact split_op P.op Q.op Q.scale
  rw [map_zsmul]
  change ((Q.scale • P.op) y) ∈ _
  rw [← he]
  exact AddSubgroup.add_mem_sup ⟨y,rfl⟩ ⟨y,rfl⟩

omit [NeZero N] in
theorem scale_on {x : JH N Δ} (hx : x ∈ P.op.range) : P.op x = P.scale • x := by
  obtain ⟨y,rfl⟩ := hx
  exact DFunLike.congr_fun P.square y

omit [NeZero N] in
theorem inter_zero {x : JH N Δ} (hx : x ∈ P.other.op.range) : P.op x = 0 := by
  obtain ⟨y,rfl⟩ := hx
  change (P.op * (P.scale • 1 - P.op)) y = 0
  rw [other_zero P.op P.scale P.square]
  rfl

end Cut

/-- The sum in Lemma 8.2(b), taken on geometric points. -/
def sharedPart (I : PicModel ↥(xHFunctionFieldBar N Δ)) (Δ' : Subgroup (ZMod N)ˣ) : AddSubgroup (JH N Δ) :=
  ⨆ P : Cut I, ⨆ (_ : P.Primitive ∧ P.Shared Δ'), P.op.range

end Blocks

/-- The size test uses the scheme dimension of the actual sum of shared components. -/
def SmallShared (R : RationalCurve N Δ κ) (Δ' : Subgroup (ZMod N)ˣ) : Prop :=
  ∃ I : PicModel ↥(xHFunctionFieldBar N Δ), I.C = R.fibre.model ∧
    ∃ (s : AddMonoid.End (JH N Δ)) (S : Factor I.fourier s) (d : ℕ),
      s.range = Blocks.sharedPart I Δ' ∧ SmoothOfRelativeDimension d S.b ∧
      2 * d < genusFF Qbar (B Δ) - 1

end Paper60.Forget
