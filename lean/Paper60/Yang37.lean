import Mathlib

/-! # The finite Yang lattice calculation for the level-37 cusp difference

For Remark 9.3 we check the integer presentation in the coordinates
of OggCES.J1.Cuspidal.fullYangOrders_entry at N = 37. The analytic proof in
Yang37Exact uses two eta products and Riemann–Roch. It proves the comparison
for every multiple of the relevant Fourier divisor without a general presentation.
See notes/2026-12-13-ogg-reuse.md for the source formulas.

Column j corresponds to g = j+1. Row zero is the label (1,0). The remaining
rows have (d,x) = (37,2), ..., (37,18). The redundant label (37,1) has been
deleted, exactly as in GammaOneFullYangDivisorCoordinates.lean. -/

namespace Paper60.Yang37
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev I := Fin 18
abbrev V := I → ℤ

def denominator (i : I) : ℤ := if i = 0 then 1 else 37
def numerator (i : I) : ℤ := if i = 0 then 0 else i.val + 1
def g (j : I) : ℤ := j.val + 1

def B (i j : I) : ℤ :=
  let d := denominator i
  let r := g j * numerator i % d
  6 * r^2 - 6 * r * d + d^2

def admissible (m : V) : Prop :=
  12 ∣ ∑ j, m j ∧ (37 : ℤ) ∣ ∑ j, (g j)^2 * m j

def relation (v : V) : Prop := ∃ m : V, admissible m ∧
  ∀ i, ∑ j, B i j * m j = 12 * denominator i * v i

def principal : AddSubgroup V where
  carrier := {v | relation v}
  zero_mem' := by
    refine ⟨0, ⟨?_,?_⟩, ?_⟩ <;> simp
  add_mem' := by
    rintro u v ⟨m,⟨h,h'⟩,hm⟩ ⟨n,⟨k,k'⟩,hn⟩
    refine ⟨m+n, ⟨?_,?_⟩, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact dvd_add h k
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact dvd_add h' k'
    · intro i
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hm, hn]
  neg_mem' := by
    rintro u ⟨m,⟨h,h'⟩,hm⟩
    refine ⟨-m, ⟨?_,?_⟩, ?_⟩
    · simpa only [Pi.neg_apply, Finset.sum_neg_distrib, dvd_neg]
    · simpa only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, dvd_neg]
    · intro i
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hm]

/-- Three orbits under ±8 on the nonzero residues modulo 37 up to sign. -/
def orbit (a x : ℤ) : Bool :=
  (List.range 6).any fun r =>
    let y := (a * 8^r) % 37
    decide (x = y ∨ x = 37 - y)

theorem orbit_partition : ∀ i : I,
    ((orbit 1 (g i)).toNat + (orbit 2 (g i)).toNat + (orbit 4 (g i)).toNat = 1) := by
  decide +kernel

theorem orbit_sizes : ∀ a ∈ ([1,2,4] : List ℤ),
    ((Finset.univ : Finset I).filter fun i => orbit a (g i)).card = 6 := by
  decide +kernel

/-- Two elliptic candidates in Γ₀(37). Their lower right entries are
8³ and 8⁴ modulo 37. The quotient of those powers generates the group. -/
theorem inertia_candidates :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![6,-1;37,-6]
    let B₃ : Matrix (Fin 2) (Fin 2) ℤ := !![10,-3;37,-11]
    A.det = 1 ∧ B₃.det = 1 ∧ A ^ 2 = -1 ∧ B₃ ^ 3 = 1 ∧
    (A 1 1 : ZMod 37) = 8^3 ∧ (B₃ 1 1 : ZMod 37) = 8^4 ∧
    (8 : ZMod 37)^6 = -1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [Matrix.det_fin_two]
  · norm_num [Matrix.det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals decide +kernel

/-- false uses the coset of 2, true the coset of 4. -/
def difference (s : Bool) (i : I) : ℤ :=
  (if orbit (if s then 4 else 2) (numerator i) then 1 else 0) -
  (if orbit 1 (numerator i) then 1 else 0)

def exponents (s : Bool) (j : I) : ℤ :=
  if orbit 1 (g j) then (if s then 1 else -4)
  else if orbit 2 (g j) then (if s then 4 else 5)
  else (if s then -5 else -1)

/-- Odd representative of 8^r modulo 37. -/
def oddLift (r : Fin 12) : ℤ :=
  let u := (8 : ℤ) ^ r.val % 37
  if u % 2 = 0 then u + 37 else u

def fold (r : Fin 12) (j : I) : ℤ :=
  let x := oddLift r * g j % 37
  min x (37 - x)

/-- One-based signed representative, converted back to a column index.
The equality in 'unit_signs' checks the conversion. -/
def translate (r : Fin 12) (j : I) : I :=
  ⟨(fold r j - 1).toNat % 18, Nat.mod_lt _ (by decide)⟩

def signExponent (m : V) (r : Fin 12) : ℤ :=
  ∑ j, m j * (oddLift r * g j / 37)

/-- The finite hypotheses of the sign formula in Ogg/CES, sec2_cor.tex.
The formula for the action on the actual functions is a separate step. -/
theorem unit_signs :
    (∀ r : Fin 12, oddLift r % 37 = 8 ^ r.val % 37 ∧
      (oddLift r).toNat.Coprime 74 ∧
      ∀ j : I, g (translate r j) = fold r j) ∧
    ∀ s : Bool, ∀ r : Fin 12,
      (∀ j : I, exponents s (translate r j) = exponents s j) ∧
      (2 : ℤ) ∣ signExponent (exponents s) r := by
  decide +kernel

/-- Sign exponents for the generator 8 with odd lift 45. -/
theorem generator_signs :
    signExponent (exponents false) 1 = 122 ∧
    signExponent (exponents true) 1 = 106 := by
  decide +kernel

theorem upper (s : Bool) : (21 : ℕ) • difference s ∈ principal := by
  refine ⟨exponents s, ?_, ?_⟩
  · unfold admissible
    cases s <;> decide +kernel
  · simp only [Pi.smul_apply, nsmul_eq_mul]
    cases s <;> decide +kernel

/-- A dual certificate for the lower bound. Dotting the rows with this
vector isolates the first exponent. -/
def w : V := ![-4535320844456727, -6024897524329, -3600704796350,
  -7171421536430, -4053713943584, -9901448741394, -7267744897760,
  -11534139389199, -11565567471505, -15574890233175, -12794240115615,
  -18938884208515, -16824847586579, -19080750941259, -20739396220849,
  -21828559823110, -20362771162354, -22323384912434]

theorem dual_columns : ∀ j : I, ∑ i, w i * B i j =
    if j = 0 then 71269408893736620 else 0 := by decide +kernel

theorem dual_targets : ∀ s : Bool, ∑ i, w i * (12 * denominator i * difference s i) =
    if s then 3393781375892220 else -13575125503568880 := by decide +kernel

theorem lower (s : Bool) (k : ℕ) (h : k • difference s ∈ principal) : 21 ∣ k := by
  obtain ⟨m,_,hm⟩ := h
  have he : 71269408893736620 * m 0 =
      (if s then 3393781375892220 else -13575125503568880) * (k : ℤ) := by
    calc
      _ = ∑ j, (∑ i, w i * B i j) * m j := by simp [dual_columns, ite_mul]
      _ = ∑ i, w i * (∑ j, B i j * m j) := by
        simp only [Finset.sum_mul, Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
      _ = (∑ i, w i * (12 * denominator i * difference s i)) * (k : ℤ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [hm, Pi.smul_apply, nsmul_eq_mul]
        ring
      _ = _ := by rw [dual_targets]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at he <;> omega

/-- Exact order in the integral cokernel, for both nonidentity cosets. -/
theorem order_in_Yang_quotient (s : Bool) :
    addOrderOf (QuotientAddGroup.mk' principal (difference s)) = 21 := by
  have hn (k : ℕ) : k • (QuotientAddGroup.mk' principal (difference s)) = 0 ↔
      k • difference s ∈ principal := by
    rw [← map_nsmul]
    exact QuotientAddGroup.eq_zero_iff _
  exact Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((hn 21).mpr (upper s)))
    (lower s _ ((hn _).mp (addOrderOf_nsmul_eq_zero _)))

/-- The order-seven claim is ruled out by the pullback calculation alone.
The geometric identification of the pullback is an input to this lemma. -/
theorem no_seven_of_image {A : Type*} [AddCommGroup A] (f : A →+ V ⧸ principal)
    (x : A) (s : Bool) (hx : f x = QuotientAddGroup.mk' principal (difference s)) :
    (7 : ℕ) • x ≠ 0 := by
  intro h
  have he : (7 : ℕ) • f x = 0 := by rw [← map_nsmul, h, map_zero]
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
  rw [hx,order_in_Yang_quotient] at hd
  exact absurd hd (by decide)

/-- A descended modular unit with the stated divisor suffices in place of
injectivity. Only the two indicated classes have to be compared. -/
theorem order_of_image_of_upper {A : Type*} [AddCommGroup A] (f : A →+ V ⧸ principal)
    (x : A) (s : Bool) (hx : f x = QuotientAddGroup.mk' principal (difference s))
    (hu : (21 : ℕ) • x = 0) : addOrderOf x = 21 := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hu) ?_
  have h : addOrderOf (f x) = 21 := by rw [hx, order_in_Yang_quotient]
  rw [← h]
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

/-- The alternative using injectivity. -/
theorem order_of_injective_image {A : Type*} [AddCommGroup A] (f : A →+ V ⧸ principal)
    (hf : Function.Injective f) (x : A) (s : Bool)
    (hx : f x = QuotientAddGroup.mk' principal (difference s)) : addOrderOf x = 21 := by
  have h : addOrderOf (f x) = 21 := by rw [hx,order_in_Yang_quotient]
  refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hf ?_)) ?_
  · rw [map_nsmul, map_zero, ← h, addOrderOf_nsmul_eq_zero]
  · rw [← h]
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

end Paper60.Yang37
