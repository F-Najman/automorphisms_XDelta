import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

/-! Signed monomial witnesses for bounds on bivariate integer polynomials. -/

namespace Paper60.Level63.QuotientPencil.Tower

open Polynomial
open scoped Polynomial

noncomputable section

abbrev SignedTerm := ℕ × ℕ × ℤ
abbrev BoundPolynomial := ℤ[X][X]

def termValue (t : SignedTerm) : BoundPolynomial :=
  C (C t.2.2 * X ^ t.1) * X ^ t.2.1

def termMass (t : SignedTerm) : ℕ := t.2.2.natAbs

structure Size where
  a : ℕ
  z : ℕ
  mass : ℕ
  deriving DecidableEq, Repr

/-- `none` records an exactly zero polynomial, including the zero entries of the matrices. -/
abbrev Shape := Option Size

def HasShape (p : BoundPolynomial) : Shape → Prop
  | none => p = 0
  | some s => ∃ ts : List SignedTerm, (ts.map termValue).sum = p ∧
      (∀ t ∈ ts, t.1 ≤ s.a ∧ t.2.1 ≤ s.z) ∧ (ts.map termMass).sum ≤ s.mass

def RawMonomialBounds (p : BoundPolynomial) : Prop := HasShape p (some ⟨75,42,10^150⟩)

namespace Shape

def plus : Shape → Shape → Shape
  | none, s | s, none => s
  | some x, some y => some ⟨max x.a y.a, max x.z y.z, x.mass + y.mass⟩

def times : Shape → Shape → Shape
  | some x, some y => some ⟨x.a + y.a, x.z + y.z, x.mass * y.mass⟩
  | _, _ => none

def within (s : Shape) (b : Size) : Bool :=
  match s with
  | none => true
  | some t => decide (t.a ≤ b.a ∧ t.z ≤ b.z ∧ t.mass ≤ b.mass)

end Shape

private def negTerm (t : SignedTerm) : SignedTerm := (t.1,t.2.1,-t.2.2)
private def mulTerm (t u : SignedTerm) : SignedTerm := (t.1+u.1,t.2.1+u.2.1,t.2.2*u.2.2)

private theorem termValue_neg (t) : termValue (negTerm t) = -termValue t := by
  simp [termValue, negTerm, neg_mul]
  ring

private theorem termValue_mul (t u) : termValue (mulTerm t u) = termValue t * termValue u := by
  simp [termValue, mulTerm, pow_add]
  ring

private theorem list_neg_sum {R : Type*} [AddCommGroup R] (f : SignedTerm → R) (ts : List SignedTerm) :
    (ts.map (fun t ↦ -f t)).sum = -(ts.map f).sum := by
  induction ts <;> simp [*, neg_add_rev, add_comm]

private theorem list_mul_sum {R : Type*} [Semiring R] (f : SignedTerm → R) (xs ys : List SignedTerm) :
    ((xs.flatMap fun t ↦ ys.map (fun u ↦ f t * f u))).sum = (xs.map f).sum * (ys.map f).sum := by
  have hh (t) : (ys.map (fun u ↦ f t * f u)).sum = f t * (ys.map f).sum := by
    induction ys <;> simp [*, mul_add]
  induction xs <;> simp [*, add_mul]

theorem HasShape.add {p q : BoundPolynomial} {x y : Shape}
    (hp : HasShape p x) (hq : HasShape q y) : HasShape (p+q) (x.plus y) := by
  cases x with
  | none => change p = 0 at hp; simpa [hp, Shape.plus] using hq
  | some x =>
    cases y with
    | none => change q = 0 at hq; simpa [hq, Shape.plus] using hp
    | some y =>
      obtain ⟨xs, hx, dx, mx⟩ := hp
      obtain ⟨ys, hy, dy, my⟩ := hq
      refine ⟨xs ++ ys, by simp [hx,hy], ?_, by simpa using Nat.add_le_add mx my⟩
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact ⟨(dx t h).1.trans (le_max_left ..), (dx t h).2.trans (le_max_left ..)⟩
      · exact ⟨(dy t h).1.trans (le_max_right ..), (dy t h).2.trans (le_max_right ..)⟩

theorem HasShape.neg {p : BoundPolynomial} {x : Shape} (hp : HasShape p x) :
    HasShape (-p) x := by
  cases x with
  | none => change p = 0 at hp; simp [HasShape, hp]
  | some x =>
    obtain ⟨xs, hx, dx, mx⟩ := hp
    refine ⟨xs.map negTerm, ?_, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def, termValue_neg, list_neg_sum] using congrArg Neg.neg hx
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact dx u hu
    · have h (t) : termMass (negTerm t) = termMass t := Int.natAbs_neg _
      simpa [List.map_map, Function.comp_def, h] using mx

theorem HasShape.mul {p q : BoundPolynomial} {x y : Shape}
    (hp : HasShape p x) (hq : HasShape q y) : HasShape (p*q) (x.times y) := by
  cases x with
  | none => change p = 0 at hp; simp [HasShape, Shape.times,hp]
  | some x =>
    cases y with
    | none => change q = 0 at hq; simp [HasShape, Shape.times,hq]
    | some y =>
      obtain ⟨xs, hx, dx, mx⟩ := hp
      obtain ⟨ys, hy, dy, my⟩ := hq
      refine ⟨xs.flatMap (fun t ↦ ys.map (mulTerm t)), ?_, ?_, ?_⟩
      · simpa [List.map_flatMap, List.map_map, Function.comp_def, termValue_mul, list_mul_sum] using
          congrArg₂ (· * ·) hx hy
      · intro t ht
        obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        exact ⟨Nat.add_le_add (dx _ hu).1 (dy _ hv).1, Nat.add_le_add (dx _ hu).2 (dy _ hv).2⟩
      · have hv (t u) : termMass (mulTerm t u) = termMass t * termMass u := Int.natAbs_mul ..
        simpa [List.map_flatMap, List.map_map, Function.comp_def, hv, list_mul_sum] using
          Nat.mul_le_mul mx my

structure Enclosure where
  shape : Shape
  val : BoundPolynomial
  sound : HasShape val shape

namespace Enclosure

def term (a z : ℕ) (c : ℤ) : Enclosure where
  shape := if c = 0 then none else some ⟨a,z,c.natAbs⟩
  val := termValue (a,z,c)
  sound := by
    split_ifs with h
    · simp [HasShape, termValue, h]
    · exact ⟨[(a,z,c)], by simp, by simp, by simp [termMass]⟩

def add (x y : Enclosure) : Enclosure := ⟨x.shape.plus y.shape, x.val+y.val, x.sound.add y.sound⟩
def neg (x : Enclosure) : Enclosure := ⟨x.shape, -x.val, x.sound.neg⟩
def mul (x y : Enclosure) : Enclosure := ⟨x.shape.times y.shape, x.val*y.val, x.sound.mul y.sound⟩

theorem of_within (x : Enclosure) (b : Size) (h : x.shape.within b) :
    HasShape x.val (some b) := by
  rcases x with ⟨s,p,hp⟩
  cases s with
  | none => exact ⟨[], by simpa using hp.symm, by simp, by simp⟩
  | some s =>
    obtain ⟨l,hl,hd,hm⟩ := hp
    obtain ⟨ha,hz,hh⟩ : s.a ≤ b.a ∧ s.z ≤ b.z ∧ s.mass ≤ b.mass := of_decide_eq_true h
    exact ⟨l, hl, fun t ht ↦ ⟨(hd _ ht).1.trans ha, (hd _ ht).2.trans hz⟩, hm.trans hh⟩

end Enclosure
end
end Paper60.Level63.QuotientPencil.Tower
