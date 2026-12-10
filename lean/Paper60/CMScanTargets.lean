import Paper60.AutomorphismLiftingWork.OrbifoldLift
import Paper60.SectionSixClassNumbers.IntegerTail
import Paper60.SectionSixClassNumbers.SquarefreeSlice
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

/-! Mathematical specifications for the parallel Paper 60 CM scan queue.
The loops use unbounded integers. The local factors use exact real arithmetic. -/
namespace Paper60.CMScanSpec

open TauCeti
open scoped UpperHalfPlane

/-- Triples visited by the bounded C loops, before the discriminant bucket is chosen. -/
def emitted (H : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) ((H / 3).sqrt : ℤ)).biUnion fun a =>
    (Finset.Icc (1 - a) a).biUnion fun b =>
      ((Finset.Icc a (((H : ℤ) + b*b) / (4*a))).filter
        (fun c => (a ≠ c ∨ 0 ≤ b) ∧ 3 ≤ 4*a*c-b*b)).image (fun c => (a,b,c))

def bucket (H D : ℕ) :=
  (emitted H).filter fun t => 4*t.1*t.2.2-t.2.1*t.2.1 = (D : ℤ)

def classBound (D : ℕ) : ℕ :=
  if D ≤ 10^7 then (bucket (10^7) D).card
  else (((D-1).sqrt+1) * (7*(D.log2+1)+20)) / 30 + 1

inductive Splitting | split | inert | ram deriving DecidableEq

def rho (p i : ℕ) (t : Splitting) : ℕ :=
  match i, t with
  | 0, _ => 1
  | k+1, .split => p^k*(p-1)
  | k+1, .inert => p^k*(p+1)
  | k+1, .ram => p^(k+1)

def multiplicity (j : ℕ) (t : Splitting) : ℕ :=
  match j, t with
  | 0, _ => 1
  | _+1, .split => 2
  | 1, .ram => 1
  | _, _ => 0

def localSum (p e δ : ℕ) (t : Splitting) (s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (e/2+1), ∑ j ∈ Finset.range (e+1),
    if δ+2*i+j ≤ e ∧ s ≤ i+j then rho p i t * multiplicity j t * (e-δ-2*i-j+1) else 0

def unram (p e s : ℕ) : ℕ :=
  max (localSum p e 0 .split s) (localSum p e 0 .inert s)

noncomputable section

def oddTerm (p e a : ℕ) (quad : Bool) : ℝ :=
  unram p e a + Real.sqrt p * localSum p e 1 .ram (if quad then 0 else max a 1)

def oddTypes (p e : ℕ) : List (ℕ × Bool) :=
  [(0,false)] ++ (if 0 < e then [(1,true)] else []) ++
    (if 3 < p ∧ 0 < e then [(1,false)] else []) ++
    ((List.range (e-1)).map fun i => (i+2,false))

def twoTypes (e : ℕ) : List (ℕ × ℕ) :=
  [(0,0)] ++ (if 2 ≤ e then [(1,0)] else []) ++
    ((List.range (e-2)).flatMap fun i => [(0,i+1),(1,i+1)])

def condTwo (u k : ℕ) := if k = 0 then 2*u else k+2

def twistEight (u k sign : ℕ) :=
  if k = 0 then 3 else if k = 1 then 2*((u+sign)%2) else k+2

def twoTerm (e u k : ℕ) : ℝ :=
  (unram 2 e (condTwo u k) : ℝ) +
    (if 2 ≤ e then 2 * (localSum 2 e 2 .ram (condTwo ((u+1)%2) k) : ℝ) else 0) +
    (if 3 ≤ e then Real.sqrt 8 *
      max (localSum 2 e 3 .ram (twistEight u k 0)) (localSum 2 e 3 .ram (twistEight u k 1)) else 0)

def lam (p e : ℕ) : ℝ :=
  if p = 2 then ((twoTypes e).map fun t => twoTerm e t.1 t.2).foldr max 0
  else ((oddTypes p e).map fun t => oddTerm p e t.1 t.2).foldr max 0

def kappa (p e : ℕ) : ℝ := lam p e / ((p^e + p^(e-1) : ℕ) : ℝ)
def theta (p e : ℕ) : ℝ := kappa p e * (1 + e * Real.log p / 2)
def ratioBound (q e : ℕ) : ℝ :=
  (11/10 : ℝ) * e * ((e:ℝ)^2 + 4*e + 1) * (q:ℝ)^(-((e:ℝ)-1)/2)

namespace Goal
universe u

abbrev MarkedIff : Prop :=
  ∀ (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ), (-1 : (ZMod N)ˣ) ∈ Δ →
    ∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u ↔
      (∀ P : Analytic.Curve (gammaDelta N Δ), (∃ c, u P = .ofCusp c) ↔ (∃ c, P = .ofCusp c)) ∧
      (∀ z w : ℍ, u (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' w) →
        Nat.card (MulAction.stabilizer (Analytic.projectiveGroup (gammaDelta N Δ)) z) =
        Nat.card (MulAction.stabilizer (Analytic.projectiveGroup (gammaDelta N Δ)) w))

abbrev ReducedLoop : Prop := ∀ H D : ℕ, 3 ≤ D → D ≤ H → ∀ f : BinaryQuadraticForm ℤ,
  (f.a,f.b,f.c) ∈ bucket H D ↔ f ∈ reducedForms D

abbrev Primitive : Prop := ∀ D : ℕ, Int.IsFundamentalDiscr (-(D:ℤ)) →
  primitiveReducedForms D = reducedForms D

abbrev ExactClass : Prop := ∀ (K : Type u) [Field K] [NumberField K],
  Module.finrank ℚ K = 2 → ∀ H D : ℕ, 3 ≤ D → D ≤ H →
  NumberField.discr K = -(D:ℤ) → (bucket H D).card = NumberField.classNumber K

abbrev WholeClass : Prop := ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
  Module.finrank ℚ K = 2 → ∀ D : ℕ, 0 < D → NumberField.discr K = -(D:ℤ) →
  NumberField.classNumber K ≤ classBound D ∧ (D ≤ 10^7 → classBound D = NumberField.classNumber K)

abbrev LocalMonotone : Prop := ∀ p e δ s t : ℕ, s ≤ t → ∀ τ,
  localSum p e δ τ t ≤ localSum p e δ τ s
abbrev SplitDominates : Prop := ∀ p e s : ℕ, p.Prime →
  localSum p e 0 .inert s ≤ localSum p e 0 .split s
abbrev OddOne : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → lam p 1 = max 4 (2+Real.sqrt p)
abbrev OddTwo : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → lam p 2 = p+5+3*Real.sqrt p
abbrev DyadicValues : Prop := lam 2 1 = 4 ∧ lam 2 2 = 10 ∧ lam 2 3 = 20 ∧
  lam 2 4 = 36 ∧ lam 2 5 = 66 ∧ lam 2 6 = 118

abbrev OddKappa : Prop := ∀ q e : ℕ, q.Prime → q ≠ 2 → 1 ≤ e →
  kappa q e ≤ (((e:ℝ)+1)^2+2*e)/(1-1/(q:ℝ)) * (q:ℝ)^(-(e:ℝ)/2)
abbrev DyadicKappa : Prop := ∀ e : ℕ, 1 ≤ e →
  kappa 2 e ≤ 2*(((e:ℝ)+1)^2+4*e) * (2:ℝ)^(-(e:ℝ)/2)
abbrev FirstTheta : Prop := ∀ q : ℕ, q.Prime → 11 ≤ q → theta q 1 < 1
abbrev RatioEstimate : Prop := ∀ q e : ℕ, q.Prime → 11 ≤ q → 2 ≤ e →
  theta q e ≤ ratioBound q e * theta q 1
abbrev RatioTail : Prop := ∀ q e : ℕ, 11 ≤ q → 2 ≤ e → (2000 ≤ q ∨ 26 ≤ e) →
  ratioBound q e < 1
abbrev FiniteTheta : Prop := ∀ q e : ℕ, q.Prime → 11 ≤ q → q < 2000 → 2 ≤ e → e ≤ 25 →
  theta q e ≤ theta q 1
abbrev Lemma67 : Prop := ∀ q e : ℕ, q.Prime → 11 ≤ q → 1 ≤ e →
  theta q e < 1 ∧ theta q e ≤ theta q 1

end Goal
end
end Paper60.CMScanSpec
