import Mathlib

/-! # Finite checks for the seven genus-two sextics (packet `sextics.tsv`)

For `N ∈ {22, 23, 26, 28, 29, 31, 50}` the packet gives a sextic `F` (coefficients in ascending
order, from the canonical parameter of `X₀(N)`), a prime `p`, six residues and a count. This file
checks by kernel evaluation:

* `roots_N`: the six residues are distinct roots of `F` modulo `p`, and the leading coefficient
  is a unit modulo `p`, so `F mod p` is squarefree with these roots (`F mod p` has degree six);
* `stab_N`: the number of ordered triples `t` of roots such that the cross ratios of the other
  three roots with respect to `t` agree (as multisets) with those for the first three roots. This
  is the number of Möbius transformations over `𝔽_p` permuting the six roots: such a map is
  determined by the images of three points, and preserves cross ratios.

The counts are 2, 1, 2, 6, 1, 1, 2. These are statements modulo `p` only. Neither the
identification of `F` with an equation of `X₀(N)` nor the transfer of the stabilizer bound to
characteristic zero is proved here. -/

namespace Paper60.OpusFour.Sextics

/-- The cross ratio `(z − a)(b − c) / ((z − c)(b − a))`. -/
def cross {p : ℕ} (a b c z : ZMod p) : ZMod p := (z - a) * (b - c) * ((z - c) * (b - a))⁻¹

/-- The cross ratios of the roots outside `t` with respect to `t`. -/
def key {p : ℕ} (R : List (ZMod p)) (t : ZMod p × ZMod p × ZMod p) : List (ZMod p) :=
  (R.filter fun z ↦ z ≠ t.1 ∧ z ≠ t.2.1 ∧ z ≠ t.2.2).map (cross t.1 t.2.1 t.2.2)

/-- Ordered triples of distinct elements of `R`. -/
def triples {p : ℕ} (R : List (ZMod p)) : List (ZMod p × ZMod p × ZMod p) :=
  (R.product (R.product R)).filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- The number of ordered triples whose cross ratios match those of the first three roots. -/
def stabCount {p : ℕ} (R : List (ZMod p)) : ℕ :=
  match R with
  | a :: b :: c :: _ => (triples R).countP fun t ↦ decide ((key R t).Perm (key R (a, b, c)))
  | _ => 0

/-- Evaluation of an integer polynomial given by its ascending coefficients. -/
def evalAsc {p : ℕ} (F : List ℤ) (x : ZMod p) : ZMod p :=
  F.foldr (fun c acc ↦ (c : ZMod p) + x * acc) 0

theorem roots_22 : ([10, 14, 28, 29, 42, 43] : List (ZMod 47)).Nodup ∧
    (∀ r ∈ ([10, 14, 28, 29, 42, 43] : List (ZMod 47)), evalAsc [1, 0, -4, 20, -40, 48, -32] r = 0) ∧
    ((-32 : ℤ) : ZMod 47) ≠ 0 := by decide +kernel

theorem stab_22 : stabCount ([10, 14, 28, 29, 42, 43] : List (ZMod 47)) = 2 := by decide +kernel

theorem roots_23 : ([2, 7, 9, 15, 34, 44] : List (ZMod 59)).Nodup ∧
    (∀ r ∈ ([2, 7, 9, 15, 34, 44] : List (ZMod 59)), evalAsc [1, -8, 2, 2, -11, 10, -7] r = 0) ∧
    ((-7 : ℤ) : ZMod 59) ≠ 0 := by decide +kernel

theorem stab_23 : stabCount ([2, 7, 9, 15, 34, 44] : List (ZMod 59)) = 1 := by decide +kernel

theorem roots_26 : ([4, 16, 27, 41, 47, 87] : List (ZMod 107)).Nodup ∧
    (∀ r ∈ ([4, 16, 27, 41, 47, 87] : List (ZMod 107)), evalAsc [1, -8, 8, -18, 8, -8, 1] r = 0) ∧
    ((1 : ℤ) : ZMod 107) ≠ 0 := by decide +kernel

theorem stab_26 : stabCount ([4, 16, 27, 41, 47, 87] : List (ZMod 107)) = 2 := by decide +kernel

theorem roots_28 : ([5, 6, 7, 16, 17, 18] : List (ZMod 23)).Nodup ∧
    (∀ r ∈ ([5, 6, 7, 16, 17, 18] : List (ZMod 23)), evalAsc [1, 0, 10, 0, 25, 0, 28] r = 0) ∧
    ((28 : ℤ) : ZMod 23) ≠ 0 := by decide +kernel

theorem stab_28 : stabCount ([5, 6, 7, 16, 17, 18] : List (ZMod 23)) = 6 := by decide +kernel

theorem roots_29 : ([4, 47, 48, 66, 112, 169] : List (ZMod 173)).Nodup ∧
    (∀ r ∈ ([4, 47, 48, 66, 112, 169] : List (ZMod 173)), evalAsc [1, -4, -12, 2, 8, 8, -7] r = 0) ∧
    ((-7 : ℤ) : ZMod 173) ≠ 0 := by decide +kernel

theorem stab_29 : stabCount ([4, 47, 48, 66, 112, 169] : List (ZMod 173)) = 1 := by decide +kernel

theorem roots_31 : ([8, 14, 25, 30, 35, 40] : List (ZMod 47)).Nodup ∧
    (∀ r ∈ ([8, 14, 25, 30, 35, 40] : List (ZMod 47)), evalAsc [1, -8, 6, 18, -11, -14, -3] r = 0) ∧
    ((-3 : ℤ) : ZMod 47) ≠ 0 := by decide +kernel

theorem stab_31 : stabCount ([8, 14, 25, 30, 35, 40] : List (ZMod 47)) = 1 := by decide +kernel

theorem roots_50 : ([7, 9, 17, 46, 49, 53] : List (ZMod 59)).Nodup ∧
    (∀ r ∈ ([7, 9, 17, 46, 49, 53] : List (ZMod 59)), evalAsc [1, -4, 0, -10, 0, -4, 1] r = 0) ∧
    ((1 : ℤ) : ZMod 59) ≠ 0 := by decide +kernel

theorem stab_50 : stabCount ([7, 9, 17, 46, 49, 53] : List (ZMod 59)) = 2 := by decide +kernel

end Paper60.OpusFour.Sextics

#print axioms Paper60.OpusFour.Sextics.roots_22
#print axioms Paper60.OpusFour.Sextics.stab_22
#print axioms Paper60.OpusFour.Sextics.stab_28
#print axioms Paper60.OpusFour.Sextics.stab_50
#print axioms Paper60.OpusFour.Sextics.roots_29
#print axioms Paper60.OpusFour.Sextics.stab_29
