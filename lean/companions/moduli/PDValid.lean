import Paper60.IndependentWork.GenusEnumeration.Result
import Mathlib.Data.Nat.Bitwise

/-! A multiplication certificate for signed subgroup masks. Edges in the
certificate record a product of an already reached residue with one
of the listed generators. -/

set_option autoImplicit false

namespace Paper60.OggPort.Scan.Exact

open Paper60.IndependentWork.GenusEnumeration

/-- Check the edges of a generation certificate. An edge packed as
`parent * n + g` adds `parent * g % n` to the reached mask. -/
private def reach (n : ℕ) (gens : List ℕ) : List ℕ → ℕ → Option ℕ
  | [], reached => some reached
  | edge :: rest, reached =>
      let parent := edge / n
      let g := edge % n
      if reached.testBit parent && gens.contains g then
        reach n gens rest (reached ||| (1 <<< (parent * g % n)))
      else
        none

/-- Validate a signed subgroup mask using a list of generators and a sequence
of generation edges. Closure needs to be checked only against the generators. -/
def validFast (n m : ℕ) (gens order : List ℕ) : Bool :=
  let residues := bitsL n m
  decide (m < 2 ^ n) && m.testBit (1 % n) && m.testBit (n - 1) &&
    residues.all (fun a => Nat.gcd a n == 1) &&
    gens.all (fun g => residues.all (fun a => m.testBit (a * g % n))) &&
    reach n gens order (1 <<< (1 % n)) == some m

private def Stable (n m x : ℕ) : Prop :=
  ∀ a ∈ bitsL n m, m.testBit (a * x % n) = true

private theorem mem_bitsL_iff {n m a : ℕ} : a ∈ bitsL n m ↔ a < n ∧ m.testBit a = true := by
  simp [bitsL]

private theorem stable_mul {n m x y : ℕ} [NeZero n]
    (hx : Stable n m x) (hy : Stable n m y) : Stable n m (x * y % n) := by
  intro a ha
  have hax : a * x % n ∈ bitsL n m :=
    mem_bitsL_iff.mpr ⟨Nat.mod_lt _ (NeZero.pos n), hx a ha⟩
  have h := hy _ hax
  rwa [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod] at h

private theorem stable_one (n m : ℕ) : Stable n m (1 % n) := by
  intro a ha
  obtain ⟨han, ham⟩ := mem_bitsL_iff.mp ha
  simpa only [Nat.mul_mod_mod, mul_one, Nat.mod_eq_of_lt han] using ham

private theorem testBit_singleton (x y : ℕ) :
    (1 <<< x).testBit y = true ↔ y = x := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]

private theorem reach_stable {n m : ℕ} [NeZero n] {gens : List ℕ}
    (hgens : ∀ g ∈ gens, Stable n m g) (order : List ℕ) {start stop : ℕ}
    (hstart : ∀ x, start.testBit x = true → Stable n m x)
    (hreach : reach n gens order start = some stop) :
    ∀ x, stop.testBit x = true → Stable n m x := by
  induction order generalizing start with
  | nil =>
      cases Option.some.inj hreach
      exact hstart
  | cons edge rest ih =>
      simp only [reach] at hreach
      split at hreach
      next h =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hp, hg⟩ := h
        have hprod := stable_mul (hstart _ hp) (hgens _ (List.contains_iff_mem.mp hg))
        apply ih _ hreach
        intro x hx
        rw [Nat.testBit_lor, Bool.or_eq_true] at hx
        rcases hx with hx | hx
        · exact hstart x hx
        · rw [testBit_singleton] at hx
          exact hx ▸ hprod
      next h => contradiction

/-- A successful generation certificate proves the original validity test. -/
theorem validFast_sound {n m : ℕ} [NeZero n] {gens order : List ℕ}
    (h : validFast n m gens order = true) : validB n m = true := by
  simp only [validFast, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hb, hone⟩, hneg⟩, hcop⟩, hgens⟩, hreach⟩ := h
  have hstable := reach_stable hgens order
    (fun x hx => (testBit_singleton _ _).mp hx ▸ stable_one n m) hreach
  simp only [validB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  exact ⟨⟨⟨hb, hone⟩, hneg⟩, fun a ha => ⟨hcop a ha, fun b hb =>
    hstable b (mem_bitsL_iff.mp hb).2 a ha⟩⟩

#print axioms validFast_sound

end Paper60.OggPort.Scan.Exact
