import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-! # The Dirichlet characters for the −1 eigenspace at level 40

The forms spanning the −1 eigenspace of δ = ⟨9⟩ on S₂(Γ_Δ(40)) are products of two weight-one
Eisenstein series. They use four primitive characters, defined over GaussianInt and pushed to ℂ:
* `kappa40` = (−40/·), odd, conductor 40;
* `kappa8` = (8/·), even, conductor 8 (Mathlib's `ZMod.χ₈`);
* `psi5` with ψ₅(2) = i, and its conjugate `psi5bar`, odd, conductor 5.

The nebentypus κ₄₀ψ₅κ₈ is trivial on Δ = {1, 19, 21, 39} and takes the value −1 at 9. -/

namespace Paper60.Row40Hecke.Minus


/-- The quartic character modulo 5 with ψ₅(2) = i. -/
def psi5Z : MulChar (ZMod 5) GaussianInt where
  toFun a :=
    match a with
    | 0 => 0
    | 1 => 1
    | 2 => ⟨0, 1⟩
    | 3 => ⟨0, -1⟩
    | 4 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- The conjugate quartic character modulo 5, with value −i at 2. -/
def psi5barZ : MulChar (ZMod 5) GaussianInt where
  toFun a :=
    match a with
    | 0 => 0
    | 1 => 1
    | 2 => ⟨0, -1⟩
    | 3 => ⟨0, 1⟩
    | 4 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- The Kronecker symbol (−40/·) as a character modulo 40. -/
def kappa40Z : MulChar (ZMod 40) ℤ where
  toFun a := (![0, 1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0,
    0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, -1] : Fin 40 → ℤ) a
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by
    intro a ha
    have hc : ¬ Nat.Coprime a.val 40 := fun h ↦
      ha (by simpa using (ZMod.isUnit_iff_coprime a.val 40).mpr h)
    have key : ∀ b : Fin 40, ¬ Nat.Coprime b.val 40 →
        (![0, 1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0,
          0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, -1] : Fin 40 → ℤ) b = 0 := by decide
    exact key a hc

private abbrev cZ : ℤ →+* GaussianInt := Int.castRingHom GaussianInt

/-- (−40/·) over ℂ. -/
noncomputable def kappa40 : DirichletCharacter ℂ 40 :=
  (kappa40Z.ringHomComp cZ).ringHomComp GaussianInt.toComplex

/-- (8/·) over ℂ. -/
noncomputable def kappa8 : DirichletCharacter ℂ 8 :=
  (ZMod.χ₈.ringHomComp cZ).ringHomComp GaussianInt.toComplex

/-- ψ₅ over ℂ. -/
noncomputable def psi5 : DirichletCharacter ℂ 5 := psi5Z.ringHomComp GaussianInt.toComplex

/-- ψ̄₅ over ℂ. -/
noncomputable def psi5bar : DirichletCharacter ℂ 5 := psi5barZ.ringHomComp GaussianInt.toComplex

theorem kappa40_apply (a : ZMod 40) : kappa40 a = GaussianInt.toComplex (kappa40Z a : GaussianInt) := rfl
theorem kappa8_apply (a : ZMod 8) : kappa8 a = GaussianInt.toComplex (ZMod.χ₈ a : GaussianInt) := rfl
theorem psi5_apply (a : ZMod 5) : psi5 a = GaussianInt.toComplex (psi5Z a) := rfl
theorem psi5bar_apply (a : ZMod 5) : psi5bar a = GaussianInt.toComplex (psi5barZ a) := rfl

/-! ### Primitivity -/

open DirichletCharacter

private theorem cZ_injective : Function.Injective cZ := Int.cast_injective

/-- A character is primitive if it factors through no proper divisor of its level. -/
theorem isPrimitive_of_forall_not_factorsThrough {R : Type*} [CommMonoidWithZero R] {n : ℕ}
    [NeZero n] (χ : DirichletCharacter R n)
    (h : ∀ d ∈ n.properDivisors, ¬ χ.FactorsThrough d) : χ.IsPrimitive := by
  rw [isPrimitive_def]
  by_contra hne
  exact h _ (Nat.mem_properDivisors.mpr ⟨χ.conductor_dvd_level,
    lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) χ.conductor_dvd_level) hne⟩)
    χ.factorsThrough_conductor

/-- To exclude factoring through `d`, exhibit a unit ≡ 1 mod `d` with nontrivial value. -/
theorem not_factorsThrough_of_unit {R : Type*} [CommMonoidWithZero R] {n d : ℕ} [NeZero n]
    (χ : DirichletCharacter R n) (hd : d ∣ n) (u : (ZMod n)ˣ)
    (hu : ZMod.unitsMap hd u = 1) (hχ : χ u ≠ 1) : ¬ χ.FactorsThrough d := by
  rw [factorsThrough_iff_ker_unitsMap hd]
  intro hker
  have h := hker (show u ∈ (ZMod.unitsMap hd).ker from hu)
  rw [MonoidHom.mem_ker] at h
  apply hχ
  have h' := congrArg Units.val h
  simpa using h'

theorem kappa40Z_isPrimitive : IsPrimitive (kappa40Z : DirichletCharacter ℤ 40) := by
  apply isPrimitive_of_forall_not_factorsThrough
  have h20 : ¬ FactorsThrough (kappa40Z : DirichletCharacter ℤ 40) 20 :=
    not_factorsThrough_of_unit _ (by decide) (ZMod.unitOfCoprime 21 (by decide))
      (Units.ext (by decide)) (by decide)
  have h8 : ¬ FactorsThrough (kappa40Z : DirichletCharacter ℤ 40) 8 :=
    not_factorsThrough_of_unit _ (by decide) (ZMod.unitOfCoprime 17 (by decide))
      (Units.ext (by decide)) (by decide)
  intro d hd hf
  have hd' : d ∣ 20 ∨ d ∣ 8 := by
    have : d ∈ ({1, 2, 4, 5, 8, 10, 20} : Finset ℕ) := by
      have key : ∀ x ∈ Nat.properDivisors 40, x ∈ ({1, 2, 4, 5, 8, 10, 20} : Finset ℕ) := by
        decide
      exact key d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hd' with h | h
  · exact h20 (FactorsThrough.mono _ hf h (by decide))
  · exact h8 (FactorsThrough.mono _ hf h (by decide))

theorem chi8_isPrimitive : IsPrimitive (ZMod.χ₈ : DirichletCharacter ℤ 8) := by
  apply isPrimitive_of_forall_not_factorsThrough
  have h4 : ¬ FactorsThrough (ZMod.χ₈ : DirichletCharacter ℤ 8) 4 :=
    not_factorsThrough_of_unit _ (by decide) (ZMod.unitOfCoprime 5 (by decide))
      (Units.ext (by decide)) (by decide)
  intro d hd hf
  have hd' : d ∣ 4 := by
    have : d ∈ ({1, 2, 4} : Finset ℕ) := by
      have key : ∀ x ∈ Nat.properDivisors 8, x ∈ ({1, 2, 4} : Finset ℕ) := by decide
      exact key d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> decide
  exact h4 (FactorsThrough.mono _ hf hd' (by decide))

theorem kappa40_isPrimitive : kappa40.IsPrimitive := by
  rw [kappa40, isPrimitive_ringHomComp_iff _ _ GaussianInt.toComplex_injective,
    isPrimitive_ringHomComp_iff _ _ cZ_injective]
  exact kappa40Z_isPrimitive

theorem kappa8_isPrimitive : kappa8.IsPrimitive := by
  rw [kappa8, isPrimitive_ringHomComp_iff _ _ GaussianInt.toComplex_injective,
    isPrimitive_ringHomComp_iff _ _ cZ_injective]
  exact chi8_isPrimitive

theorem psi5_isPrimitive : psi5.IsPrimitive := by
  rw [psi5, isPrimitive_ringHomComp_iff _ _ GaussianInt.toComplex_injective]
  refine isPrimitive_of_ne_one_of_prime Nat.prime_five fun h ↦ ?_
  have h2 := congrArg (fun χ : DirichletCharacter GaussianInt 5 ↦ χ (2 : ZMod 5)) h
  simp only [MulChar.one_apply (show IsUnit (2 : ZMod 5) by decide)] at h2
  exact absurd h2 (by decide)

theorem psi5bar_isPrimitive : psi5bar.IsPrimitive := by
  rw [psi5bar, isPrimitive_ringHomComp_iff _ _ GaussianInt.toComplex_injective]
  refine isPrimitive_of_ne_one_of_prime Nat.prime_five fun h ↦ ?_
  have h2 := congrArg (fun χ : DirichletCharacter GaussianInt 5 ↦ χ (2 : ZMod 5)) h
  simp only [MulChar.one_apply (show IsUnit (2 : ZMod 5) by decide)] at h2
  exact absurd h2 (by decide)

end Paper60.Row40Hecke.Minus
