import Mathlib

/-! # Exact arithmetic in `ℤ[e]`, `e⁵ + e⁴ − 12e³ − 21e² + e + 5 = 0`

`K = ℚ(e)` is the quintic subfield of `ℚ(ζ₃₁)` (discriminant `31⁴`). The five decomposable forms
in the annihilator of the quintic del Pezzo surface of `X_Δ(31)`, its ten lines and the fifteen
points where the lines meet are defined over `K` (`T1R9.KData`).

Elements of `ℤ[e]` are coefficient vectors `a : Fin 5 → ℤ` in the power basis `1, e, …, e⁴`
(`K5`); addition is that of `Fin 5 → ℤ`, and `kmul` is the multiplication modulo the minimal
polynomial. Identities in `ℤ[e]` are checked by the kernel.

`η` is a complex root of the minimal polynomial (any one: `K` is Galois) and `ev a = Σ aᵢ ηⁱ`
is additive and multiplicative (`ev_mul`). An element with an explicit multiple equal to a nonzero
integer has a nonzero image (`ev_ne_zero`). -/

namespace Paper60.OpusBases.T1R9

open Polynomial

/-- Elements of `ℤ[e]` in the power basis. -/
abbrev K5 := Fin 5 → ℤ

/-- Multiplication in `ℤ[e]`. -/
def kmul (a b : K5) : K5 :=
  ![a 0 * b 0 - 5 * a 4 * b 1 - 5 * a 3 * b 2 + 5 * a 4 * b 2 - 5 * a 2 * b 3 + 5 * a 3 * b 3 -
      65 * a 4 * b 3 - 5 * a 1 * b 4 + 5 * a 2 * b 4 - 65 * a 3 * b 4 + 20 * a 4 * b 4,
    a 1 * b 0 + a 0 * b 1 - a 4 * b 1 - a 3 * b 2 - 4 * a 4 * b 2 - a 2 * b 3 - 4 * a 3 * b 3 -
      8 * a 4 * b 3 - a 1 * b 4 - 4 * a 2 * b 4 - 8 * a 3 * b 4 - 61 * a 4 * b 4,
    a 2 * b 0 + a 1 * b 1 + 21 * a 4 * b 1 + a 0 * b 2 + 21 * a 3 * b 2 - 22 * a 4 * b 2 +
      21 * a 2 * b 3 - 22 * a 3 * b 3 + 269 * a 4 * b 3 + 21 * a 1 * b 4 - 22 * a 2 * b 4 +
      269 * a 3 * b 4 - 92 * a 4 * b 4,
    a 3 * b 0 + a 2 * b 1 + 12 * a 4 * b 1 + a 1 * b 2 + 12 * a 3 * b 2 + 9 * a 4 * b 2 +
      a 0 * b 3 + 12 * a 2 * b 3 + 9 * a 3 * b 3 + 134 * a 4 * b 3 + 12 * a 1 * b 4 +
      9 * a 2 * b 4 + 134 * a 3 * b 4 + 221 * a 4 * b 4,
    a 4 * b 0 + a 3 * b 1 - a 4 * b 1 + a 2 * b 2 - a 3 * b 2 + 13 * a 4 * b 2 + a 1 * b 3 -
      a 2 * b 3 + 13 * a 3 * b 3 - 4 * a 4 * b 3 + a 0 * b 4 - a 1 * b 4 + 13 * a 2 * b 4 -
      4 * a 3 * b 4 + 138 * a 4 * b 4]

/-- The integer `n` in `ℤ[e]`. -/
def kofInt (n : ℤ) : K5 := ![n, 0, 0, 0, 0]

/-! ### The complex root -/

theorem exists_eta : ∃ z : ℂ, z ^ 5 + z ^ 4 - 12 * z ^ 3 - 21 * z ^ 2 + z + 5 = 0 := by
  have hd : (X ^ 5 + X ^ 4 - C 12 * X ^ 3 - C 21 * X ^ 2 + X + C 5 : ℂ[X]).degree = 5 := by
    compute_degree!
  obtain ⟨z, hz⟩ := Complex.exists_root
    (f := X ^ 5 + X ^ 4 - C 12 * X ^ 3 - C 21 * X ^ 2 + X + C 5) (by rw [hd]; decide)
  refine ⟨z, ?_⟩
  simpa [IsRoot] using hz

/-- A complex root of `X⁵ + X⁴ − 12X³ − 21X² + X + 5`. -/
noncomputable def η : ℂ := Classical.choose exists_eta

theorem η_root : η ^ 5 + η ^ 4 - 12 * η ^ 3 - 21 * η ^ 2 + η + 5 = 0 :=
  Classical.choose_spec exists_eta

/-- The complex embedding `e ↦ η`, as an additive map. -/
noncomputable def evH : K5 →+ ℂ where
  toFun a := a 0 + a 1 * η + a 2 * η ^ 2 + a 3 * η ^ 3 + a 4 * η ^ 4
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply, Int.cast_add]; ring

/-- The complex embedding. -/
noncomputable def ev (a : K5) : ℂ := evH a

theorem ev_def (a : K5) : ev a = a 0 + a 1 * η + a 2 * η ^ 2 + a 3 * η ^ 3 + a 4 * η ^ 4 := rfl

theorem ev_add (a b : K5) : ev (a + b) = ev a + ev b := map_add evH a b

theorem ev_neg (a : K5) : ev (-a) = -ev a := map_neg evH a

theorem ev_sub (a b : K5) : ev (a - b) = ev a - ev b := map_sub evH a b

theorem ev_zero : ev 0 = 0 := map_zero evH

theorem ev_sum {ι : Type*} (s : Finset ι) (a : ι → K5) : ev (∑ i ∈ s, a i) = ∑ i ∈ s, ev (a i) :=
  map_sum evH a s

theorem ev_zsmul (n : ℤ) (a : K5) : ev (n • a) = n * ev a := by
  rw [ev, map_zsmul, zsmul_eq_mul]
  rfl

theorem ev_kofInt (n : ℤ) : ev (kofInt n) = n := by
  simp [ev_def, kofInt]

theorem ev_mul (a b : K5) : ev (kmul a b) = ev a * ev b := by
  have e0 : kmul a b 0 = a 0 * b 0 - 5 * a 4 * b 1 - 5 * a 3 * b 2 + 5 * a 4 * b 2 -
      5 * a 2 * b 3 + 5 * a 3 * b 3 - 65 * a 4 * b 3 - 5 * a 1 * b 4 + 5 * a 2 * b 4 -
      65 * a 3 * b 4 + 20 * a 4 * b 4 := rfl
  have e1 : kmul a b 1 = a 1 * b 0 + a 0 * b 1 - a 4 * b 1 - a 3 * b 2 - 4 * a 4 * b 2 -
      a 2 * b 3 - 4 * a 3 * b 3 - 8 * a 4 * b 3 - a 1 * b 4 - 4 * a 2 * b 4 - 8 * a 3 * b 4 -
      61 * a 4 * b 4 := rfl
  have e2 : kmul a b 2 = a 2 * b 0 + a 1 * b 1 + 21 * a 4 * b 1 + a 0 * b 2 + 21 * a 3 * b 2 -
      22 * a 4 * b 2 + 21 * a 2 * b 3 - 22 * a 3 * b 3 + 269 * a 4 * b 3 + 21 * a 1 * b 4 -
      22 * a 2 * b 4 + 269 * a 3 * b 4 - 92 * a 4 * b 4 := rfl
  have e3 : kmul a b 3 = a 3 * b 0 + a 2 * b 1 + 12 * a 4 * b 1 + a 1 * b 2 + 12 * a 3 * b 2 +
      9 * a 4 * b 2 + a 0 * b 3 + 12 * a 2 * b 3 + 9 * a 3 * b 3 + 134 * a 4 * b 3 +
      12 * a 1 * b 4 + 9 * a 2 * b 4 + 134 * a 3 * b 4 + 221 * a 4 * b 4 := rfl
  have e4 : kmul a b 4 = a 4 * b 0 + a 3 * b 1 - a 4 * b 1 + a 2 * b 2 - a 3 * b 2 +
      13 * a 4 * b 2 + a 1 * b 3 - a 2 * b 3 + 13 * a 3 * b 3 - 4 * a 4 * b 3 + a 0 * b 4 -
      a 1 * b 4 + 13 * a 2 * b 4 - 4 * a 3 * b 4 + 138 * a 4 * b 4 := rfl
  rw [ev_def, ev_def, ev_def, e0, e1, e2, e3, e4]
  push_cast
  linear_combination (-((a 4 : ℂ) * b 4 * η ^ 3 + ((a 4 : ℂ) * b 3 + a 3 * b 4 - a 4 * b 4) * η ^ 2 +
    ((a 4 : ℂ) * b 2 + a 3 * b 3 - a 4 * b 3 + a 2 * b 4 - a 3 * b 4 + 13 * a 4 * b 4) * η +
    ((a 4 : ℂ) * b 1 + a 3 * b 2 - a 4 * b 2 + a 2 * b 3 - a 3 * b 3 + 13 * a 4 * b 3 + a 1 * b 4 -
      a 2 * b 4 + 13 * a 3 * b 4 - 4 * a 4 * b 4))) * η_root

/-- **Nonvanishing from an integer multiple.** -/
theorem ev_ne_zero {a : K5} (b : K5) {n : ℤ} (hn : n ≠ 0) (h : kmul a b = kofInt n) :
    ev a ≠ 0 := by
  intro h0
  have := congrArg ev h
  rw [ev_mul, ev_kofInt, h0, zero_mul] at this
  exact hn (by exact_mod_cast this.symm)

/-! ### Vectors and matrices over `ℤ[e]` -/

/-- `Σᵢ uᵢ vᵢ` in `ℤ[e]`. -/
def kdot {n : ℕ} (u v : Fin n → K5) : K5 := ∑ i, kmul (u i) (v i)

theorem ev_kdot {n : ℕ} (u v : Fin n → K5) :
    ev (kdot u v) = ∑ i, ev (u i) * ev (v i) := by
  rw [kdot, ev_sum]
  simp only [ev_mul]

/-- Entrywise image of a vector. -/
noncomputable def evV {n : ℕ} (u : Fin n → K5) : Fin n → ℂ := fun i => ev (u i)

/-- Entrywise image of a matrix. -/
noncomputable def evM {m n : ℕ} (A : Fin m → Fin n → K5) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => ev (A i j)

end Paper60.OpusBases.T1R9
