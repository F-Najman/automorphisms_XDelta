import Paper60.Level63CanonicalOrbit

/-! Distinct reduced orbit points distinguish words over the coefficient ring,
and also distinguish the corresponding projective matrices after a complex embedding. -/

namespace Paper60.Level63.CanonicalOrbit
open Matrix
private instance : Fact (Nat.Prime 127) := ⟨by decide⟩
abbrev Mat (R : Type*) := Matrix (Fin 9) (Fin 9) R

def start {R : Type*} [CommRing R] : Fin 9 → R :=
  ![1, 88, 3, 28, 17, 67, 86, 111, 52]

theorem start_mod : (start : Fin 9 → F) = row 0 := by decide

private theorem map_start {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f ∘ start = (start : Fin 9 → S) := by
  ext j
  fin_cases j <;> norm_num [start, map_ofNat]

def wordMatrix {R : Type*} [CommRing R] (A : Fin 2 → Mat R) (i : Fin 96) : Mat R :=
  ((word i).map A).prod

theorem map_wordMatrix {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Fin 2 → Mat R) (i : Fin 96) :
    (wordMatrix A i).map f = wordMatrix (fun t => (A t).map f) i := by
  change f.mapMatrix (((word i).map A).prod) = _
  rw [map_list_prod, List.map_map]
  rfl

private theorem mapped_row {R L : Type*} [CommRing R] [CommRing L] (f : R →+* L)
    (A : Fin 2 → Mat R) (a : Fin 96) :
    f ∘ (start ᵥ* wordMatrix A a) = start ᵥ* (wordMatrix A a).map f := by
  funext k
  exact (f.map_vecMul _ _ k).trans (by rw [map_start])

/-- All 96 integral words remain projectively distinct after any injective embedding
of their coefficient ring into a field. Reduction is used only to distinguish them. -/
theorem separated_words {R K : Type*} [CommRing R] [Field K]
    (red : R →+* F) (e : R →+* K) (inj : Function.Injective e)
    (A : Fin 2 → Mat R) (ha : ∀ s, (A s).map red = generators s)
    {i j : Fin 96} {c : K}
    (hc : (wordMatrix A i).map e = c • (wordMatrix A j).map e) : i = j := by
  let w (a : Fin 96) := (start : Fin 9 → R) ᵥ* wordMatrix A a
  have proj : e ∘ w i = c • (e ∘ w j) := by
    change e ∘ (start ᵥ* wordMatrix A i) = c • (e ∘ (start ᵥ* wordMatrix A j))
    rw [mapped_row, mapped_row, hc, Matrix.vecMul_smul]
  have minor (k : Fin 9) : w i k * w j 0 = w j k * w i 0 := by
    apply inj
    have hu (l : Fin 9) : e (w i l) = c * e (w j l) := congrFun proj l
    rw [map_mul, map_mul, hu, hu]
    ring
  have reduced (a : Fin 96) : ∃ t : F, t ≠ 0 ∧ red ∘ w a = t • row a := by
    change ∃ t : F, t ≠ 0 ∧ red ∘ (start ᵥ* wordMatrix A a) = _
    rw [mapped_row, map_wordMatrix, funext ha, start_mod]
    exact word_action a
  obtain ⟨s, hs, hu⟩ := reduced i
  obtain ⟨t, ht, hv⟩ := reduced j
  have h₁ (k : Fin 9) : red (w i k) = s * row i k := congrFun hu k
  have h₂ (k : Fin 9) : red (w j k) = t * row j k := congrFun hv k
  apply row_injective
  funext k
  have H := congrArg red (minor k)
  simp only [map_mul, h₁, h₂, row_first, mul_one] at H
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  linear_combination H

end Paper60.Level63.CanonicalOrbit
