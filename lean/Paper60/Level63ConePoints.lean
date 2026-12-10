import Paper60.Level63CanonicalActions
import Paper60.Level63ConePointsData
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! Two explicit projective points distinguish the 96 restrictions to the released
level-63 zero locus. -/

namespace Paper60.Level63.CanonicalOrbit.ConePoints

open Matrix CanonicalGenerators
open scoped Matrix MatrixGroups

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

private instance : Fact (Nat.Prime 127) := ⟨by decide⟩

noncomputable section

/-- The first coordinate vector. -/
def basisPoint {R : Type*} [CommRing R] : Fin 9 → R :=
  Pi.single 0 1

def twoPoints {R : Type*} [CommRing R] (A : Fin 2 → Mat R) (a : Fin 2) : Fin 9 → R :=
  ![basisPoint, basisPoint ᵥ* A 1] a

private theorem maps_basisPoint {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f ∘ (basisPoint : Fin 9 → R) = basisPoint := by
  ext i
  by_cases hi : i = 0 <;> simp [basisPoint, Function.comp_apply, hi]

private theorem maps_twoPoints {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Fin 2 → Mat R) (a : Fin 2) :
    f ∘ twoPoints A a = twoPoints (fun l => (A l).map f) a := by
  fin_cases a
  · exact maps_basisPoint f
  · change f ∘ (basisPoint ᵥ* A 1) = basisPoint ᵥ* (A 1).map f
    ext k
    exact (f.map_vecMul _ _ k).trans (by rw [maps_basisPoint])

private theorem basisPoint_onCone : onCone (basisPoint : Fin 9 → ℂ) := by
  have check : ∀ q : Fin 21, quadrics q 0 0 = 0 := by decide
  intro q
  unfold quadricValue basisPoint
  rw [Matrix.single_vecMul, one_smul, dotProduct_comm, single_dotProduct, one_mul]
  change ((quadrics q 0 0 : ℤ) : ℂ) = 0
  exact_mod_cast check q

/-- Both witness vectors lie on the exact released cone. -/
theorem twoPoints_onCone (a : Fin 2) : onCone (twoPoints (pair z) a) := by
  fin_cases a
  · exact basisPoint_onCone
  · exact gen₂_preserves_onCone z z_rootEquation _ basisPoint_onCone

private theorem parents_lt : ∀ i : Fin 96, i ≠ 0 → (parent i).val < i.val := by decide

private theorem start_eq (a : Fin 2) :
    twoPoints generators a = factor a 0 • endpoint a 0 := by
  ext j
  fin_cases a <;> fin_cases j <;> decide

private theorem simultaneous_action (a : Fin 2) (i : Fin 96) :
    ∃ t : F, t ≠ 0 ∧ twoPoints generators a ᵥ* wordMatrix generators i = t • endpoint a i := by
  unfold wordMatrix
  induction i using (measure (fun i : Fin 96 => i.val)).wf.induction with
  | h i ih =>
    rw [word]
    split_ifs with h
    · subst i
      exact ⟨factor a 0, factor_ne_zero a 0, by simpa using start_eq a⟩
    · obtain ⟨t, ht, he⟩ := ih (parent i) (parents_lt i h)
      refine ⟨t * factor a i, mul_ne_zero ht (factor_ne_zero a i), ?_⟩
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one, ← Matrix.vecMul_vecMul, he, Matrix.smul_vecMul]
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, edge_action a i h, mul_assoc]

private theorem reduced_pair (a : Fin 2) :
    (pair CanonicalField.z a).map CanonicalField.reduce = generators a := by
  rw [map_pair, CanonicalField.reduce_z]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> decide

private theorem complex_pair (a : Fin 2) :
    (pair CanonicalField.z a).map CanonicalField.toComplex = pair z a :=
  map_pair _ _ _

private theorem maps_word_action {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Fin 2 → Mat R) (a : Fin 2) (i : Fin 96) :
    f ∘ (twoPoints A a ᵥ* wordMatrix A i) =
      twoPoints (fun l => (A l).map f) a ᵥ* wordMatrix (fun l => (A l).map f) i := by
  ext k
  exact (f.map_vecMul _ _ k).trans (by rw [maps_twoPoints, map_wordMatrix])

private theorem coe_wordUnit_eq (i : Fin 96) : (wordUnit i : Mat ℂ) = wordMatrix (pair z) i := by
  change (Units.coeHom _ : GL (Fin 9) ℂ →* Mat ℂ) (((word i).map complexGenerator).prod) = _
  rw [map_list_prod, List.map_map]
  rfl

/-- The restrictions of the 96 projective words are distinguished by two cone points. -/
theorem twoPoints_separate {i j : Fin 96}
    (h : ∀ a : Fin 2, ∃ c : ℂ,
      twoPoints (pair z) a ᵥ* (wordUnit i : Mat ℂ) =
        c • (twoPoints (pair z) a ᵥ* (wordUnit j : Mat ℂ))) :
    i = j := by
  apply endpoints_injective
  intro a
  let e := CanonicalField.toComplex
  let red := CanonicalField.reduce
  let A := pair CanonicalField.z
  let v (k : Fin 96) := twoPoints A a ᵥ* wordMatrix A k
  obtain ⟨c, hc⟩ := h a
  have he : e ∘ v i = c • (e ∘ v j) := by
    change e ∘ (twoPoints A a ᵥ* wordMatrix A i) =
      c • (e ∘ (twoPoints A a ᵥ* wordMatrix A j))
    rw [maps_word_action, maps_word_action, funext complex_pair]
    simpa only [coe_wordUnit_eq] using hc
  have minor (k : Fin 9) :
      v i k * (v j 0 + v j 1) = v j k * (v i 0 + v i 1) := by
    apply CanonicalField.toComplex_injective
    have hu (l : Fin 9) : e (v i l) = c * e (v j l) := congrFun he l
    change e _ = e _
    simp only [map_mul, map_add, hu]
    ring
  have reduced (k : Fin 96) : ∃ t : F, t ≠ 0 ∧ red ∘ v k = t • endpoint a k := by
    change ∃ t : F, t ≠ 0 ∧ red ∘ (twoPoints A a ᵥ* wordMatrix A k) = _
    rw [maps_word_action, funext reduced_pair]
    exact simultaneous_action a k
  obtain ⟨s, hs, hu⟩ := reduced i
  obtain ⟨t, ht, hv⟩ := reduced j
  have hi (k : Fin 9) : red (v i k) = s * endpoint a i k := congrFun hu k
  have hj (k : Fin 9) : red (v j k) = t * endpoint a j k := congrFun hv k
  have ni : endpoint a i 0 + endpoint a i 1 = 1 := normalized a i
  have nj : endpoint a j 0 + endpoint a j 1 = 1 := normalized a j
  ext k
  have H := congrArg red (minor k)
  simp only [map_mul, map_add, hi, hj, ← mul_add, nj, ni, mul_one] at H
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  linear_combination H

/-- Distinct projective words cannot induce the same projective action on the cone. -/
theorem restrictions_separate {i j : Fin 96}
    (h : ∀ x : Fin 9 → ℂ, onCone x → ∃ c : ℂ,
      x ᵥ* (wordUnit i : Mat ℂ) = c • (x ᵥ* (wordUnit j : Mat ℂ))) :
    i = j :=
  twoPoints_separate fun a => h _ (twoPoints_onCone a)

end
end Paper60.Level63.CanonicalOrbit.ConePoints
