import Paper60.Level63CanonicalGenerators
import Paper60.Level63CanonicalGeneratorsProducts

open scoped BigOperators
namespace Paper60.Level63.CanonicalGenerators

def inSpanProduct
    (a b : Fin 9 → Fin 9 → Fin 8 → ℤ) (_q : Fin 21)
    (c : Fin 21 → Fin 8 → ℤ) (i j : Fin 9) : Prop :=
  ∀ r : Fin 8, denominator *
    (∑ k : Fin 9, ∑ l : Fin 8, ∑ m : Fin 8,
      let w := powerRemainder ⟨l.val + m.val, by omega⟩ r
      if w = 0 then 0 else
        let v := b i k l
        if v = 0 then 0 else v * a j k m * w) =
    ∑ k : Fin 21, c k r * quadrics k i j

instance decInSpanProduct
    (a b : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 21)
    (c : Fin 21 → Fin 8 → ℤ) (i j : Fin 9) :
    Decidable (inSpanProduct a b q c i j) := by
  unfold inSpanProduct
  infer_instance

theorem inSpan_of_product
    (a b : Fin 9 → Fin 9 → Fin 8 → ℤ) (q : Fin 21)
    (c : Fin 21 → Fin 8 → ℤ) (i j : Fin 9)
    (hp : ∀ i j l, b i j l = integralMul a (quadrics q) i j l)
    (hc : inSpanProduct a b q c i j) : inSpan a q c i j := by
  unfold inSpanProduct at hc
  intro r
  rw [← hc r]
  congr 1
  unfold transported reduceMul
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  rw [← hp]
  split_ifs <;> simp_all

end Paper60.Level63.CanonicalGenerators
