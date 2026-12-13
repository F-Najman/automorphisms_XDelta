import Paper60.CMBridgeWork.DimensionBridge.Result
import Paper60.CMBridgeWork.CMThetaForms.Result
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-! Prime ideals and their absolute norms for the three splitting types used in §6. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal Module TauCeti
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

private theorem fundamentalDiscriminantChar_discr_natCast (hK : finrank ℚ K = 2) (p : ℕ) :
    Multiquadratic.fundamentalDiscriminantChar (discr K)
      (Multiquadratic.isFundamentalDiscr_discr hK) p = kroneckerSym (discr K) p := by
  simpa only [Int.cast_natCast] using Multiquadratic.fundamentalDiscriminantChar_intCast
    (Multiquadratic.isFundamentalDiscr_discr hK) (p : ℤ)

private theorem absNorm_span_natCast (hK : finrank ℚ K = 2) (p : ℕ) :
    absNorm (span {(p : 𝓞 K)}) = p ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have hc : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
  rw [hc, Algebra.norm_algebraMap, RingOfIntegers.rank, hK]
  simp

/-- An inert rational prime generates a prime ideal of absolute norm `p²`. -/
theorem inert_prime_ideal (hK : finrank ℚ K = 2) {D p : ℕ}
    (hD : discr K = -(D : ℤ)) (hp : p.Prime) (ht : DimensionBridge.splitType D p = .inert) :
    (span {(p : 𝓞 K)}).IsPrime ∧ absNorm (span {(p : 𝓞 K)}) = p ^ 2 := by
  have hsym : kroneckerSym (discr K) p = -1 := by
    rw [hD]
    unfold DimensionBridge.splitType at ht
    split_ifs at ht with h1 hneg
    exact hneg
  exact ⟨CMThetaForms.isPrime_span_of_kroneckerSym_eq_neg_one hK hp hsym,
    absNorm_span_natCast hK p⟩

/-- A ramified rational prime generates the square of a prime ideal of absolute norm `p`. -/
theorem ramified_prime_ideal (hK : finrank ℚ K = 2) {D p : ℕ}
    (hD : discr K = -(D : ℤ)) (hp : p.Prime) (ht : DimensionBridge.splitType D p = .ram) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ absNorm P = p ∧ span {(p : 𝓞 K)} = P ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsym : kroneckerSym (discr K) p = 0 := by
    rw [hD]
    unfold DimensionBridge.splitType at ht
    split_ifs at ht with h1 hneg
    exact (kroneckerSym_trichotomy (-(D : ℤ)) p).resolve_right (fun h => h.elim h1 hneg)
  have hram := (Multiquadratic.fundamentalDiscriminantChar_discr_eq_zero_iff hK p).mp
    ((fundamentalDiscriminantChar_discr_natCast hK p).trans hsym)
  obtain ⟨P, hP, hPover⟩ := (inferInstance : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 K)))
  let : P.IsPrime := hP
  let : P.LiesOver (span {(p : ℤ)}) := hPover
  refine ⟨P, hP, NumberField.absNorm_eq_of_mem_ramifiedPrimes hK hram P, ?_⟩
  simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using
    NumberField.map_span_eq_sq_of_mem_ramifiedPrimes hK hram P

/-- A split rational prime generates the product of two distinct prime ideals, each of absolute
norm `p`. -/
theorem split_prime_ideals (hK : finrank ℚ K = 2) {D p : ℕ}
    (hD : discr K = -(D : ℤ)) (hp : p.Prime) (ht : DimensionBridge.splitType D p = .split) :
    ∃ P Q : Ideal (𝓞 K), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧
      absNorm P = p ∧ absNorm Q = p ∧ span {(p : 𝓞 K)} = P * Q := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hsym : kroneckerSym (discr K) p = 1 := by
    rw [hD]
    unfold DimensionBridge.splitType at ht
    split_ifs at ht with h1 hneg
    exact h1
  have hχ := (fundamentalDiscriminantChar_discr_natCast hK p).trans hsym
  have hun := (Multiquadratic.isUnramifiedIn_iff_fundamentalDiscriminantChar_discr_ne_zero hK p).mpr
    (hχ.trans_ne one_ne_zero)
  have hc := (Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff hK p).mp hχ
  obtain ⟨P, Q, hne, hT⟩ := Set.ncard_eq_two.mp hc
  have hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 K) := hT ▸ Set.mem_insert _ _
  have hQ : Q ∈ (span {(p : ℤ)}).primesOver (𝓞 K) := hT ▸ by simp
  let : P.IsPrime := hP.1
  let : Q.IsPrime := hQ.1
  let : P.LiesOver (span {(p : ℤ)}) := hP.2
  let : Q.LiesOver (span {(p : ℤ)}) := hQ.2
  have hsplit : ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K := hc.trans hK.symm
  have heP := Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hun hP.2
  have heQ := Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hun hQ.2
  refine ⟨P, Q, hP.1, hQ.1, hne,
    Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank P hsplit,
    Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank Q hsplit, ?_⟩
  have hmap : (span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = span {(p : 𝓞 K)} := by
    simp [Ideal.map_span]
  rw [← hmap, Ideal.map_algebraMap_eq_finsetProd_pow (by simp [hp.ne_zero]),
    Set.toFinset_congr hT]
  simp [Finset.prod_pair hne, heP, heQ]

end Paper60.CMBridgeWork.IdealCharacters

#print axioms Paper60.CMBridgeWork.IdealCharacters.inert_prime_ideal
#print axioms Paper60.CMBridgeWork.IdealCharacters.ramified_prime_ideal
#print axioms Paper60.CMBridgeWork.IdealCharacters.split_prime_ideals
