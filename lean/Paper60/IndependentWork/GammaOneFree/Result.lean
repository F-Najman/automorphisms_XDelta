import Paper60.CompactCurve
import Paper60.Congruence
import Paper60.AutomorphismLiftingWork.FreeLift
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One

/-! # Remark 5.7: `Γ̄₁(N)` is torsion-free and `X₁(N)` has no elliptic points, `N ≥ 4`

Manuscript, end of §5: *For `N ≥ 4` the group `Γ̄₁(N)` is torsion-free, so `X₁(N)` has no
elliptic points and Lemmas 5.4 and 5.5 (`lem:ramification`, `lem:elliptic`) are not needed for
`X₁(N)`.*

Conventions (§2 of the manuscript and `Paper60.CompactCurve`):
* `X₁(N)` is `X_Δ(N)` for `Δ = {±1} = ⟨-1⟩ ≤ (ℤ/N)ˣ`, i.e. the curve of
  `Paper60.gammaDelta N (Subgroup.zpowers (-1)) = ±Γ₁(N)`;
* `Γ̄_Δ(N)` is `Paper60.Analytic.projectiveGroup (gammaDelta N Δ)`, the image in `PSL(2, ℝ)`;
* the compact curve is `Paper60.Analytic.Curve (gammaDelta N Δ)`; its non-cuspidal points are
  `.ofQuotient ⟦z⟧`, `z ∈ ℍ`;
* `e(P)` is the order of the stabilizer in `Γ̄_Δ(N)` of a point `z ∈ ℍ` above `P`, and `P` is
  elliptic iff `e(P) > 1`.

The directly usable prior result is Tau Ceti's
`TauCeti.stabilizer_Gamma1_map_eq_bot` (file
`TauCeti/NumberTheory/ModularForms/CongruenceSubgroups/Elliptic/Gamma/One.lean`), stated for
`(Gamma1 N).map sl2zToPSL2R`.  What is added here is the identification of that group with the
project's `Γ̄_{±1}(N)`, torsion-freeness in the group-theoretic sense (via Tau Ceti's
`exists_smul_eq_self_of_isOfFinOrder` for `PSL(2, ℤ)`), the statement on points of the compact
curve, the zero counts of order-2/3 elliptic points, and the corollary for the lifting step. -/

namespace Paper60.IndependentWork.GammaOneFree

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open scoped MatrixGroups UpperHalfPlane

/-- `Δ = {±1} ≤ (ℤ/N)ˣ`, the subgroup giving `X₁(N)`. -/
abbrev deltaOne (N : ℕ) : Subgroup (ZMod N)ˣ := Subgroup.zpowers (-1)

/-- `Γ_{±1}(N) = ±Γ₁(N)`, the group of `X₁(N)` in the project's convention. -/
abbrev gammaOne (N : ℕ) : Subgroup SL(2, ℤ) := gammaDelta N (deltaOne N)

theorem neg_one_mem_deltaOne (N : ℕ) : (-1 : (ZMod N)ˣ) ∈ deltaOne N :=
  Subgroup.mem_zpowers _

theorem mem_deltaOne_iff {N : ℕ} {u : (ZMod N)ˣ} : u ∈ deltaOne N ↔ u = 1 ∨ u = -1 := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with hk | hk
    · exact Or.inl hk.neg_one_zpow
    · exact Or.inr hk.neg_one_zpow
  · rintro (rfl | rfl)
    · exact (deltaOne N).one_mem
    · exact neg_one_mem_deltaOne N

/-- `±Γ₁(N)` and `Γ₁(N)` have the same image in `PSL(2, ℝ)` (every level). -/
theorem projectiveGroup_gammaOne (N : ℕ) :
    Analytic.projectiveGroup (gammaOne N) = (Gamma1 N).map sl2zToPSL2R := by
  refine le_antisymm ?_ (Subgroup.map_mono (gamma1_le_gammaDelta N _))
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨hγ0, u, hu, he⟩ := mem_gammaDelta_iff.mp hγ
  have hunit : (Gamma0Map N).toHomUnits ⟨γ, hγ0⟩ = u := Units.ext he.symm
  rcases mem_deltaOne_iff.mp hu with rfl | rfl
  · exact ⟨γ, (mem_Gamma1_iff_toHomUnits_eq_one ⟨γ, hγ0⟩).mpr hunit, rfl⟩
  · refine ⟨_, (mem_Gamma1_iff_toHomUnits_eq_one (Gamma0.negOne N * ⟨γ, hγ0⟩)).mpr ?_, ?_⟩
    · rw [map_mul, Gamma0Map_toHomUnits_negOne, hunit, neg_one_mul, neg_neg]
    · simp [Gamma0.coe_negOne]

/-- **No elliptic stabilizers in `Γ̄₁(N)`** (Tau Ceti, restated). -/
theorem stabilizer_projGamma1_eq_bot {N : ℕ} (hN : 4 ≤ N) (z : ℍ) :
    stabilizer ((Gamma1 N).map sl2zToPSL2R) z = ⊥ :=
  TauCeti.stabilizer_Gamma1_map_eq_bot hN z

/-- No elliptic stabilizers in the project's `Γ̄_{±1}(N)`. -/
theorem stabilizer_gammaOne_eq_bot {N : ℕ} (hN : 4 ≤ N) (z : ℍ) :
    stabilizer (Analytic.projectiveGroup (gammaOne N)) z = ⊥ := by
  rw [projectiveGroup_gammaOne]
  exact stabilizer_projGamma1_eq_bot hN z

theorem card_stabilizer_gammaOne {N : ℕ} (hN : 4 ≤ N) (z : ℍ) :
    Nat.card (stabilizer (Analytic.projectiveGroup (gammaOne N)) z) = 1 := by
  rw [stabilizer_gammaOne_eq_bot hN z]
  exact Subgroup.card_bot

/-! ### Torsion-freeness, by a self-contained trace argument over `ℤ`

(Tau Ceti's `TauCeti.ModularGroup.exists_smul_eq_self_of_isOfFinOrder` would also do, but its
module is not compiled in the pinned package, so a short local argument is used.) -/

/-- The Chebyshev-type sequence `p₀ = 0`, `p₁ = 1`, `pₖ₊₂ = t pₖ₊₁ - pₖ`. -/
def cheb (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (k + 2) => t * cheb t (k + 1) - cheb t k

theorem cheb_add_two (t : ℤ) (k : ℕ) : cheb t (k + 2) = t * cheb t (k + 1) - cheb t k := rfl

theorem cheb_abs_succ (t : ℤ) (ht : 2 ≤ |t|) : ∀ k, |cheb t k| + 1 ≤ |cheb t (k + 1)|
  | 0 => by simp [cheb]
  | (k + 1) => by
      have ih := cheb_abs_succ t ht k
      rw [cheb_add_two]
      have h1 : |t * cheb t (k + 1)| = |t| * |cheb t (k + 1)| := abs_mul _ _
      have h2 : |t * cheb t (k + 1)| - |cheb t k| ≤ |t * cheb t (k + 1) - cheb t k| :=
        abs_sub_abs_le_abs_sub _ _
      have h3 : 2 * |cheb t (k + 1)| ≤ |t| * |cheb t (k + 1)| :=
        mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      linarith

theorem le_abs_cheb (t : ℤ) (ht : 2 ≤ |t|) : ∀ k : ℕ, (k : ℤ) ≤ |cheb t k|
  | 0 => by simp [cheb]
  | (k + 1) => by
      have := le_abs_cheb t ht k
      have := cheb_abs_succ t ht k
      push_cast
      linarith

/-- Cayley–Hamilton for a `2 × 2` integer matrix of determinant one. -/
theorem mul_self_eq_trace_smul_sub (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1) :
    A * A = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.one_apply] <;>
    norm_num <;>
    first | ring1 | linear_combination -hdet

theorem pow_succ_eq_cheb (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1) :
    ∀ k : ℕ, A ^ (k + 1) = cheb A.trace (k + 1) • A - cheb A.trace k • (1 : Matrix _ _ ℤ)
  | 0 => by simp [cheb]
  | (k + 1) => by
      rw [pow_succ, pow_succ_eq_cheb A hdet k, sub_mul, smul_mul_assoc, smul_mul_assoc,
        mul_self_eq_trace_smul_sub A hdet, one_mul, cheb_add_two]
      module

/-- An element of `Γ₁(N)`, `N ≥ 4`, has trace of absolute value at least `2`. -/
theorem two_le_abs_trace_of_mem_Gamma1 {N : ℕ} (hN : 4 ≤ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 N) : 2 ≤ |(γ : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  have hdiv := dvd_two_sub_trace_of_mem_Gamma1 hγ
  by_contra hlt
  push Not at hlt
  rw [abs_lt] at hlt
  have hpos : 0 < 2 - (γ : Matrix (Fin 2) (Fin 2) ℤ).trace := by omega
  have := Int.le_of_dvd hpos hdiv
  omega

/-- **An element of finite order of `Γ₁(N)`, `N ≥ 4`, is `±1`** (in `SL(2, ℤ)`). -/
theorem eq_one_or_neg_one_of_mem_Gamma1_of_pow_eq_one {N : ℕ} (hN : 4 ≤ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 N) {m : ℕ} (hm : 0 < m) (hpow : γ ^ m = 1) : γ = 1 ∨ γ = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set A : Matrix (Fin 2) (Fin 2) ℤ := ↑γ with hA
  have hdet : A.det = 1 := γ.det_coe
  have ht := two_le_abs_trace_of_mem_Gamma1 hN hγ
  have hne : cheb A.trace (k + 1) ≠ 0 := by
    have := le_abs_cheb A.trace ht (k + 1)
    intro h0
    rw [h0] at this
    push_cast at this
    simp at this
    omega
  have hmat : A ^ (k + 1) = 1 := by
    rw [hA, ← Matrix.SpecialLinearGroup.coe_pow, hpow, Matrix.SpecialLinearGroup.coe_one]
  rw [pow_succ_eq_cheb A hdet k] at hmat
  have h01 : cheb A.trace (k + 1) * A 0 1 = 0 := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero, sub_zero]
      using congrFun (congrFun hmat 0) 1
  have h10 : cheb A.trace (k + 1) * A 1 0 = 0 := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero]
      using congrFun (congrFun hmat 1) 0
  have hb : A 0 1 = 0 := (mul_eq_zero.mp h01).resolve_left hne
  have hc : A 1 0 = 0 := (mul_eq_zero.mp h10).resolve_left hne
  rw [Matrix.det_fin_two, hb, hc, mul_zero, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← hA, ha, hb, hc, hd]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [← hA, ha, hb, hc, hd, Matrix.SpecialLinearGroup.coe_neg]

/-- **Torsion-freeness of `Γ̄₁(N)`**, elementwise: an element of finite order is trivial. -/
theorem eq_one_of_isOfFinOrder_projGamma1 {N : ℕ} (hN : 4 ≤ N) {g : PSL(2, ℝ)}
    (hg : g ∈ (Gamma1 N).map sl2zToPSL2R) (hfin : IsOfFinOrder g) : g = 1 := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  rw [← map_pow, ← MonoidHom.mem_ker, sl2zToPSL2R_ker,
    mem_center_iff_eq_one_or_eq_neg_one] at hpow
  have hpow2 : γ ^ (2 * n) = 1 := by
    rw [mul_comm, pow_mul]
    rcases hpow with h | h <;> simp [h]
  rcases eq_one_or_neg_one_of_mem_Gamma1_of_pow_eq_one hN hγ (by omega) hpow2 with h | h
  · rw [h, map_one]
  · rw [h, sl2zToPSL2R_neg, map_one]

/-- **`Γ̄₁(N)` is torsion-free** for `N ≥ 4`. -/
theorem isMulTorsionFree_projGamma1 {N : ℕ} (hN : 4 ≤ N) :
    IsMulTorsionFree ((Gamma1 N).map sl2zToPSL2R) := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun a ha hfin => ha ?_
  apply Subtype.ext
  exact eq_one_of_isOfFinOrder_projGamma1 hN a.property
    ((Subgroup.subtype _).isOfFinOrder hfin)

/-- `Γ̄_{±1}(N)` is torsion-free for `N ≥ 4`. -/
theorem isMulTorsionFree_gammaOne {N : ℕ} (hN : 4 ≤ N) :
    IsMulTorsionFree (Analytic.projectiveGroup (gammaOne N)) := by
  rw [projectiveGroup_gammaOne]
  exact isMulTorsionFree_projGamma1 hN

/-- **`X₁(N)` has no elliptic points**: `e(P) = 1` for every non-cuspidal point `P` of the compact
curve, i.e. for every `z ∈ ℍ` above `P`. -/
theorem e_eq_one {N : ℕ} (hN : 4 ≤ N) (P : Analytic.Curve (gammaOne N)) (z : ℍ)
    (_hP : P = .ofQuotient (Quotient.mk'' z)) :
    Nat.card (stabilizer (Analytic.projectiveGroup (gammaOne N)) z) = 1 :=
  card_stabilizer_gammaOne hN z

/-- The same on orbits: every point of `Y₁(N) = Γ̄_{±1}(N) \ ℍ` has trivial stabilizer order. -/
theorem cardStabilizerOnOrbit_gammaOne {N : ℕ} (hN : 4 ≤ N)
    (q : orbitRel.Quotient (Analytic.projectiveGroup (gammaOne N)) ℍ) :
    cardStabilizerOnOrbit q = 1 := by
  induction q using Quotient.inductionOn' with
  | h z => rw [cardStabilizerOnOrbit_mk]; exact card_stabilizer_gammaOne hN z

theorem card_orderTwoElliptic_gammaOne {N : ℕ} (hN : 4 ≤ N) :
    Nat.card {q : orbitRel.Quotient (Analytic.projectiveGroup (gammaOne N)) ℍ //
      cardStabilizerOnOrbit q = 2} = 0 := by
  rw [Nat.card_eq_zero]
  left
  exact ⟨fun ⟨q, hq⟩ => by rw [cardStabilizerOnOrbit_gammaOne hN q] at hq; omega⟩

theorem card_orderThreeElliptic_gammaOne {N : ℕ} (hN : 4 ≤ N) :
    Nat.card {q : orbitRel.Quotient (Analytic.projectiveGroup (gammaOne N)) ℍ //
      cardStabilizerOnOrbit q = 3} = 0 := by
  rw [Nat.card_eq_zero]
  left
  exact ⟨fun ⟨q, hq⟩ => by rw [cardStabilizerOnOrbit_gammaOne hN q] at hq; omega⟩

/-- **Consequence in Remark 5.7**: for `X₁(N)`, `N ≥ 4`, the elliptic-point step (Lemma 5.5) is
not needed — an automorphism of the compact curve mapping cusps to cusps (and non-cusps to
non-cusps) is modular.  Uses the project's torsion-free lifting theorem
`Paper60.modular_of_preserves_cusps_of_free`. -/
theorem modular_of_preserves_cusps {N : ℕ} (hN : 4 ≤ N) (u : Analytic.Aut (gammaOne N))
    (hcusp : ∀ P : Analytic.Curve (gammaOne N), (∃ c, u P = .ofCusp c) ↔ (∃ c, P = .ofCusp c)) :
    Analytic.IsModular u :=
  haveI : NeZero N := ⟨by omega⟩
  modular_of_preserves_cusps_of_free N (deltaOne N) (neg_one_mem_deltaOne N) u
    (card_stabilizer_gammaOne hN) hcusp

/-- **Remark 5.7, uniformly for every `N ≥ 4` (including `N = 4`).**
1. `Γ̄₁(N) ≤ PSL(2, ℝ)` is torsion-free;
2. `Γ̄₁(N)` has no elliptic stabilizer: every point stabilizer in `ℍ` is trivial;
3. the project's `Γ̄_{±1}(N)` (group of the compact curve `X₁(N)`) equals `Γ̄₁(N)`;
4. `X₁(N)` has no elliptic points in the paper's sense: `e(P) = 1` for every non-cuspidal point
   `P = [z]` of the compact curve;
5. consequently there are no elliptic points of order `2` or `3`. -/
theorem result :
    ∀ N : ℕ, 4 ≤ N →
      IsMulTorsionFree ((Gamma1 N).map sl2zToPSL2R) ∧
      (∀ z : ℍ, stabilizer ((Gamma1 N).map sl2zToPSL2R) z = ⊥) ∧
      Analytic.projectiveGroup (gammaDelta N (Subgroup.zpowers (-1))) =
        (Gamma1 N).map sl2zToPSL2R ∧
      (∀ (P : Analytic.Curve (gammaDelta N (Subgroup.zpowers (-1)))) (z : ℍ),
        P = .ofQuotient (Quotient.mk'' z) →
        Nat.card (stabilizer
          (Analytic.projectiveGroup (gammaDelta N (Subgroup.zpowers (-1)))) z) = 1) ∧
      Nat.card {q : orbitRel.Quotient
          (Analytic.projectiveGroup (gammaDelta N (Subgroup.zpowers (-1)))) ℍ //
        cardStabilizerOnOrbit q = 2} = 0 ∧
      Nat.card {q : orbitRel.Quotient
          (Analytic.projectiveGroup (gammaDelta N (Subgroup.zpowers (-1)))) ℍ //
        cardStabilizerOnOrbit q = 3} = 0 :=
  fun _ hN => ⟨isMulTorsionFree_projGamma1 hN, stabilizer_projGamma1_eq_bot hN,
    projectiveGroup_gammaOne _, e_eq_one hN, card_orderTwoElliptic_gammaOne hN,
    card_orderThreeElliptic_gammaOne hN⟩

end Paper60.IndependentWork.GammaOneFree

#print axioms Paper60.IndependentWork.GammaOneFree.result
#print axioms Paper60.IndependentWork.GammaOneFree.modular_of_preserves_cusps
