import L82Sep48
import L82BridgeIdx4Sep
import L82Level48
import CheckX0Bases
import MarkedBaseChange

/-! # Lemma 8.2(a) at level 48 with the paper's Δ' = (ℤ/48)ˣ — CONDITIONAL on `CuspTests48at11`

Table 1, zero-based row 23: `Δ = Da = ⟨−1, 25, 47⟩`, `Δ' = (ℤ/48)ˣ`, deck group `ℤ/2 × ℤ/2`
generated modulo `Da` by `⟨13⟩` and `⟨5⟩`.
* `⟨13⟩`: existing Frobenius separation at 13 (`Level48.powerSeparates_d13`, unconditional).
* `⟨5⟩`: twisted Frobenius at 11 (`⟨11⟩ = ⟨13⟩` on S₂) and the three-involution separation
  `Sep48.commute_of_three_involutions`, from the three T₁₁ identities `CuspTests48at11` on
  `S₂(Γ_Da(48))`. The endpoints here take `CuspTests48at11` as a hypothesis; it is certified in
  `L82T11at48.cuspTests48at11`, and the unconditional endpoints are in `L82Level48Full`.
(The twisted Frobenius at 5 provably does not separate ⟨5⟩; see PROGRESS.md.) -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82.Level48Paper

open ModularCurve AlgebraicCurve Paper60.OggPort Paper60.OggPort.TateRealization
open Paper60.OggPort.DiamondCompare Paper60.Row48Hecke Paper60.IndependentWork.HeckeInclusion
open Paper60.Arithmetic Paper60.Forget Paper60.Specialization Paper60.OggHecke
open scoped TensorProduct

local notation "Qbar" => AlgebraicClosure ℚ

/-- The diamond `⟨5⟩` at level 48. -/
def d5 : (ZMod 48)ˣ := ZMod.unitOfCoprime 5 (by decide)
/-- The diamond `⟨11⟩` at level 48. -/
def u11 : (ZMod 48)ˣ := ZMod.unitOfCoprime 11 (by decide)

theorem d5_not_mem_Da : d5 ∉ Da := fun h => by
  have := L48a.mem_Da_iff.mp h
  revert this
  decide +kernel

/-- **The three T₁₁ identities on `S₂(Γ_Da(48))`** (complex cusp forms), with `T = T₁₁`,
`D = ⟨5⟩`, `E = ⟨11⟩`:
`T (1 − D) = 0`, `(T² − 16)(1 + E)(1 + D) = 0`, `(T² + 8)(1 − E)(1 + D) = 0`.
Numerically checked by `w1/check_t11_48.py` / `.sage`; certified in `L82T11at48.cuspTests48at11`. -/
def CuspTests48at11 : Prop :=
  heckeH gamma1_le_row23 row23_le_gamma0 11 * (1 - diamondH gamma1_le_row23 row23_le_gamma0 d5) = 0 ∧
  (heckeH gamma1_le_row23 row23_le_gamma0 11 ^ 2 - 16) *
      (1 + diamondH gamma1_le_row23 row23_le_gamma0 u11) *
      (1 + diamondH gamma1_le_row23 row23_le_gamma0 d5) = 0 ∧
  (heckeH gamma1_le_row23 row23_le_gamma0 11 ^ 2 + 8) *
      (1 - diamondH gamma1_le_row23 row23_le_gamma0 u11) *
      (1 + diamondH gamma1_le_row23 row23_le_gamma0 d5) = 0

local notation "V₂" => ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH 48 Da)
local notation "EndV" => Module.End ℚ_[2] V₂

/-- Galois layer with the target diamond passed to the separation argument. -/
theorem powerSeparates_of_frobenius_sep' (d : (ZMod 48)ˣ) {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (hgood : ¬ p ∣ 48) (hodd : p ≠ 2) {m : ℕ} (hm : 0 < m)
    (hEm : op 48 Da 2 (CohCarrier.Gen.dia (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)))
      ^ m = 1)
    (sep : ∀ G : EndV,
      Commute G (op 48 Da 2 (CohCarrier.Gen.T p hp (by simp) hgood)) →
      Commute G (op 48 Da 2 (CohCarrier.Gen.dia
        (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)))) →
      Commute G (op 48 Da 2 (CohCarrier.Gen.dia d)) →
      G ^ 2 - op 48 Da 2 (CohCarrier.Gen.T p hp (by simp) hgood) * G +
        (p : EndV) * op 48 Da 2 (CohCarrier.Gen.dia
          (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood))) = 0 →
      ∀ w : EndV, ∀ k : ℕ, 0 < k → Commute w (G ^ k) →
        Commute w (op 48 Da 2 (CohCarrier.Gen.dia d))) :
    PowerSeparates 48 Da d := by
  obtain ⟨r, -, hdia, -⟩ := exists_eval 48 Da 2 hp hgood
  have hED : Commute (op 48 Da 2 (CohCarrier.Gen.dia
      (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood))))
      (op 48 Da 2 (CohCarrier.Gen.dia d)) := by
    have h := (Commute.all (MvPolynomial.X (Sum.inr (ZMod.unitOfCoprime p
      (hp.coprime_iff_not_dvd.mpr hgood))) : MvPolynomial (GoodHeckeGen 48 ∅) ℤ)
      (MvPolynomial.X (Sum.inr d))).map r
    rwa [hdia, hdia] at h
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨p, hp⟩
  refine ⟨σ, fun w n hn hw => ?_⟩
  have hEF := (frob_commutes 48 Da 2 σ
    (CohCarrier.Gen.dia (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)))).symm
  have hHE := hecke_diamond 48 Da 2 hp hgood
  have hq := twisted_quadratic 48 Da 2 σ hp hgood hodd A hA hσ
  have hpow : (op 48 Da 2 (CohCarrier.Gen.dia (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood)))
      * frob 48 Da 2 σ) ^ (m * n) = (frob 48 Da 2 σ ^ n) ^ m := by
    rw [hEF.mul_pow, pow_mul _ m n, hEm, one_pow, one_mul, ← pow_mul, Nat.mul_comm]
  have hw' : Commute w ((op 48 Da 2 (CohCarrier.Gen.dia
      (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hgood))) * frob 48 Da 2 σ) ^ (m * n)) := by
    rw [hpow]
    exact (hw.pow_left m).symm
  exact (sep _ (hHE.symm.mul_left (frob_commutes 48 Da 2 σ _))
    ((Commute.refl _).mul_left (frob_commutes 48 Da 2 σ _))
    (hED.mul_left (frob_commutes 48 Da 2 σ _)) hq w (m * n) (Nat.mul_pos hm hn) hw').symm

local notation "H₁₁" => op 48 Da 2 (CohCarrier.Gen.T 11 (by norm_num) (by simp) (by decide))
local notation "D₅" => op 48 Da 2 (CohCarrier.Gen.dia d5)
local notation "E₁₁" => op 48 Da 2 (CohCarrier.Gen.dia u11)

/-- CONDITIONAL on `CuspTests48at11`: `⟨5⟩` is power-separated by a Frobenius at 11. -/
theorem powerSeparates_48_d5_of_cusp_tests (hc : CuspTests48at11) : PowerSeparates 48 Da d5 := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hp11 : Nat.Prime 11 := by norm_num
  have hg11 : ¬ 11 ∣ 48 := by decide
  obtain ⟨r, hr, hdia, hk⟩ := exists_eval 48 Da 2 hp11 hg11
  let t : MvPolynomial (GoodHeckeGen 48 ∅) ℤ := MvPolynomial.X (.inl ⟨11, hp11, hg11, by simp⟩)
  let x5 : MvPolynomial (GoodHeckeGen 48 ∅) ℤ := MvPolynomial.X (.inr d5)
  let x11 : MvPolynomial (GoodHeckeGen 48 ∅) ℤ := MvPolynomial.X (.inr u11)
  have ct : eval 48 Da t = heckeH gamma1_le_row23 row23_le_gamma0 11 := eval_hecke 48 Da hp11 hg11
  have c5 : eval 48 Da x5 = diamondH gamma1_le_row23 row23_le_gamma0 d5 := eval_diamond 48 Da d5
  have c11 : eval 48 Da x11 = diamondH gamma1_le_row23 row23_le_gamma0 u11 :=
    eval_diamond 48 Da u11
  have tr : ∀ z, eval 48 Da z = 0 → r z = 0 := fun z hz => hk z (eval_kernel 48 Da z hz)
  have ht : r t = H₁₁ := hr
  have hx5 : r x5 = D₅ := hdia d5
  have hx11 : r x11 = E₁₁ := hdia u11
  have E1 : r (t * (1 - x5)) = 0 := tr _ (by rw [map_mul, map_sub, map_one, ct, c5]; exact h1)
  have E2 : r ((t ^ 2 - 16) * (1 + x11) * (1 + x5)) = 0 := tr _ (by
    simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, ct, c5, c11]; exact h2)
  have E3 : r ((t ^ 2 + 8) * (1 - x11) * (1 + x5)) = 0 := tr _ (by
    simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, ct, c5, c11]; exact h3)
  have S5 : r (x5 ^ 2 - 1) = 0 := tr _ (by
    rw [map_sub, map_pow, map_one, c5,
      diamond_square 48 Da d5 (L48a.mem_Da_iff.mpr (by decide +kernel)), sub_self])
  have S11 : r (x11 ^ 2 - 1) = 0 := tr _ (by
    rw [map_sub, map_pow, map_one, c11,
      diamond_square 48 Da u11 (L48a.mem_Da_iff.mpr (by decide +kernel)), sub_self])
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, ht, hx5, hx11] at E1 E2 E3 S5 S11
  have hε : D₅ ^ 2 = 1 := sub_eq_zero.mp S5
  have hE : E₁₁ ^ 2 = 1 := sub_eq_zero.mp S11
  have hHD : Commute H₁₁ D₅ := by
    have h := (Commute.all t x5).map r; rwa [ht, hx5] at h
  have hHE : Commute H₁₁ E₁₁ := by
    have h := (Commute.all t x11).map r; rwa [ht, hx11] at h
  have hDE : Commute D₅ E₁₁ := by
    have h := (Commute.all x5 x11).map r; rwa [hx5, hx11] at h
  refine powerSeparates_of_frobenius_sep' d5 hp11 hg11 (by decide) (m := 2) two_pos hE ?_
  intro G hGH hGE hGD hq w k hk hw
  rw [Nat.cast_ofNat] at hq
  exact Sep48.commute_of_three_involutions G H₁₁ D₅ E₁₁ w hGH hGD hGE hHD hHE hDE hq hε hE
    E1 E2 E3 hk hw

/-- The deck group `(ℤ/48)ˣ / Da` is generated by `⟨13⟩` and `⟨5⟩`. -/
theorem top_le_sup : (⊤ : Subgroup (ZMod 48)ˣ) ≤ Da ⊔ Subgroup.closure {d13, d5} := by
  intro e _
  have key : ∀ e : (ZMod 48)ˣ, (e : ZMod 48) ∈ L48a.S23 ∨
      ((e * d13 : (ZMod 48)ˣ) : ZMod 48) ∈ L48a.S23 ∨
      ((e * d5 : (ZMod 48)ˣ) : ZMod 48) ∈ L48a.S23 ∨
      ((e * d13 * d5 : (ZMod 48)ˣ) : ZMod 48) ∈ L48a.S23 := by decide +kernel
  have h13 : d13 ∈ Da ⊔ Subgroup.closure ({d13, d5} : Set (ZMod 48)ˣ) :=
    Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
  have h5 : d5 ∈ Da ⊔ Subgroup.closure ({d13, d5} : Set (ZMod 48)ˣ) :=
    Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
  have hDa : ∀ x : (ZMod 48)ˣ, (x : ZMod 48) ∈ L48a.S23 →
      x ∈ Da ⊔ Subgroup.closure ({d13, d5} : Set (ZMod 48)ˣ) :=
    fun x hx => Subgroup.mem_sup_left (L48a.mem_Da_iff.mpr hx)
  rcases key e with h | h | h | h
  · exact hDa e h
  · simpa using Subgroup.mul_mem _ (hDa _ h) (Subgroup.inv_mem _ h13)
  · simpa using Subgroup.mul_mem _ (hDa _ h) (Subgroup.inv_mem _ h5)
  · simpa [mul_assoc] using Subgroup.mul_mem _ (Subgroup.mul_mem _ (hDa _ h)
      (Subgroup.inv_mem _ h5)) (Subgroup.inv_mem _ h13)

theorem two_le_genusFF_top : 2 ≤ genusFF Qbar (xHFunctionFieldBar 48 ⊤) := by
  rw [genusFF_eq_analyticGenus 48 ⊤, Paper60.X0Aut.X0_48_full_aut.1]
  decide

theorem Da_lt_top : Da < ⊤ :=
  lt_top_iff_ne_top.mpr fun h => d5_not_mem_Da (h ▸ Subgroup.mem_top d5)

/-- **Lemma 8.2(a) at level 48 in the paper's form** (`Δ' = (ℤ/48)ˣ`, `S` a model of `X₀(48)`),
CONDITIONAL on the three T₁₁ cusp-form identities `CuspTests48at11`. -/
theorem lemma82_48_paper_of_cusp_tests (hc : CuspTests48at11)
    {κ : CyclotomicField 48 ℚ →ₐ[ℚ] Qbar} (R : RationalCurve 48 Da κ) (S : RationalCurve 48 ⊤ κ)
    (ι : Qbar →ₐ[ℚ] ℂ) : DescentConclusion (le_top : Da ≤ ⊤) R S ι :=
  lemma82 Da_lt_top R S L48a.neg_one_mem_Da ι two_le_genusFF_top
    (Or.inl (crossVanishes_of_powerSeparates_set R top_le_sup fun d hd => by
      rcases hd with rfl | hd
      · exact Level48.powerSeparates_d13
      · rw [Set.mem_singleton_iff.mp hd]; exact powerSeparates_48_d5_of_cusp_tests hc))

/-- All automorphisms of `X_Da(48)` are modular, through Lemma 8.2(a) over `X₀(48)`
(downstairs: `X0Aut.X0_48_fourier_full_aut`, X₀(48)-specific) — CONDITIONAL on `CuspTests48at11`. -/
theorem modular_48_paper_of_cusp_tests (hc : CuspTests48at11)
    (κ : CyclotomicField 48 ℚ →ₐ[ℚ] Qbar) (R : RationalCurve 48 Da κ) (ι : Qbar →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u := by
  obtain ⟨S⟩ := rationalCurve_nonempty 48 (⊤ : Subgroup (ZMod 48)ˣ) κ
  exact (lemma82_48_paper_of_cusp_tests hc R S ι).2.2
    fun v => (Paper60.X0Aut.X0_48_fourier_full_aut ι).2.2 (SectionThree.pull S v)

end Paper60.Lemma82.Level48Paper

#print axioms Paper60.Lemma82.Level48Paper.powerSeparates_of_frobenius_sep'
#print axioms Paper60.Lemma82.Level48Paper.powerSeparates_48_d5_of_cusp_tests
#print axioms Paper60.Lemma82.Level48Paper.top_le_sup
#print axioms Paper60.Lemma82.Level48Paper.lemma82_48_paper_of_cusp_tests
#print axioms Paper60.Lemma82.Level48Paper.modular_48_paper_of_cusp_tests
