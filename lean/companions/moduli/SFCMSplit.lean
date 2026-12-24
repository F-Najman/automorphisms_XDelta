import SFCMThird

/-! # SFCMSplit: the refined count of forms with CM by `ℚ(√-3)` (s2)

`dim S₂(N, χ)^{CM by ℚ(√-3)} = ∑_𝔣 σ₀(N / (3 N𝔣)) · #{primitive Hecke characters of conductor 𝔣}` and, by
`count_with_units`, each conductor contributes `h(-3) · #{allowed and compatible finite parts}`. We split the
conductors by their exponent at `2` (`2 ∣ N`):
* `T`: `𝔣 ⊆ (4)` — a third (`thrice`);
* `Z`: `𝔣 ∣ (√-3)` — nothing (`zero_of_mem`);
* the rest — a half (`twice_real`, `χ⁻¹ = χ`).
The result `six_dim_three` is a bound by three filtered local–global products. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.SFCM
open NumberField Ideal Paper60.CMBridgeWork Paper60.CMBridgeWork.IdealCharacters
open Paper60.CMBridgeWork.DimensionBridge TauCeti Paper60.OggPort
open scoped NumberField

noncomputable section

/-- Conductors divisible by `4`. -/
def QT (p : ℕ) (f : ℕ × ℕ) : Prop := p = 2 → 2 ≤ f.1
/-- Conductors not divisible by `4`. -/
def QH (p : ℕ) (f : ℕ × ℕ) : Prop := p = 2 → f.1 ≤ 1
/-- Conductors dividing `(√-3)`. -/
def QZ (p : ℕ) (f : ℕ × ℕ) : Prop := (p = 3 → f.1 ≤ 1) ∧ (p ≠ 3 → f = (0, 0))

instance (p : ℕ) (f : ℕ × ℕ) : Decidable (QT p f) := by unfold QT; infer_instance
instance (p : ℕ) (f : ℕ × ℕ) : Decidable (QH p f) := by unfold QH; infer_instance
instance (p : ℕ) (f : ℕ × ℕ) : Decidable (QZ p f) := by unfold QZ; infer_instance

/-- The local factor `E_p(D, χ)` of Prop. 6.3 restricted to local conductors satisfying `Q`. -/
def EQ (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (N D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ)
    (p : ℕ) : ℤ :=
  ∑ f ∈ localIdeals (N.factorization p) (D.factorization p) (splitType D p),
    if Q p f then eLocal p (splitType D p) (condExp N D χ p) f *
      ((N.factorization p - D.factorization p - normExp (splitType D p) f + 1 : ℕ) : ℤ) else 0

variable {N : ℕ} [NeZero N]

/-- Filtered local–global factorization. -/
theorem filtered (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] {D : ℕ} (hDN : D ∣ N)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    ∑ a ∈ tuples N D, (if ∀ p : PF N, Q p (a p) then
      ((N / (D * idealNorm N D a)).divisors.card : ℤ) *
        ∏ p : PF N, eLocal p (splitType D p) (condExp N D χ p) (a p) else 0) =
    ∏ p ∈ N.primeFactors, EQ Q N D χ p := by
  classical
  have hN : N ≠ 0 := NeZero.ne N
  rw [← Finset.prod_coe_sort N.primeFactors]
  unfold EQ
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies]
  split_ifs
  · rw [card_divisors_div_eq_prod hN hDN ha, Finset.prod_mul_distrib, Nat.cast_prod, mul_comm]
  · rfl

theorem two_mem_pf (h2N : 2 ∣ N) : 2 ∈ N.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2N, NeZero.ne N⟩

theorem splitType_three_two : splitType 3 2 = .inert := by
  unfold splitType
  have : kroneckerSym (-((3 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = -1 := by
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, kroneckerSym_two_right]; rfl
  rw [this]; decide

theorem splitType_three_three : splitType 3 3 = .ram := by
  unfold splitType
  have : kroneckerSym (-((3 : ℕ) : ℤ)) ((3 : ℕ) : ℤ) = 0 := by
    rw [TauCeti.kroneckerSym_eq_zero_iff]; decide
  rw [this]; decide

theorem kind_three_two : kind 3 2 = .inert := by
  unfold kind; rw [splitType_three_two]

theorem kind_three_three : kind 3 3 = .ram := by
  unfold kind; rw [splitType_three_three]

variable {K : Type} [Field K] [NumberField K]

theorem global_le_four (S : Shapes K N 3) {a : PF N → ℕ × ℕ} (p2 : PF N) (hp2 : (p2 : ℕ) = 2)
    (ha : 2 ≤ (a p2).1) : globalIdeal S a ≤ span {(4 : 𝓞 K)} := by
  refine (iInf_le _ p2).trans ?_
  have hm : maxIndex 2 (kind 3 (p2 : ℕ)) = (2, 0) := by rw [hp2, kind_three_two]; rfl
  have hb := (S p2).base 2
  rw [hm] at hb
  calc (S p2).J (a p2) ≤ (S p2).J (2, 0) := (S p2).anti (Prod.mk_le_mk.mpr ⟨ha, Nat.zero_le _⟩)
    _ = span {((p2 : ℕ) : 𝓞 K) ^ 2} := hb
    _ = span {(4 : 𝓞 K)} := by rw [hp2]; norm_num

theorem zeta_mem_three (S : Shapes K N 3) {z : 𝓞 K} (hz : z ^ 2 + z + 1 = 0) (p : PF N)
    (hp : (p : ℕ) = 3) : z - 1 ∈ (S p).J (1, 0) := by
  have hk : kind 3 (p : ℕ) = .ram := by rw [hp, kind_three_three]
  have hm : maxIndex 1 (kind 3 (p : ℕ)) = (2, 0) := by rw [hk]; rfl
  have hb := (S p).base 1
  rw [hm] at hb
  have hsq : (z - 1) ^ 2 ∈ (S p).J (1, 0) := by
    refine (S p).anti (show ((1, 0) : ℕ × ℕ) ≤ (2, 0) from Prod.mk_le_mk.mpr ⟨by norm_num, le_refl 0⟩) ?_
    rw [hb, hp]
    refine mem_span_singleton'.mpr ⟨-z, ?_⟩
    push_cast
    linear_combination -hz
  have hn : LocalCharacterCount.normExp (kind 3 (p : ℕ)) (1, 0) = 1 := by rw [hk]; rfl
  have hnorm := (S p).norm (1, 0) (Or.inr rfl)
  rw [hn, pow_one] at hnorm
  have hnorm' : absNorm ((S p).J (1, 0)) = 3 := hnorm.trans hp
  have hprime : ((S p).J (1, 0)).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [hnorm']; exact Nat.prime_three)
  exact hprime.mem_of_pow_mem 2 hsq

theorem zeta_mem_global (S : Shapes K N 3) {z : 𝓞 K} (hz : z ^ 2 + z + 1 = 0)
    {a : PF N → ℕ × ℕ} (ha : a ∈ tuples N 3) (hZ : ∀ p : PF N, QZ p (a p)) :
    z - 1 ∈ globalIdeal S a := by
  refine Submodule.mem_iInf _ |>.mpr fun p => ?_
  by_cases hp : (p : ℕ) = 3
  · have hloc := (tuple_iff.mp ha p).1
    have hk : kind 3 (p : ℕ) = .ram := by rw [hp, kind_three_three]
    have h2 : (a p).2 = 0 := hloc.resolve_left (by rw [hk]; decide)
    have hle : a p ≤ (1, 0) := Prod.mk_le_mk.mpr ⟨(hZ p).1 hp, by rw [h2]⟩
    exact (S p).anti hle (zeta_mem_three S hz p hp)
  · have h0 : a p = (0, 0) := (hZ p).2 hp
    have hm : maxIndex 0 (kind 3 (p : ℕ)) = (0, 0) := by
      cases kind 3 (p : ℕ) <;> rfl
    have hb := (S p).base 0
    rw [hm] at hb
    rw [h0, hb, pow_zero, span_singleton_one]
    exact Submodule.mem_top

/-- **Reindexing** the degeneracy sum by conductors. -/
theorem finrank_eq_sum_tuples {D : ℕ} (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (S : Shapes K N D) (hDN : D ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) :
    (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) =
      ∑ a ∈ tuples N D, ((N / (D * idealNorm N D a)).divisors.card : ℤ) *
        (Nat.card (AtConductor σ (globalIdeal S a) D χ) : ℤ) := by
  classical
  have hN : N ≠ 0 := NeZero.ne N
  have hD : D ≠ 0 := fun h ↦ hN (Nat.eq_zero_of_zero_dvd (h ▸ hDN))
  rw [natCast_finrank_cmSubspaceBy]
  have eq (M : {M : ℕ+ // (M : ℕ) ∣ N}) : (cmCount N χ D M.val : ℤ) =
      ∑ a ∈ tuples N D, if D * idealNorm N D a = M.val then
        (Nat.card (AtConductor σ (globalIdeal S a) D χ) : ℤ) else 0 := by
    erw [cmCount_eq, CMThetaForms.card_cmNewforms_eq hK hd (Ribet.heckeRibet σ hK hd) χ M.val M.2,
      decompose S σ χ M.2]
    rw [← Finset.sum_filter]
    exact Finset.sum_coe_sort _ (fun a => (Nat.card (AtConductor σ (globalIdeal S a) D χ) : ℤ))
  simp_rw [eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hK' := dvd_of_mem_tuples hN hDN ha
  have hKpos : 0 < D * idealNorm N D a :=
    Nat.pos_of_ne_zero (mul_ne_zero hD (idealNorm_ne_zero N D a))
  rw [Finset.sum_eq_single ⟨⟨D * idealNorm N D a, hKpos⟩, hK'⟩]
  · simp only [PNat.mk_coe, ite_true]
  · intro M _ hM
    have hne : D * idealNorm N D a ≠ (M.val : ℕ) := fun h ↦
      hM (Subtype.ext (PNat.eq (by simpa using h.symm)))
    simp [hne]
  · simp

/-- **The refined count at discriminant −3** (`2 ∣ N`, `3 ∣ N`, `χ` even and real). -/
theorem six_dim_three (h2N : 2 ∣ N) (h3N : 3 ∣ N) (hD3 : Int.IsFundamentalDiscr (-((3 : ℕ) : ℤ)))
    (χ : (ZMod N)ˣ →* ℂˣ) (hχ : χ⁻¹ = χ) :
    6 * (Module.finrank ℂ (cmSubspaceBy N χ 3) : ℤ) ≤ classNum 3 *
      (2 * ∏ p ∈ N.primeFactors, EQ QT N 3 χ p + 3 * ∏ p ∈ N.primeFactors, EQ QH N 3 χ p -
        3 * ∏ p ∈ N.primeFactors, EQ QZ N 3 χ p) := by
  classical
  obtain ⟨K, _, _, σ, hK, hd⟩ := quadratic_field hD3
  obtain ⟨z, hz⟩ := exists_zeta hK hd
  let S : Shapes K N 3 := fun p =>
    Classical.choice (quadratic_shape hK hd (Nat.prime_of_mem_primeFactors p.property))
  have hN : N ≠ 0 := NeZero.ne N
  have hnum : classNumber K = classNum 3 :=
    TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hd
  let p2 : PF N := ⟨2, two_mem_pf h2N⟩
  let P : (PF N → ℕ × ℕ) → ℤ := fun a =>
    ∏ p : PF N, eLocal p (splitType 3 p) (condExp N 3 χ p) (a p)
  let W : (PF N → ℕ × ℕ) → ℤ := fun a => ((N / (3 * idealNorm N 3 a)).divisors.card : ℤ)
  have ind (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (a : PF N → ℕ × ℕ) :
      (if ∀ p : PF N, Q p (a p) then W a * P a else 0) =
        (if ∀ p : PF N, Q p (a p) then (1 : ℤ) else 0) * (W a * P a) := by
    split_ifs <;> simp
  have key : ∀ a ∈ tuples N 3, 6 * (W a * (Nat.card (AtConductor σ (globalIdeal S a) 3 χ) : ℤ)) ≤
      classNum 3 * (2 * (if ∀ p : PF N, QT p (a p) then W a * P a else 0) +
        3 * (if ∀ p : PF N, QH p (a p) then W a * P a else 0) -
        3 * (if ∀ p : PF N, QZ p (a p) then W a * P a else 0)) := by
    intro a ha
    have h : absNorm (globalIdeal S a) ∣ N := by
      rw [norm_tuple S ha]
      exact dvd_of_mul_left_dvd (dvd_of_mem_tuples hN h3N ha)
    have hf0 := tuple_ne_zero S ha
    have hW : 0 ≤ W a := by positivity
    have hA : (Nat.card (Allowed h 3 χ) : ℤ) = P a := local_product S ha hD3 h3N h χ
    rw [count_with_units hf0 h hD3 h3N χ, hnum, ind QT, ind QH, ind QZ, ← hA]
    set C := Nat.card {ρ : Allowed h 3 χ // Compatible σ ρ.val}
    set A := Nat.card (Allowed h 3 χ)
    have hc0 : (0 : ℤ) ≤ classNum 3 := by positivity
    by_cases hT : 2 ≤ (a p2).1
    · have hT' : ∀ p : PF N, QT p (a p) := fun p hp => by
        have : p = p2 := Subtype.ext hp
        rw [this]; exact hT
      have hH' : ¬ ∀ p : PF N, QH p (a p) := fun hh => by
        have := hh p2 rfl
        omega
      have hZ' : ¬ ∀ p : PF N, QZ p (a p) := fun hh => by
        have := (hh p2).2 (by have : (p2 : ℕ) = 2 := rfl; omega)
        rw [this] at hT
        simp at hT
      rw [if_pos hT', if_neg hH', if_neg hZ']
      have h3 := thrice (D := 3) σ hK hd h2N hf0 (global_le_four S p2 rfl hT) h χ
      have h3' : (3 * C : ℤ) ≤ A := by exact_mod_cast h3
      have hp := mul_nonneg (mul_nonneg hc0 hW) (sub_nonneg.mpr h3')
      push_cast
      nlinarith [hp]
    · have hH' : ∀ p : PF N, QH p (a p) := fun p hp => by
        have : p = p2 := Subtype.ext hp
        rw [this]; omega
      have hT' : ¬ ∀ p : PF N, QT p (a p) := fun hh => hT (hh p2 rfl)
      rw [if_neg hT', if_pos hH']
      by_cases hZ : ∀ p : PF N, QZ p (a p)
      · rw [if_pos hZ]
        have h0 := zero_of_mem (D := 3) σ hz (zeta_mem_global S hz ha hZ) h χ
        have hC0 : C = 0 := h0
        rw [hC0]
        simp
      · rw [if_neg hZ]
        have h2 := twice_real (D := 3) σ (zetaUnit hz) (arch_ne_inv σ hz) hD3 h3N hf0 h χ hχ
        have h2' : (2 * C : ℤ) ≤ A := by exact_mod_cast h2
        have hp := mul_nonneg (mul_nonneg hc0 hW) (sub_nonneg.mpr h2')
        push_cast
        nlinarith [hp]
  rw [finrank_eq_sum_tuples σ hK hd S h3N χ, Finset.mul_sum]
  refine (Finset.sum_le_sum fun a ha => key a ha).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, filtered QT h3N χ, filtered QH h3N χ, filtered QZ h3N χ]

#print axioms six_dim_three

end

end Paper60.SFCM
