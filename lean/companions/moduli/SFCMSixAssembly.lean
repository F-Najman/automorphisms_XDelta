import SFCMSix
import SFCMEval

/-! # SFCMSixAssembly: the refined `D = -3` count with the conductor `(6)` (s2)

As `SFCMSplit.six_dim_three`, with one more class of conductors: `𝔣 = (6)` (`QS`), where at most one
finite part is compatible (`SFCMSix.unique_six`). For `N = 2^a 3^b` with `5 ∤ N`:
`12 · dim S₂(N,χ)^{CM by ℚ(√-3)} ≤ h(-3) (4∏E^T + 6∏E^H − 6∏E^Z − 6∏E^S + 12∏E₁^S)`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Paper60.SFCM
open NumberField Ideal Paper60.CMBridgeWork Paper60.CMBridgeWork.IdealCharacters
open Paper60.CMBridgeWork.DimensionBridge TauCeti Paper60.OggPort Paper60.OggPort.Scan
open Paper60.FullScanWork.Fac69 Paper60.FullScanWork.Check69 Paper60.FullScanWork.Disc69
open Paper60.FullScanSpec
open scoped NumberField

/-- The conductor `(6) = (2)(√-3)^2`. -/
def QS (p : ℕ) (f : ℕ × ℕ) : Prop :=
  (p = 2 → f = (1, 0)) ∧ (p = 3 → f = (2, 0)) ∧ (p ≠ 2 → p ≠ 3 → f = (0, 0))

instance (p : ℕ) (f : ℕ × ℕ) : Decidable (QS p f) := by unfold QS; infer_instance

/-- Filtered local factor with weight one (counts degeneracy copies only). -/
def EQ1 (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (N D : ℕ) (p : ℕ) : ℤ :=
  ∑ f ∈ localIdeals (N.factorization p) (D.factorization p) (splitType D p),
    if Q p f then ((N.factorization p - D.factorization p - normExp (splitType D p) f + 1 : ℕ) : ℤ)
    else 0

variable {N : ℕ} [NeZero N]

theorem filtered1 (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] {D : ℕ} (hDN : D ∣ N) :
    ∑ a ∈ tuples N D, (if ∀ p : PF N, Q p (a p) then
      ((N / (D * idealNorm N D a)).divisors.card : ℤ) else 0) =
    ∏ p ∈ N.primeFactors, EQ1 Q N D p := by
  classical
  have hN : N ≠ 0 := NeZero.ne N
  rw [← Finset.prod_coe_sort N.primeFactors]
  unfold EQ1
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies]
  split_ifs
  · rw [card_divisors_div_eq_prod hN hDN ha, Nat.cast_prod]
  · rfl

variable {K : Type} [Field K] [NumberField K]

/-- The shape data at `2` and `3` needed for `unique_six`. -/
theorem six_data (S : Shapes K N 3) {z : 𝓞 K} (hz : z ^ 2 + z + 1 = 0) (p2 p3 : PF N)
    (hp2 : (p2 : ℕ) = 2) (hp3 : (p3 : ℕ) = 3) :
    (S p2).J (1, 0) = span {(2 : 𝓞 K)} ∧ (S p3).J (2, 0) = span {(3 : 𝓞 K)} ∧
    Nat.card (𝓞 K ⧸ span {(2 : 𝓞 K)})ˣ = 3 ∧ Nat.card (𝓞 K ⧸ span {(3 : 𝓞 K)})ˣ = 6 ∧
    z - 1 ∈ (S p3).J (1, 0) ∧ span {(3 : 𝓞 K)} ≤ (S p3).J (1, 0) ∧
    Nat.card (𝓞 K ⧸ (S p3).J (1, 0))ˣ = 2 ∧ (2 : 𝓞 K) ∉ (S p3).J (1, 0) := by
  have hk2 : kind 3 (p2 : ℕ) = .inert := by rw [hp2, kind_three_two]
  have hk3 : kind 3 (p3 : ℕ) = .ram := by rw [hp3, kind_three_three]
  have hJ2 : (S p2).J (1, 0) = span {(2 : 𝓞 K)} := by
    have hm : maxIndex 1 (kind 3 (p2 : ℕ)) = (1, 0) := by rw [hk2]; rfl
    have hb := (S p2).base 1
    rw [hm] at hb
    rw [hb, hp2]; norm_num
  have hJ3 : (S p3).J (2, 0) = span {(3 : 𝓞 K)} := by
    have hm : maxIndex 1 (kind 3 (p3 : ℕ)) = (2, 0) := by rw [hk3]; rfl
    have hb := (S p3).base 1
    rw [hm] at hb
    rw [hb, hp3]; norm_num
  have hc2 : Nat.card (𝓞 K ⧸ span {(2 : 𝓞 K)})ˣ = 3 := by
    have hu := (S p2).units (1, 0) (Or.inr rfl)
    have hv : LocalCharacterCount.unitIndex (p2 : ℕ) (kind 3 (p2 : ℕ)) (1, 0) = 3 := by rw [hk2, hp2]; rfl
    rw [hv, hJ2] at hu
    exact hu
  have hc3 : Nat.card (𝓞 K ⧸ span {(3 : 𝓞 K)})ˣ = 6 := by
    have hu := (S p3).units (2, 0) (Or.inr rfl)
    have hv : LocalCharacterCount.unitIndex (p3 : ℕ) (kind 3 (p3 : ℕ)) (2, 0) = 6 := by rw [hk3, hp3]; rfl
    rw [hv, hJ3] at hu
    exact hu
  have hcP : Nat.card (𝓞 K ⧸ (S p3).J (1, 0))ˣ = 2 := by
    have hu := (S p3).units (1, 0) (Or.inr rfl)
    have hv : LocalCharacterCount.unitIndex (p3 : ℕ) (kind 3 (p3 : ℕ)) (1, 0) = 2 := by rw [hk3, hp3]; rfl
    rw [hv] at hu
    exact hu
  have h3P : span {(3 : 𝓞 K)} ≤ (S p3).J (1, 0) := by
    rw [← hJ3]
    exact (S p3).anti (Prod.mk_le_mk.mpr ⟨by norm_num, le_refl 0⟩)
  have h2P : (2 : 𝓞 K) ∉ (S p3).J (1, 0) := by
    intro h2
    have h1 : (1 : 𝓞 K) ∈ (S p3).J (1, 0) := by
      have : (1 : 𝓞 K) = 3 - 2 := by norm_num
      rw [this]
      exact Submodule.sub_mem _ (h3P (mem_span_singleton_self _)) h2
    have htop := (Ideal.eq_top_iff_one _).mpr h1
    have hn := (S p3).norm (1, 0) (Or.inr rfl)
    have hv : LocalCharacterCount.normExp (kind 3 (p3 : ℕ)) (1, 0) = 1 := by rw [hk3]; rfl
    rw [hv, htop, absNorm_top, hp3] at hn
    norm_num at hn
  exact ⟨hJ2, hJ3, hc2, hc3, zeta_mem_three S hz p3 hp3, h3P, hcP, h2P⟩

/-- **The refined `D = -3` count with the conductor `(6)`.** -/
theorem twelve_dim_three (h2N : 2 ∣ N) (h3N : 3 ∣ N)
    (hD3 : Int.IsFundamentalDiscr (-((3 : ℕ) : ℤ))) (hN23 : ∀ p ∈ N.primeFactors, p = 2 ∨ p = 3)
    (h5 : Nat.Coprime 5 N) (χ : (ZMod N)ˣ →* ℂˣ) (hχ : χ⁻¹ = χ) :
    12 * (Module.finrank ℂ (cmSubspaceBy N χ 3) : ℤ) ≤ classNum 3 *
      (4 * ∏ p ∈ N.primeFactors, EQ QT N 3 χ p + 6 * ∏ p ∈ N.primeFactors, EQ QH N 3 χ p -
        6 * ∏ p ∈ N.primeFactors, EQ QZ N 3 χ p - 6 * ∏ p ∈ N.primeFactors, EQ QS N 3 χ p +
        12 * ∏ p ∈ N.primeFactors, EQ1 QS N 3 p) := by
  classical
  obtain ⟨K, _, _, σ, hK, hd⟩ := quadratic_field hD3
  obtain ⟨z, hz⟩ := exists_zeta hK hd
  let S : Shapes K N 3 := fun p =>
    Classical.choice (quadratic_shape hK hd (Nat.prime_of_mem_primeFactors p.property))
  have hN : N ≠ 0 := NeZero.ne N
  have hnum : classNumber K = classNum 3 :=
    TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hd
  let p2 : PF N := ⟨2, two_mem_pf h2N⟩
  let p3 : PF N := ⟨3, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3N, hN⟩⟩
  obtain ⟨hJ2, hJ3, hc2, hc3, hzP, h3P, hcP, h2P⟩ := six_data S hz p2 p3 rfl rfl
  let v5 : (ZMod N)ˣ := ZMod.unitOfCoprime 5 h5
  have hv5 : (v5 : ZMod N) = 5 := by simp [v5]
  have usix : ∀ (g : Ideal (𝓞 K)) (_ : g = span {(2 : 𝓞 K)} ⊓ span {(3 : 𝓞 K)})
      (h : absNorm g ∣ N), Nat.card {ρ : Allowed h 3 χ // Compatible σ ρ.val} ≤ 1 := by
    rintro g rfl h
    exact unique_six σ hz _ hzP h3P hcP h2P hc2 hc3 h χ v5 hv5
  let P : (PF N → ℕ × ℕ) → ℤ := fun a =>
    ∏ p : PF N, eLocal p (splitType 3 p) (condExp N 3 χ p) (a p)
  let W : (PF N → ℕ × ℕ) → ℤ := fun a => ((N / (3 * idealNorm N 3 a)).divisors.card : ℤ)
  have ind (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (a : PF N → ℕ × ℕ) :
      (if ∀ p : PF N, Q p (a p) then W a * P a else 0) =
        (if ∀ p : PF N, Q p (a p) then (1 : ℤ) else 0) * (W a * P a) := by
    split_ifs <;> simp
  have ind1 (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (a : PF N → ℕ × ℕ) :
      (if ∀ p : PF N, Q p (a p) then W a else 0) =
        (if ∀ p : PF N, Q p (a p) then (1 : ℤ) else 0) * W a := by
    split_ifs <;> simp
  have key : ∀ a ∈ tuples N 3, 12 * (W a * (Nat.card (AtConductor σ (globalIdeal S a) 3 χ) : ℤ)) ≤
      classNum 3 * (4 * (if ∀ p : PF N, QT p (a p) then W a * P a else 0) +
        6 * (if ∀ p : PF N, QH p (a p) then W a * P a else 0) -
        6 * (if ∀ p : PF N, QZ p (a p) then W a * P a else 0) -
        6 * (if ∀ p : PF N, QS p (a p) then W a * P a else 0) +
        12 * (if ∀ p : PF N, QS p (a p) then W a else 0)) := by
    intro a ha
    have h : absNorm (globalIdeal S a) ∣ N := by
      rw [norm_tuple S ha]
      exact dvd_of_mul_left_dvd (dvd_of_mem_tuples hN h3N ha)
    have hf0 := tuple_ne_zero S ha
    have hW : 0 ≤ W a := by positivity
    have hA : (Nat.card (Allowed h 3 χ) : ℤ) = P a := local_product S ha hD3 h3N h χ
    rw [count_with_units hf0 h hD3 h3N χ, hnum, ind QT, ind QH, ind QZ, ind QS, ind1 QS, ← hA]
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
      have hS' : ¬ ∀ p : PF N, QS p (a p) := fun hh => by
        have := (hh p2).1 rfl
        rw [this] at hT
        simp at hT
      rw [if_pos hT', if_neg hH', if_neg hZ', if_neg hS']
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
      · have hS' : ¬ ∀ p : PF N, QS p (a p) := fun hh => by
          have h1 := (hh p2).1 rfl
          have h2 := (hZ p2).2 (by have : (p2 : ℕ) = 2 := rfl; omega)
          rw [h1] at h2
          simp at h2
        rw [if_pos hZ, if_neg hS']
        have h0 := zero_of_mem (D := 3) σ hz (zeta_mem_global S hz ha hZ) h χ
        have hC0 : C = 0 := h0
        rw [hC0]
        simp
      · rw [if_neg hZ]
        by_cases hS : ∀ p : PF N, QS p (a p)
        · rw [if_pos hS]
          have hg : globalIdeal S a = span {(2 : 𝓞 K)} ⊓ span {(3 : 𝓞 K)} := by
            apply le_antisymm
            · refine le_inf ((iInf_le _ p2).trans ?_) ((iInf_le _ p3).trans ?_)
              · rw [(hS p2).1 rfl, hJ2]
              · rw [(hS p3).2.1 rfl, hJ3]
            · refine le_iInf fun p => ?_
              rcases hN23 p p.property with hp | hp
              · have : p = p2 := Subtype.ext hp
                rw [this, (hS p2).1 rfl, hJ2]
                exact inf_le_left
              · have : p = p3 := Subtype.ext hp
                rw [this, (hS p3).2.1 rfl, hJ3]
                exact inf_le_right
          have h1 := usix _ hg h
          have h1' : (C : ℤ) ≤ 1 := by exact_mod_cast h1
          have hp := mul_nonneg (mul_nonneg hc0 hW) (sub_nonneg.mpr h1')
          push_cast
          nlinarith [hp]
        · rw [if_neg hS]
          have h2 := twice_real (D := 3) σ (zetaUnit hz) (arch_ne_inv σ hz) hD3 h3N hf0 h χ hχ
          have h2' : (2 * C : ℤ) ≤ A := by exact_mod_cast h2
          have hp := mul_nonneg (mul_nonneg hc0 hW) (sub_nonneg.mpr h2')
          push_cast
          nlinarith [hp]
  rw [finrank_eq_sum_tuples σ hK hd S h3N χ, Finset.mul_sum]
  refine (Finset.sum_le_sum fun a ha => key a ha).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    filtered QT h3N χ, filtered QH h3N χ, filtered QZ h3N χ, filtered QS h3N χ, filtered1 QS h3N]

#print axioms twelve_dim_three

/-! ## Computable version -/

def EQ1c (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (p e δ : ℕ) (t : LocalSplit) : ℤ :=
  ∑ f ∈ localIdeals e δ t, if Q p f then ((e - δ - normExp t f + 1 : ℕ) : ℤ) else 0

def refEval1 (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)] (fs : List (ℕ × ℕ)) : ℤ :=
  (fs.map fun pe => EQ1c Q pe.1 pe.2 (delta3 pe.1) (split3 pe.1)).prod

def ref3s (fs : List (ℕ × ℕ)) (cs : List ℕ) : ℤ :=
  ((FullScanWork.ClassFast.hcl 3 : ℤ) *
    (4 * refEval QT fs cs + 6 * refEval QH fs cs - 6 * refEval QZ fs cs - 6 * refEval QS fs cs +
      12 * refEval1 QS fs)) / 12

def refScore6 (n : ℕ) (fs : List (ℕ × ℕ)) (cs : List ℕ) : ℤ :=
  ((discGen n fs).map fun D => if D = 3 then ref3s fs cs else unitTerm fs cs D).sum

theorem prod_EQ1 (Q : ℕ → ℕ × ℕ → Prop) [∀ p f, Decidable (Q p f)]
    {fs : List (ℕ × ℕ)} (h : FacOK N fs) (hfs : ∀ pe ∈ fs, pe.1 = 2 ∨ pe.1 = 3) :
    ∏ p ∈ N.primeFactors, EQ1 Q N 3 p = refEval1 Q fs := by
  have h23 : ∀ p ∈ N.primeFactors, p = 2 ∨ p = 3 := by
    intro p hp
    rw [h.primeFactors, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨pe, hpe, rfl⟩ := hp
    exact hfs pe hpe
  have he : ∀ p ∈ N.primeFactors, EQ1 Q N 3 p = EQ1c Q p (N.factorization p) (delta3 p) (split3 p) := by
    intro p hp
    have hδ : (3 : ℕ).factorization p = delta3 p := by
      rcases h23 p hp with rfl | rfl
      · simp only [delta3]
        exact Nat.factorization_eq_zero_of_not_dvd (by decide)
      · simp only [delta3, if_true]
        exact Nat.prime_three.factorization_self
    have ht : splitType 3 p = split3 p := by
      rcases h23 p hp with rfl | rfl
      · exact splitType_three_two
      · exact splitType_three_three
    unfold EQ1 EQ1c
    rw [hδ, ht]
  rw [Finset.prod_congr rfl he, fac_prod h (fun p e => EQ1c Q p e (delta3 p) (split3 p)), refEval1]

/-- **The refined bound with the conductor `(6)`**, for a real even character modulo `N = 2^a 3^b`, `a, b ≥ 1`. -/
theorem finrank_le_refScore6 (χ : (ZMod N)ˣ →* ℂˣ) (he : IsEvenChar χ) (hχ : χ⁻¹ = χ)
    (hn : N ≤ 10^7) {fs : List (ℕ × ℕ)} (h : FacOK N fs) (hnd : (discGen N fs).Nodup)
    (hfs : ∀ pe ∈ fs, pe.1 = 2 ∨ pe.1 = 3) (h2N : 2 ∣ N) (h3g : 3 ∈ discGen N fs)
    (h5 : Nat.Coprime 5 N) :
    (Module.finrank ℂ (cmSubspace N χ) : ℤ) ≤ refScore6 N fs (typesOf fs χ) := by
  classical
  obtain ⟨h3d, hD3⟩ := (disc_mem h 3).mpr h3g
  have h3N : 3 ∣ N := Nat.dvd_of_mem_divisors h3d
  have h3s : 3 ∈ CMBridgeWork.EvenCharacterTypes.discSet N := by
    rw [BridgeAssembly.discSet_EC, mem_discSet]
    exact ⟨⟨h3N, NeZero.ne N⟩, hD3⟩
  have hN23 : ∀ p ∈ N.primeFactors, p = 2 ∨ p = 3 := by
    intro p hp
    rw [h.primeFactors, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨pe, hpe, rfl⟩ := hp
    exact hfs pe hpe
  have hd : discSet N = (discGen N fs).toFinset := by
    ext D
    rw [mem_discSet, List.mem_toFinset, ← disc_mem h, Nat.mem_divisors]
  rw [refScore6, ← List.sum_toFinset _ hnd, ← hd, finrank_cmSubspace]
  calc
    _ ≤ ∑ D ∈ discSet N, (Nat.card (cmIndexBy N χ D) : ℤ) := by
      exact_mod_cast card_cmIndex_le Ribet.count (N := N) (χ := χ) he
    _ ≤ _ := Finset.sum_le_sum fun D hD => by
      by_cases hD3' : D = 3
      · subst hD3'
        rw [if_pos rfl]
        have hs := twelve_dim_three h2N h3N hD3 hN23 h5 χ hχ
        rw [prod_EQ QT χ h hfs h3s, prod_EQ QH χ h hfs h3s, prod_EQ QZ χ h hfs h3s,
          prod_EQ QS χ h hfs h3s, prod_EQ1 QS h hfs,
          classNum, FullScanWork.ClassFast.primitive_card_eq_hcl 3 le_rfl (by norm_num) hD3] at hs
        rw [cmSubspaceBy, finrank_span_lrForm_image] at hs
        rw [ref3s]
        exact Int.le_ediv_of_mul_le (by norm_num) (by linarith)
      · rw [if_neg hD3']
        have ha := unitTerm_bound χ he hn h hD
        rw [cmSubspaceBy, finrank_span_lrForm_image] at ha
        exact ha

#print axioms finrank_le_refScore6

end Paper60.SFCM
