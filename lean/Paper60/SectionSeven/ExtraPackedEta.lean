import Paper60.SectionSeven.ResidualPackedEta

/-!
# Packed evaluation of Euler products and quotients

Evaluate the truncated pentagonal series at B = 2^48 and work modulo B^t,
where t ≤ 7500 is the number of coefficients required. The index range
−70 through 70 covers every term of degree below t. The coefficient of
a product of up to six factors has absolute value at most 141^6 < 2^47.
Adding 2^47 to each digit of the final result allows exact digit extraction.

For a quotient of six factors by two, multiply the proposed series by the
denominator. Bound the digits of the proposed series by 4096 and compare
the two packed evaluations. The coefficient bound also holds for this
product since 141^2 * 4096 ≤ 141^6. The denominator is a unit, so the
comparison gives all the coefficients of the quotient through degree t−1.
-/

namespace Paper60.SectionSeven.Residual.Wide

open PowerSeries
open Paper60.CharacterHeckeWork.Hecke510 (stepProduct euler stepProduct_eq_prod stepScalar)

private def base : ℤ := 2 ^ 48
private def bias : ℤ := 2 ^ 47

private def Encodes (t : ℕ) (f : PowerSeries ℤ) (v : ℤ) : Prop :=
  ∀ j ≤ t, ∑ i ∈ Finset.range j, coeff i f * base ^ i ≡ v [ZMOD base ^ j]

private theorem encodes_X {t : ℕ} {f : PowerSeries ℤ} {v : ℤ} (h : Encodes t f v) :
    Encodes t (X * f) (base * v) := by
  intro j hj
  cases j with
  | zero => simp [Int.modEq_one]
  | succ j =>
    rw [Finset.sum_range_succ']
    simp only [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X,
      zero_mul, add_zero, pow_succ']
    have hv := Int.ModEq.mul_left' (c := base) (h j (by omega))
    rw [Finset.mul_sum] at hv
    simpa only [mul_left_comm] using hv

private theorem encodes_shift {t : ℕ} {f : PowerSeries ℤ} {v : ℤ} (h : Encodes t f v)
    (e : ℕ) : Encodes t (X ^ e * f) (if e < t then base ^ e * v else 0) := by
  split_ifs with he
  · induction e with
    | zero => simpa using h
    | succ e ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      exact encodes_X (ih (by omega))
  · intro j hj
    rw [Finset.sum_eq_zero]
    · intro i hi
      have := Finset.mem_range.mp hi
      rw [coeff_X_pow_mul', ite_eq_right (by omega), zero_mul]

private theorem encodes_term {t : ℕ} {f : PowerSeries ℤ} {v : ℤ} (h : Encodes t f v)
    (e : ℕ) (c : ℤ) :
    Encodes t (C c * X ^ e * f) ((if e < t then c * base ^ e else 0) * v) := by
  intro j hj
  have hc := (encodes_shift h e j hj).mul_left c
  rw [Finset.mul_sum] at hc
  simp only [mul_assoc, coeff_C_mul]
  split_ifs at hc ⊢ <;> simpa only [mul_assoc, zero_mul, mul_zero] using hc

private theorem encodes_sum {t : ℕ} (a : ℤ → PowerSeries ℤ) (b : ℤ → ℤ)
    (ha : ∀ i, Encodes t (a i) (b i)) (s : Finset ℤ) :
    Encodes t (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => intro j hj; simp
  | @insert i s hi ih =>
    intro j hj
    simp only [Finset.sum_insert hi, map_add, add_mul, Finset.sum_add_distrib]
    exact (ha i j hj).add (ih j hj)

private def pentagonalCoeff (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-70 : ℤ) 70, if pentagonal k = n then k.negOnePow else 0

private theorem pentagonal_index_bound {k : ℤ} (hk : pentagonal k < 7500) :
    k ∈ Finset.Icc (-70 : ℤ) 70 := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra h
    have hc : k ≤ -71 := by omega
    have ha := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic (0 : ℤ) from by simpa using hc.trans (by decide : (-71 : ℤ) ≤ 0))
      (show (-71 : ℤ) ∈ Set.Iic 0 from by decide) hc
    have hb : (7500 : ℕ) ≤ pentagonal (-71) := by decide
    omega
  · by_contra h
    have hc : 71 ≤ k := by omega
    have ha := pentagonal_strictMonoOn.monotoneOn
      (show (71 : ℤ) ∈ Set.Ici 0 from by decide)
      (show k ∈ Set.Ici (0 : ℤ) from by simpa using (by decide : (0 : ℤ) ≤ 71).trans hc) hc
    have hb : (7500 : ℕ) ≤ pentagonal 71 := by decide
    omega

private theorem pentagonalCoeff_eq_coeff {n : ℕ} (hn : n < 7500) :
    pentagonalCoeff n = coeff n (pentagonalSeries ℤ) := by
  classical
  by_cases he : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := he
    rw [coeff_pentagonalSeries_pentagonal, pentagonalCoeff, Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
      rfl
    · intro l _ hl
      rw [ite_eq_right fun h ↦ hl (pentagonal_injective h)]
    · intro hk
      exact False.elim (hk (pentagonal_index_bound hn))
  · rw [coeff_pentagonalSeries_eq_zero ℤ he, pentagonalCoeff]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun hk ↦ he ⟨k, hk⟩)

private def pentagonalIndices : Finset ℤ := Finset.Icc (-70) 70

private noncomputable def truncatedPentagonal (d : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ pentagonalIndices, PowerSeries.C (k.negOnePow : ℤ) * X ^ (d * pentagonal k)

private theorem trunc_pentagonal (d : ℕ) (hd : d ≠ 0) :
    trunc 7500 (truncatedPentagonal d) = trunc 7500 (expand d hd (pentagonalSeries ℤ)) := by
  apply trunc_eq_trunc_iff.mpr
  intro n hn
  rw [truncatedPentagonal, coeff_expand, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hm : m < 7500 := by
      have hh := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hd)
      omega
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      ← pentagonalCoeff_eq_coeff hm, pentagonalCoeff]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    aesop
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by
      intro hk
      exact h (hk ▸ dvd_mul_right d (pentagonal k)))

private def packEuler (t d : ℕ) : ℤ :=
  ∑ k ∈ pentagonalIndices,
    if d * pentagonal k < t then (k.negOnePow : ℤ) * base ^ (d * pentagonal k) else 0

private theorem encodes_mul {t d : ℕ} (ht : t ≤ 7500) (hd : d ≠ 0)
    {f : PowerSeries ℤ} {v : ℤ} (h : Encodes t f v) :
    Encodes t (expand d hd (pentagonalSeries ℤ) * f) (packEuler t d * v) := by
  have hh : Encodes t (truncatedPentagonal d * f) (packEuler t d * v) := by
    rw [truncatedPentagonal, packEuler, Finset.sum_mul, Finset.sum_mul]
    exact encodes_sum _ _ (fun k ↦ encodes_term h _ _) _
  intro j hj
  refine Eq.trans ?_ (hh j hj)
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [coeff_eq_of_trunc_eq (trunc_mul_eq_of_trunc_eq (trunc_pentagonal d hd).symm rfl) (by omega)]

private theorem bound_mul {t d : ℕ} (ht : t ≤ 7500) (hd : d ≠ 0)
    {f : PowerSeries ℤ} {b : ℤ} (hb : 0 ≤ b) (h : ∀ i < t, |coeff i f| ≤ b)
    (i : ℕ) (hi : i < t) : |coeff i (expand d hd (pentagonalSeries ℤ) * f)| ≤ 141 * b := by
  rw [← coeff_eq_of_trunc_eq (trunc_mul_eq_of_trunc_eq (trunc_pentagonal d hd) rfl) (by omega),
    truncatedPentagonal, Finset.sum_mul, map_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have hc : pentagonalIndices.card = 141 := by simp [pentagonalIndices, Int.card_Icc]
  refine (Finset.sum_le_card_nsmul _ _ b ?_).trans ?_
  · intro k hk
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul, Int.abs_negOnePow, one_mul]
    split_ifs
    · exact h _ (by omega)
    · simpa using hb
  · rw [hc, nsmul_eq_mul]
    norm_num

private def packed (t : ℕ) : List ℕ → ℤ → ℤ
  | [], v => v
  | d :: ds, v => packed t ds (packEuler t d * v)

private theorem encodes_steps {t : ℕ} (ht : t ≤ 7500) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d ≠ 0) {f : PowerSeries ℤ} {v b : ℤ}
    (h : Encodes t f v) (hb : 0 ≤ b) (hc : ∀ i < t, |coeff i f| ≤ b) :
    Encodes t (stepProduct (ds.map fun d ↦ (d, true)) f) (packed t ds v) ∧
    ∀ i < t, |coeff i (stepProduct (ds.map fun d ↦ (d, true)) f)| ≤ 141 ^ ds.length * b := by
  induction ds generalizing f v b with
  | nil => simpa [stepProduct, packed] using And.intro h hc
  | cons d ds ih =>
    have hd' := hd d (by simp)
    rw [List.map_cons, stepProduct, euler, dite_eq_right hd', packed, List.length_cons,
      pow_succ, mul_assoc]
    exact ih (fun l hl ↦ hd l (by simp [hl])) (encodes_mul ht hd' h)
      (by positivity) (bound_mul ht hd' hb hc)

private def offset (t : ℕ) := bias * ((base ^ t - 1) / (base - 1))

private theorem offset_eq (t : ℕ) :
    offset t = ∑ i ∈ Finset.range t, bias * base ^ i := by
  rw [offset, ← geom_sum_mul base t, Int.mul_ediv_cancel _ (by decide : base - 1 ≠ 0),
    Finset.mul_sum]

private theorem offset_mod {j t : ℕ} (hj : j ≤ t) :
    offset j ≡ offset t [ZMOD base ^ j] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [offset_eq, offset_eq, Finset.sum_range_add, Int.left_modEq_add_iff]
  exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

private noncomputable def lower (f : PowerSeries ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, (coeff j f + bias) * base ^ j

private theorem lower_lt {t : ℕ} {f : PowerSeries ℤ}
    (h : ∀ i < t, |coeff i f| ≤ 141 ^ 6) (i : ℕ) (hi : i ≤ t) :
    0 ≤ lower f i ∧ lower f i < base ^ i := by
  induction i with
  | zero => simp [lower]
  | succ i ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    have hbound : 0 ≤ coeff i f + bias ∧ coeff i f + bias ≤ base - 1 := by
      have hh := abs_le.mp (h i (by omega))
      norm_num [bias,base] at hh ⊢
      omega
    rw [show lower f (i+1) = lower f i + (coeff i f + bias) * base ^ i from
        Finset.sum_range_succ _ _, pow_succ']
    have hpos : 0 < base ^ i := pow_pos (by decide) _
    refine ⟨add_nonneg hl (mul_nonneg hbound.1 hpos.le), ?_⟩
    have hu' := mul_le_mul_of_nonneg_right hbound.2 hpos.le
    rw [sub_mul, one_mul] at hu'
    omega

private theorem unpack {t : ℕ} {f : PowerSeries ℤ} {v : ℤ} {c : ℕ}
    (h : Encodes t f v) (hb : ∀ i < t, |coeff i f| ≤ 141 ^ 6)
    (hc : v + offset t ≡ (c : ℤ) [ZMOD base ^ t]) (i : ℕ) (hi : i < t) :
    coeff i f = decode 48 c i := by
  have hh : lower f (i+1) ≡ (c : ℤ) [ZMOD base ^ (i+1)] := by
    refine Int.ModEq.trans ?_ (hc.of_dvd (pow_dvd_pow _ hi))
    have hg := (h (i + 1) hi).add (offset_mod hi)
    simpa only [lower, add_mul, Finset.sum_add_distrib, offset_eq (i+1)] using hg
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hh
  rw [show lower f (i+1) = lower f i + (coeff i f + bias) * base ^ i from
    Finset.sum_range_succ _ _, pow_succ, mul_assoc, mul_comm (base ^ i)] at hk
  obtain ⟨hl,hu⟩ := lower_lt hb i hi.le
  have hpos : base ^ i ≠ 0 := (pow_pos (by decide : 0 < base) i).ne'
  have hbound : 0 ≤ coeff i f + bias ∧ coeff i f + bias < base := by
    have hh := abs_le.mp (hb i hi)
    norm_num [bias, base] at hh ⊢
    omega
  rw [decode, Nat.shiftRight_eq_div_pow, Int.natCast_emod, Int.natCast_ediv,
    pow_mul, Int.natCast_pow, Int.natCast_pow, Nat.cast_ofNat]
  change coeff i f = (c : ℤ) / (base ^ i) % base - bias
  rw [hk, Int.add_mul_ediv_right _ _ hpos, Int.add_mul_ediv_right _ _ hpos,
    Int.ediv_eq_zero_of_lt hl hu, zero_add, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hbound.1 hbound.2, add_sub_cancel_right]

/-- The nonnegative residue of the signed evaluation with the digit offset. -/
def encoded (t order : ℕ) (ds : List ℕ) : ℕ :=
  ((packed t ds (base ^ order) + offset t) % (base ^ t)).toNat

/-- For four numerator factors, recover the true integral Fourier coefficients
from the packed integer computed by `encoded`. -/
theorem etaCoeff_of_check {N t : ℕ} (ht : t ≤ 7500) (ds : List ℕ) (r : ℕ → ℤ)
    (order : ℕ) (ho : order < t) (hd : ds.toFinset = N.divisors) (hn : ds.Nodup)
    (factors : List ℕ) (hs : stepsFor ds r = factors.map fun d ↦ (d, true))
    (hf : ∀ d ∈ factors, d ≠ 0) (hl : factors.length = 4)
    (i : ℕ) (hi : i < t) :
    coeff i (etaEulerSeries N r order) = decode 48 (encoded t order factors) i := by
  have h1 : Encodes t 1 1 := by
    intro j hj
    cases j with
    | zero => simp [Int.modEq_one]
    | succ j =>
      rw [Finset.sum_range_succ']
      simp
  have hX : Encodes t (X ^ order) (base ^ order) := by
    simpa [ho] using encodes_shift h1 order
  have hB (j : ℕ) (_ : j < t) : |coeff j ((X : PowerSeries ℤ) ^ order)| ≤ 1 := by
    rw [coeff_X_pow]
    split <;> simp
  have h := encodes_steps ht factors hf hX (by decide) hB
  rw [hl, mul_one, ← hs, stepProduct_stepsFor ds r order hd hn] at h
  apply unpack h.1 (fun j hj ↦ (h.2 j hj).trans (by decide)) _ i hi
  rw [encoded, Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_pos (by decide : 0 < base) t).ne')]
  exact (Int.mod_modEq _ _).symm

private noncomputable def decoded (v : ℕ) : PowerSeries ℤ := PowerSeries.mk (decode 48 v)

private theorem encodes_decoded (t v : ℕ) :
    Encodes t (decoded v) (v - offset t) := by
  have he (j : ℕ) : lower (decoded v) j =
      (v : ℤ) - base ^ j * ((v : ℤ) / base ^ j) := by
    induction j with
    | zero => simp [lower]
    | succ j ih =>
      rw [show lower (decoded v) (j + 1) = lower (decoded v) j +
          (coeff j (decoded v) + bias) * base ^ j from Finset.sum_range_succ _ _, ih,
        decoded, coeff_mk, decode, Nat.shiftRight_eq_div_pow, Int.natCast_emod,
        Int.natCast_ediv, pow_mul, Int.natCast_pow, Int.natCast_pow, Nat.cast_ofNat]
      change (v : ℤ) - base ^ j * ((v : ℤ) / base ^ j) +
         ((v : ℤ) / base ^ j % base - bias + bias) * base ^ j = _
      rw [sub_add_cancel, pow_succ, Int.ediv_mul_of_nonneg (pow_pos (by decide : 0 < base) j).le]
      have h := Int.emod_add_mul_ediv ((v : ℤ) / base ^ j) base
      linear_combination base ^ j * h
  intro j hj
  have hh : lower (decoded v) j ≡ (v : ℤ) [ZMOD base ^ j] := by
    rw [he]
    simp
  have hv := hh.sub (offset_mod hj)
  rw [lower, Finset.sum_congr rfl (fun i _ ↦ add_mul _ _ _), Finset.sum_add_distrib,
    ← offset_eq, add_sub_cancel_right] at hv
  exact hv

/-- A candidate inverse of the denominator in the finite residue ring.
The subsequent congruence checks its effect directly. -/
private def reciprocal (m d : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 =>
    let x := reciprocal m d k
    (x * (2 - x * d)) % m

def quotient (t order : ℕ) (num den : List ℕ) : ℕ :=
  let m := base ^ t
  let v := packed t num (base ^ order)
  let d := packed t den 1
  ((v * reciprocal m d 13 + offset t) % m).toNat

def quotientCheck (t order : ℕ) (num den : List ℕ) (v : ℕ) : Prop :=
  packed t num (base ^ order) ≡ packed t den (v - offset t) [ZMOD base ^ t]

instance (t order : ℕ) (num den : List ℕ) (v : ℕ) :
    Decidable (quotientCheck t order num den v) := by
  unfold quotientCheck
  infer_instance

private def positive (ds : List ℕ) := ds.map fun d ↦ (d, true)
private def negative (ds : List ℕ) := ds.map fun d ↦ (d, false)

private theorem cancel_den (ds : List ℕ) (f : PowerSeries ℤ) :
    stepProduct (negative ds) (stepProduct (positive ds) f) = f := by
  have h : ((negative ds).map stepScalar).prod * ((positive ds).map stepScalar).prod = 1 := by
    induction ds with
    | nil => simp [negative, positive]
    | cons d ds ih =>
      have hi : euler d * (euler d).invOfUnit 1 = 1 := by
        apply mul_invOfUnit
        by_cases hd : d = 0 <;> simp [euler, hd]
      rw [show negative (d :: ds) = (d, false) :: negative ds from rfl,
        show positive (d :: ds) = (d, true) :: positive ds from rfl,
        List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        mul_mul_mul_comm, ih, mul_one]
      exact (mul_comm _ _).trans hi
  rw [stepProduct_eq_prod, stepProduct_eq_prod, ← mul_assoc, h, one_mul]

/-- Clear the denominators and compare the two products in the same residue
ring. The bound on the candidate and the factor count rule out carries. -/
theorem etaCoeff_of_quotient {N t : ℕ} (ht : t ≤ 7500) (ds : List ℕ) (r : ℕ → ℤ)
    (order : ℕ) (ho : order < t) (hd : ds.toFinset = N.divisors) (hn : ds.Nodup)
    (num den : List ℕ)
    (hs : (stepsFor ds r).Perm ((den.map fun d ↦ (d,false)) ++ num.map fun d ↦ (d,true)))
    (hf : ∀ d ∈ num, d ≠ 0) (hg : ∀ d ∈ den, d ≠ 0)
    (hl : num.length = 6) (hm : den.length = 2)
    (v : ℕ) (hc : quotientCheck t order num den v)
    (hb : ∀ j : Fin t, |decode 48 v j| ≤ 4096)
    (i : ℕ) (hi : i < t) : coeff i (etaEulerSeries N r order) = decode 48 v i := by
  have h1 : Encodes t 1 1 := by
    intro j hj
    cases j with
    | zero => simp [Int.modEq_one]
    | succ j =>
      rw [Finset.sum_range_succ']
      simp
  have hX : Encodes t (X ^ order) (base ^ order) := by
    simpa [ho] using encodes_shift h1 order
  have hB (j : ℕ) (_ : j < t) : |coeff j ((X : PowerSeries ℤ) ^ order)| ≤ 1 := by
    rw [coeff_X_pow]
    split <;> simp
  have h := encodes_steps ht num hf hX (by decide) hB
  have k := encodes_steps ht den hg (encodes_decoded t v) (by decide : (0 : ℤ) ≤ 4096)
    (fun j hj ↦ by simpa [decoded] using hb ⟨j,hj⟩)
  rw [hl, mul_one] at h
  rw [hm] at k
  have ht' : trunc t (stepProduct (positive num) (X ^ order)) =
      trunc t (stepProduct (positive den) (decoded v)) := by
    apply trunc_eq_trunc_iff.mpr
    intro j hj
    have hu : packed t num (base ^ order) + offset t ≡
        (encoded t order num : ℤ) [ZMOD base ^ t] := by
      rw [encoded, Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_pos (by decide : 0 < base) t).ne')]
      exact (Int.mod_modEq _ _).symm
    have hv := (Int.ModEq.add (Int.ModEq.symm hc) (Int.ModEq.refl (offset t))).trans hu
    exact (unpack h.1 h.2 hu j hj).trans (unpack k.1
      (fun l hl ↦ (k.2 l hl).trans (by decide)) hv j hj).symm
  have hq := trunc_mul_eq_of_trunc_eq
    (f₁ := ((negative den).map stepScalar).prod) rfl ht'
  rw [← stepProduct_eq_prod, ← stepProduct_eq_prod, cancel_den] at hq
  have he : etaEulerSeries N r order =
      stepProduct (negative den) (stepProduct (positive num) (X ^ order)) := by
    rw [← stepProduct_stepsFor ds r order hd hn, stepProduct_eq_prod, stepProduct_eq_prod,
      stepProduct_eq_prod, (hs.map stepScalar).prod_eq, List.map_append, List.prod_append, mul_assoc]
    rfl
  rw [he, coeff_eq_of_trunc_eq hq hi, decoded, coeff_mk]

end Paper60.SectionSeven.Residual.Wide
