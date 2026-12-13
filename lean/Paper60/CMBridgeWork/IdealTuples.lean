import Paper60.CMBridgeWork.ExactLocalCount

/-! # Ideals at a level and tuples of local conductors

A modulus with D·N(f) dividing N contains (N). Its component at p is
f + (p ^ v_p(N)). The quotient cannot contain any other prime component. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

open DimensionBridge
variable {N D : ℕ}


def kind (D p : ℕ) : LocalCharacterCount.LocalSplit :=
  match splitType D p with
  | .inert => .inert
  | .ram => .ram
  | .split => .split

theorem norm_eq (D p : ℕ) (a : ℕ × ℕ) :
    LocalCharacterCount.normExp (kind D p) a = normExp (splitType D p) a := by
  unfold kind; cases splitType D p <;> rfl

theorem e_eq (D p s : ℕ) (a : ℕ × ℕ) :
    LocalCharacterCount.eLocal p (kind D p) s a = eLocal p (splitType D p) s a := by
  unfold kind
  cases splitType D p <;> simp [LocalCharacterCount.eLocal,eLocal,
    LocalCharacterCount.rLocal,rLocal,LocalCharacterCount.vExp,vExp,
    LocalCharacterCount.unitIndex,unitIndex]

theorem tuple_iff {a : PF N → ℕ × ℕ} : a ∈ tuples N D ↔
    ∀ p : PF N, LocalCharacterCount.IsLocalIdeal (kind D p) (a p) ∧
      D.factorization p + normExp (splitType D p) (a p) ≤ N.factorization p := by
  rw [tuples,Fintype.mem_piFinset]
  apply forall_congr'
  intro p
  unfold localIdeals kind LocalCharacterCount.IsLocalIdeal
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  cases splitType D p <;> simp only [normExp,reduceCtorEq, ite_true, ite_false, false_or, true_or, true_and] <;> omega

theorem le_maxIndex {t : LocalCharacterCount.LocalSplit} {k : ℕ} {a : ℕ × ℕ}
    (hv : LocalCharacterCount.IsLocalIdeal t a) (hn : LocalCharacterCount.normExp t a ≤ k) :
    a ≤ maxIndex k t := by
  cases t <;> simp [LocalCharacterCount.IsLocalIdeal, LocalCharacterCount.normExp,
    maxIndex, Prod.le_def] at * <;> omega

def rationalPart (K : Type) [Field K] (p : PF N) : Ideal (𝓞 K) :=
  span {((p : ℕ) : 𝓞 K) ^ N.factorization p}

omit [NumberField K] in
theorem coprime_parts : Pairwise fun i j : PF N ↦ IsCoprime (rationalPart K i) (rationalPart K j) := by
  intro i j h
  have hc : Nat.Coprime (i : ℕ) (j : ℕ) :=
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
      (Nat.prime_of_mem_primeFactors j.property)).mpr (fun e ↦ h (Subtype.ext e))
  apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
  apply IsCoprime.pow
  simpa using hc.isCoprime.map (algebraMap ℤ (𝓞 K))

omit [NumberField K] in
theorem inf_of_coprime {ι : Type} [Fintype ι] {F : ι → Ideal (𝓞 K)}
    (hc : Pairwise fun i j ↦ IsCoprime (F i) (F j)) :
    (⨅ i, F i) = ∏ i, F i := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun _ _ _ _ hij ↦ hc hij)]
  simp

omit [NumberField K] in
theorem inf_parts [NeZero N] : (⨅ p : PF N, rationalPart K p) = span {(N : 𝓞 K)} := by
  rw [inf_of_coprime coprime_parts]
  unfold rationalPart
  rw [Ideal.prod_span_singleton]
  have e : (∏ p : PF N, (p : ℕ) ^ N.factorization p) = N := by
    rw [Finset.prod_coe_sort N.primeFactors (fun p ↦ p ^ N.factorization p)]
    exact Nat.prod_factorization_pow_eq_self (NeZero.ne N)
  simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun n : ℕ ↦ span {(n : 𝓞 K)}) e

omit [NumberField K] in
theorem pairwise_over {F : PF N → Ideal (𝓞 K)} (h : ∀ i, rationalPart K i ≤ F i) :
    Pairwise fun i j ↦ IsCoprime (F i) (F j) :=
  fun i j hij ↦ Ideal.isCoprime_iff_sup_eq.mpr (top_unique
    ((Ideal.isCoprime_iff_sup_eq.mp (coprime_parts hij)).ge.trans (sup_le_sup (h i) (h j))))

omit [NumberField K] in
theorem recover_part {F : PF N → Ideal (𝓞 K)} (h : ∀ i, rationalPart K i ≤ F i) (i : PF N) :
    (⨅ j, F j) ⊔ rationalPart K i = F i := by
  have ht : rationalPart K i ⊔ rest F i = ⊤ := Ideal.sup_iInf_eq_top fun j hj ↦
    top_unique ((Ideal.isCoprime_iff_sup_eq.mp
      (coprime_parts (Finset.mem_erase.mp hj).1.symm)).ge.trans (sup_le_sup_left (h j) _))
  apply le_antisymm (sup_le (iInf_le F i) (h i))
  calc F i = F i * (rationalPart K i ⊔ rest F i) := by rw [ht,← Ideal.one_eq_top,mul_one]
    _ ≤ _ := by
      rw [Ideal.mul_sup]
      exact sup_le (Ideal.mul_le_right.trans le_sup_right)
        (Ideal.mul_le_inf.trans ((inf_rest F i).le.trans le_sup_left))

omit [NumberField K] in
theorem prod_relax {ι : Type} (F : ι → Ideal (𝓞 K)) (s : Finset ι) :
    (∏ i ∈ s, (f ⊔ F i)) ≤ f ⊔ ∏ i ∈ s, F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine (Ideal.mul_mono le_rfl ih).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup (F i)]
    exact sup_le (Ideal.mul_le_left.trans le_sup_left)
      (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)

theorem parts_reassemble [NeZero N] (hf : absNorm f ∣ N) :
    f = ⨅ p : PF N, f ⊔ rationalPart K p := by
  refine le_antisymm (le_iInf fun _ ↦ le_sup_left) ?_
  rw [inf_of_coprime (pairwise_over fun _ ↦ le_sup_right)]
  refine (prod_relax _ _).trans (sup_le le_rfl ?_)
  rw [← inf_of_coprime coprime_parts,inf_parts,Ideal.span_singleton_le_iff_mem]
  obtain ⟨k,hk⟩ := hf
  rw [hk,Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (absNorm_mem f)

/-- A choice of the two prime labels at every split rational prime. -/
abbrev Shapes (K : Type) [Field K] [NumberField K] (N D : ℕ) :=
  ∀ p : PF N, LocalShape K p (kind D p)

variable (S : Shapes K N D) {a : PF N → ℕ × ℕ}

def globalIdeal (S : Shapes K N D) (a : PF N → ℕ × ℕ) : Ideal (𝓞 K) :=
  ⨅ p, (S p).J (a p)

theorem over_parts (ha : a ∈ tuples N D) (p : PF N) :
    rationalPart K p ≤ (S p).J (a p) := by
  unfold rationalPart
  rw [← (S p).base]
  apply (S p).anti
  exact le_maxIndex ((tuple_iff.mp ha p).1) (by
    rw [norm_eq]; exact le_trans (Nat.le_add_left _ _) (mem_tuples ha p))

theorem global_norm (hv : ∀ p : PF N, LocalCharacterCount.IsLocalIdeal (kind D p) (a p))
    (h : ∀ p, rationalPart K p ≤ (S p).J (a p)) :
    absNorm (globalIdeal S a) = idealNorm N D a := by
  rw [globalIdeal,inf_of_coprime (pairwise_over h),map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ ((S p).norm _ (hv p)).trans (by rw [norm_eq])

theorem global_injective : Set.InjOn (globalIdeal S) ↑(tuples N D) := by
  intro a ha b hb he
  funext p
  apply (S p).inj ((tuple_iff.mp ha p).1) ((tuple_iff.mp hb p).1)
  exact (recover_part (over_parts S ha) p).symm.trans
    ((congrArg (· ⊔ rationalPart K p) he).trans (recover_part (over_parts S hb) p))

theorem global_surjective [NeZero N] (h : D * absNorm f ∣ N) :
    ∃ a ∈ tuples N D, globalIdeal S a = f := by
  have hx (p : PF N) : ∃ a : ℕ × ℕ, LocalCharacterCount.IsLocalIdeal (kind D p) a ∧
      f ⊔ rationalPart K p = (S p).J a := by
    have hv : LocalCharacterCount.IsLocalIdeal (kind D p)
        (maxIndex (N.factorization p) (kind D p)) := by
      cases kind D p <;> simp [maxIndex,LocalCharacterCount.IsLocalIdeal]
    obtain ⟨a,ha,he⟩ := (S p).cover _ hv (f ⊔ rationalPart K p)
      (by rw [(S p).base]; exact le_sup_right)
    exact ⟨a,LocalShape.valid_of_le hv ha,he⟩
  choose a hv he using hx
  have e : globalIdeal S a = f := by
    unfold globalIdeal
    simp_rw [← he]
    exact (parts_reassemble (dvd_of_mul_left_dvd h)).symm
  have hn := global_norm S hv (fun p ↦ by rw [← he]; exact le_sup_right)
  rw [e] at hn
  rw [hn] at h
  refine ⟨a,tuple_iff.mpr (fun p ↦ ⟨hv p,?_⟩),e⟩
  have hD : D ≠ 0 := fun e ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (e ▸ dvd_of_mul_right_dvd h))
  have hl := (Nat.factorization_le_iff_dvd (mul_ne_zero hD (idealNorm_ne_zero N D a))
    (NeZero.ne N)).mpr h p.val
  simpa [Nat.factorization_mul hD (idealNorm_ne_zero N D a),factorization_idealNorm,p.property]
    using hl

end
end Paper60.CMBridgeWork.IdealCharacters
