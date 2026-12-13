import Paper60.CMBridgeWork.QuadraticShapes

/-! # The primitive Hecke-character count in Proposition 6.3

This proves `BridgeAssembly.HeckeCharCount` on the original integral-ideal definition.
The theta-series theorem of Proposition 6.1 is separate. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

open DimensionBridge
variable {N D : ℕ}


variable [NeZero N] {M : ℕ+} {a : PF N → ℕ × ℕ}

omit [NeZero N] in
theorem finite_at_conductor (σ : K →+* ℂ) (hf : f ≠ ⊥) (D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) :
    Finite (AtConductor σ f D χ) := by
  have := Ring.HasFiniteQuotients.finiteQuotient hf
  have : ∀ ρ : FinPart f, Finite {ξ : HeckeChar K σ f // part ξ = ρ} := by
    intro ρ
    by_cases h : Compatible σ ρ
    · exact (Nat.card_pos_iff.mp (by rw [card_fiber hf h,classNumber]; exact Fintype.card_pos)).2
    · have : IsEmpty {ξ : HeckeChar K σ f // part ξ = ρ} :=
        ⟨fun ξ ↦ h (ξ.property ▸ part_compatible ξ.val)⟩
      infer_instance
  have : Finite (HeckeChar K σ f) :=
    Finite.of_equiv _ (Equiv.sigmaFiberEquiv (part (σ := σ) (f := f)))
  infer_instance

omit [NeZero N] in
theorem norm_tuple (S : Shapes K N D) (ha : a ∈ tuples N D) :
    absNorm (globalIdeal S a) = idealNorm N D a :=
  global_norm S (fun p ↦ (tuple_iff.mp ha p).1) (over_parts S ha)

omit [NeZero N] in
theorem tuple_ne_zero (S : Shapes K N D) (ha : a ∈ tuples N D) :
    globalIdeal S a ≠ ⊥ :=
  fun h ↦ idealNorm_ne_zero N D a ((norm_tuple S ha).symm.trans (absNorm_eq_zero_iff.mpr h))

/-- The arithmetic factor for one ideal, as in Lemma 6.2. -/
theorem local_product (S : Shapes K N D) (ha : a ∈ tuples N D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hd : D ∣ N)
    (h : absNorm (globalIdeal S a) ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) :
    (Nat.card (Allowed h D χ) : ℤ) =
      ∏ p : PF N, eLocal p (splitType D p) (condExp N D χ p) (a p) := by
  have hv := fun p ↦ (tuple_iff.mp ha p).1
  have hn (p : PF N) : LocalCharacterCount.normExp (kind D p) (a p) ≤ N.factorization p := by
    rw [norm_eq]
    exact le_trans (Nat.le_add_left _ _) (mem_tuples ha p)
  rw [allowed_product (f := globalIdeal S a) (fun p ↦ (S p).J (a p)) (pairwise_over (over_parts S ha)) rfl h
    (fun p ↦ (S p).norm_dvd (hv p) (hn p)) hD hd χ,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p _
  have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  rw [(S p).count (hv p) (hn p),e_eq]
  have e : condExp N D χ p =
      LocalCharacterCount.condExpOf p (EvenCharacterTypes.localChar N (target D χ).toUnitHom p) :=
    Paper60.CharacterHeckeWork.ConductorLocal.result N (target D χ) p p.property
  rw [e]

/-- **Lemma 6.2**, with the exact level-N nebentypus and the actual arithmetic factors.
The inequality for −3 and −4 counts only characters respecting the extra units. -/
theorem lemma62 (S : Shapes K N D) (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hdisc : discr K = -(D : ℤ)) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ha : a ∈ tuples N D) (hd : D ∣ N) {χ : (ZMod N)ˣ →* ℂˣ} (he : DimensionBridge.IsEvenChar χ) :
    (Nat.card (AtConductor σ (globalIdeal S a) D χ) : ℤ) ≤
      classNum D * ∏ p : PF N, eLocal p (splitType D p) (condExp N D χ p) (a p) ∧
    (4 < D → (Nat.card (AtConductor σ (globalIdeal S a) D χ) : ℤ) =
      classNum D * ∏ p : PF N, eLocal p (splitType D p) (condExp N D χ p) (a p)) := by
  have h : absNorm (globalIdeal S a) ∣ N := by
    rw [norm_tuple S ha]
    exact dvd_of_mul_left_dvd (dvd_of_mem_tuples (NeZero.ne N) hd ha)
  rw [← local_product S ha hD hd h χ]
  obtain ⟨h₁,h₂⟩ := fixed_count σ hK hdisc hD hd (tuple_ne_zero S ha) h he
  constructor
  · exact_mod_cast h₁
  · intro h4; exact_mod_cast h₂ h4

def atLevel (N D M : ℕ) := (tuples N D).filter (fun a ↦ D * idealNorm N D a = M)

/-- Reindex the original sigma type by bounded tuples, retaining the actual
primitive Hecke characters and the exact nebentypus predicate. -/
theorem level_equiv (S : Shapes K N D) (σ : K →+* ℂ) (χ : (ZMod N)ˣ →* ℂˣ)
    (hM : (M : ℕ) ∣ N) :
    Nonempty ((Σ a : atLevel N D M, AtConductor σ (globalIdeal S a.val) D χ) ≃
      {x : PrimChar K σ // (M : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.1 D N χ}) := by
  let X := fun a : atLevel N D M ↦ AtConductor σ (globalIdeal S a.val) D χ
  have h (a : atLevel N D M) := Finset.mem_filter.mp a.property
  let q : (Σ a, X a) → {x : PrimChar K σ //
      (M : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.1 D N χ} :=
    fun x ↦ ⟨⟨globalIdeal S x.1.val, x.2.val, x.2.property.1⟩,
      (by change (M : ℕ) = D * absNorm (globalIdeal S x.1.val)
          rw [norm_tuple S (h x.1).1, (h x.1).2]),x.2.property.2⟩
  have hq : Function.Bijective q := by
    constructor
    · rintro ⟨a,ξ⟩ ⟨b,η⟩ he
      have e : a = b := Subtype.ext (global_injective S (h a).1 (h b).1
        (congrArg (fun x ↦ x.val.1) he))
      subst b
      have hξ : (⟨ξ.val,ξ.property.1⟩ : {ξ : HeckeChar K σ (globalIdeal S a.val) // ξ.IsPrimitive}) =
          ⟨η.val,η.property.1⟩ :=
        eq_of_heq (Sigma.mk.inj (congrArg Subtype.val he)).2
      have h' := congrArg Subtype.val hξ
      have : ξ = η := Subtype.ext h'
      rw [this]
    · rintro ⟨⟨f,ξ,hξ⟩,hlev,ht⟩
      change (M : ℕ) = D * absNorm f at hlev
      obtain ⟨a,ha,rfl⟩ := global_surjective S (show D * absNorm f ∣ N by rw [← hlev]; exact hM)
      rw [norm_tuple S ha] at hlev
      exact ⟨⟨⟨a,Finset.mem_filter.mpr ⟨ha,hlev.symm⟩⟩,ξ,hξ,ht⟩,rfl⟩
  exact ⟨Equiv.ofBijective q hq⟩

theorem finite_level (S : Shapes K N D) (σ : K →+* ℂ) (χ : (ZMod N)ˣ →* ℂˣ)
    (hM : (M : ℕ) ∣ N) : Finite {x : PrimChar K σ //
        (M : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.1 D N χ} := by
  have : ∀ a : atLevel N D M, Finite (AtConductor σ (globalIdeal S a.val) D χ) :=
    fun a ↦ finite_at_conductor σ (tuple_ne_zero S (Finset.mem_filter.mp a.property).1) D χ
  exact Finite.of_equiv _ (level_equiv S σ χ hM).some

theorem decompose (S : Shapes K N D) (σ : K →+* ℂ) (χ : (ZMod N)ˣ →* ℂˣ)
    (hM : (M : ℕ) ∣ N) :
    (Nat.card {x : PrimChar K σ //
        (M : ℕ) = D * absNorm x.1 ∧ ThetaInduces x.2.1 D N χ} : ℤ) =
      ∑ a : atLevel N D M, (Nat.card (AtConductor σ (globalIdeal S a.val) D χ) : ℤ) := by
  have : ∀ a : atLevel N D M, Finite (AtConductor σ (globalIdeal S a.val) D χ) :=
    fun a ↦ finite_at_conductor σ (tuple_ne_zero S (Finset.mem_filter.mp a.property).1) D χ
  rw [← Nat.card_congr (level_equiv S σ χ hM).some,Nat.card_sigma,Nat.cast_sum]

theorem ideal_sum (N D M : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) :
    (classNum D : ℤ) * idealSum N D χ M =
      ∑ a : atLevel N D M,
        (classNum D : ℤ) * ∏ p : PF N, eLocal p (splitType D p) (condExp N D χ p) (a.val p) := by
  rw [idealSum, ← Finset.sum_filter, Finset.mul_sum]
  exact (Finset.sum_coe_sort _ _).symm

/-- **Unconditional primitive Hecke-character count**, including the exact
contribution when D > 4. No modularity or classification theorem is used. -/
theorem heckeCharCount (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2)
    (hdisc : discr K = -(D : ℤ)) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    BridgeAssembly.HeckeCharCount K σ D := by
  intro N _ χ he M hM
  let S : Shapes K N D := fun p ↦
    Classical.choice (quadratic_shape hK hdisc (Nat.prime_of_mem_primeFactors p.property))
  rw [decompose S σ χ hM,ideal_sum]
  have aux (a : atLevel N D M) := by
    obtain ⟨ha,hm⟩ := Finset.mem_filter.mp a.property
    have hd : D ∣ N := dvd_trans ⟨idealNorm N D a.val,hm.symm⟩ hM
    exact lemma62 S σ hK hdisc hD ha hd he
  exact ⟨Finset.sum_le_sum (fun a _ ↦ (aux a).1),
    fun h4 ↦ Finset.sum_congr rfl (fun a _ ↦ (aux a).2 h4)⟩

end
end Paper60.CMBridgeWork.IdealCharacters
