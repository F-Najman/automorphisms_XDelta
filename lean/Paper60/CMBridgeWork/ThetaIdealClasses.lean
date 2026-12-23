import Paper60.CMBridgeWork.ThetaForwardCusps
import Paper60.CMBridgeWork.ClassGroupFiber

/-! # From ideal characters to translated ideal lattices

For each ideal class pick a coprime representative `J` of its inverse.
The ideals `I` in the class give the principal ideals `I J = (a)`, where
`a ∈ J` has invertible residue modulo `f`. Each such ideal occurs once for
each global unit. Fixing the residue gives a translate of `J f`. The finite
character enters with an inverse, in accordance with `prescription`.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {D : ℕ}

namespace ThetaClasses

/-- Ideals in the class inverse to that of `J`, coprime to the modulus. -/
abbrev Ideals (J : good f) :=
  {I : good f // idealClass f I = (idealClass f J)⁻¹}

/-- The possible generators of products `I J`. -/
abbrev Generators (J : good f) := {a : elements f // a.val ∈ J.val}

theorem generator_exists (J : good f) (I : Ideals J) :
    ∃ a : elements f, principal f a = I.val * J := by
  apply (class_one _).mp
  rw [map_mul, I.property, inv_mul_cancel]

def generator (J : good f) (I : Ideals J) := (generator_exists J I).choose

theorem span_generator (J : good f) (I : Ideals J) :
    span {(generator J I).val} = I.val.val * J.val :=
  congrArg Subtype.val (generator_exists J I).choose_spec

private def generate (J : good f) (p : Ideals J × (𝓞 K)ˣ) : Generators J :=
  ⟨generator J p.1 * unitElement f p.2, by
    change (generator J p.1).val * p.2.val ∈ J.val
    apply Ideal.mul_mem_right
    rw [← Ideal.span_singleton_le_iff_mem, span_generator]
    exact Ideal.mul_le_right⟩

private theorem span_generate (J : good f) (p : Ideals J × (𝓞 K)ˣ) :
    span {(generate J p).val.val} = p.1.val.val * J.val := by
  change span {(generator J p.1).val * p.2.val} = _
  rw [← Ideal.span_singleton_mul_span_singleton, span_generator,
    Ideal.span_singleton_eq_top.mpr p.2.isUnit, ← Ideal.one_eq_top, mul_one]

private theorem generate_bijective (J : good f) : Function.Bijective (generate J) := by
  constructor
  · rintro ⟨I,u⟩ ⟨I',u'⟩ e
    have h := span_generate J (I,u)
    rw [e, span_generate] at h
    have hi : I' = I := Subtype.ext (Subtype.ext
      (mul_right_cancel₀ (mem_good.mp J.property).1 h))
    subst I'
    have h' : (generator J I).val * u.val = (generator J I).val * u'.val :=
      congrArg (fun a : Generators J ↦ a.val.val) e
    rw [show u = u' from Units.ext
      (mul_left_cancel₀ (mem_elements.mp (generator J I).property).1 h')]
  · intro a
    obtain ⟨I,hI⟩ := exists_eq_mul_left_of_dvd
      (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J.val).mpr a.property))
    have hg : I * J.val ∈ good f := hI ▸ a.val.property
    have hi : I ∈ good f :=
      ⟨fun h ↦ hg.1 (by rw [h]; exact zero_mul _), hg.2.of_mul_left_left⟩
    let B : good f := ⟨I,hi⟩
    have e : B * J = principal f a.val := Subtype.ext hI.symm
    have hb : idealClass f B = (idealClass f J)⁻¹ := by
      apply mul_right_cancel (b := idealClass f J)
      rw [← map_mul, e, (class_one _).mpr ⟨a.val,rfl⟩, inv_mul_cancel]
    let A : Ideals J := ⟨B,hb⟩
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
      ((span_generator J A).trans hI.symm)
    exact ⟨(A,u), Subtype.ext (Subtype.ext hu)⟩

/-- The factor from global units is exactly the multiplicity of the generator map. -/
def generatorsEquiv (J : good f) : Ideals J × (𝓞 K)ˣ ≃ Generators J :=
  Equiv.ofBijective _ (generate_bijective J)

theorem span_generatorsEquiv (J : good f) (p : Ideals J × (𝓞 K)ˣ) :
    span {((generatorsEquiv J) p).val.val} = p.1.val.val * J.val :=
  span_generate J p

omit [NumberField K] in
/-- We can lift each invertible residue inside the chosen ideal. -/
theorem lift_exists (J : good f) (u : (𝓞 K ⧸ f)ˣ) :
    ∃ a : J.val, Ideal.Quotient.mk f a.val = u.val := by
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective u.val
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp
    (show x ∈ J.val ⊔ f by rw [(mem_good.mp J.property).2]; trivial)
  exact ⟨⟨a,ha⟩, by rw [← hx, ← e, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]⟩

def lift (J : good f) (u : (𝓞 K ⧸ f)ˣ) : J.val := (lift_exists J u).choose

omit [NumberField K] in
theorem lift_spec (J : good f) (u : (𝓞 K ⧸ f)ˣ) :
    Ideal.Quotient.mk f (lift J u).val = u.val := (lift_exists J u).choose_spec

abbrev ResidueFiber (J : good f) (u : (𝓞 K ⧸ f)ˣ) :=
  {a : Generators J // residue f a.val = u}

/-- The residue fibre is the full translate of the product ideal. -/
def translateEquiv (hf : f ≠ ⊤) (J : good f) (u : (𝓞 K ⧸ f)ˣ) :
    ↥(J.val * f) ≃ ResidueFiber J u where
  toFun t := by
    let x := (lift J u).val + t.val
    have hx : Ideal.Quotient.mk f x = u.val := by
      rw [show x = _ + _ from rfl, map_add, lift_spec,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right t.property), add_zero]
    have hunit : IsUnit (Ideal.Quotient.mk f x) := hx.symm ▸ u.isUnit
    have hne : x ≠ 0 := by
      intro h
      exact hf (by simpa [h] using unit_iff.mp hunit)
    exact ⟨⟨⟨x,mem_elements.mpr ⟨hne,hunit⟩⟩, J.val.add_mem (lift J u).property
      (Ideal.mul_le_left t.property)⟩, Units.ext hx⟩
  invFun a := ⟨a.val.val.val - (lift J u).val, by
    rw [Ideal.mul_eq_inf_of_isCoprime J.property.2]
    exact ⟨J.val.sub_mem a.val.property (lift J u).property,
      Ideal.Quotient.eq.mp ((congrArg Units.val a.property).trans (lift_spec J u).symm)⟩⟩
  left_inv t := Subtype.ext (add_sub_cancel_left _ _)
  right_inv a := Subtype.ext (Subtype.ext (Subtype.ext (add_sub_cancel _ _)))

/-- Representatives of the inverse classes. -/
def representative (hf : f ≠ ⊥) (c : ClassGroup (𝓞 K)) : good f :=
  (class_surjective hf c⁻¹).choose

theorem representative_spec (hf : f ≠ ⊥) (c : ClassGroup (𝓞 K)) :
    (idealClass f (representative hf c))⁻¹ = c := by
  rw [representative, (class_surjective hf c⁻¹).choose_spec, inv_inv]

def classSum (ξ : HeckeChar K σ f) (J : good f) (q : ℂ) : ℂ :=
  ∑' I : Ideals J, ξ.toFun I.val.val * q ^ absNorm I.val.val

/-- Only coprime ideals contribute, and each occurs in exactly one class. -/
theorem sum_classSum (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) {q : ℂ} (hq : ‖q‖ < 1) :
    ∑ c : ClassGroup (𝓞 K), classSum ξ (representative hf c) q = thetaIdealSum ξ q := by
  let t (I : Ideal (𝓞 K)) := ξ.toFun I * q ^ absNorm I
  have hs : Summable fun I : good f ↦ t I.val :=
    (summable_thetaIdealSum hK hd ξ hf hq).subtype _
  have ht : Function.support t ⊆ (good f : Set (Ideal (𝓞 K))) := by
    intro I h
    have hξ : ξ.toFun I ≠ 0 := fun e ↦ h (by simp [t,e])
    have hi : I ≠ ⊥ := fun e ↦ hξ (e ▸ ξ.map_bot)
    exact mem_good.mpr ⟨hi,(ξ.ne_zero_iff I hi).mp hξ⟩
  have he := (hs.hasSum.tsum_fiberwise (idealClass f)).tsum_eq
  rw [tsum_fintype] at he
  refine Eq.trans ?_ (he.trans (tsum_subtype_eq_of_support_subset ht))
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  unfold classSum Ideals
  rw [representative_spec]
  rfl

/-- The factor in the principal-ideal norm is integral throughout the ideal. -/
theorem norm_dvd (J : Ideal (𝓞 K)) {a : 𝓞 K} (ha : a ∈ J) :
    absNorm J ∣ absNorm (span {a}) :=
  map_dvd absNorm (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr ha))

/-- The weight-one polynomial times the Gaussian, written using integral powers of `q`. -/
def latticeSum (σ : K →+* ℂ) (J : good f) (u : (𝓞 K ⧸ f)ˣ) (q : ℂ) : ℂ :=
  ∑' t : ↥(J.val * f), let a := (lift J u).val + t.val
    σ (a : K) * q ^ (absNorm (span {a}) / absNorm J.val)

private def genTerm (ξ : HeckeChar K σ f) (J : good f) (q : ℂ) (a : Generators J) : ℂ :=
  ξ.toFun (span {a.val.val}) / ξ.toFun J.val *
    q ^ (absNorm (span {a.val.val}) / absNorm J.val)

private theorem genTerm_generate (ξ : HeckeChar K σ f) (J : good f) (q : ℂ)
    (p : Ideals J × (𝓞 K)ˣ) :
    genTerm ξ J q (generatorsEquiv J p) = ξ.toFun p.1.val.val * q ^ absNorm p.1.val.val := by
  have hn := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr (mem_good.mp J.property).1)
  have he := (ξ.ne_zero_iff J.val (mem_good.mp J.property).1).mpr (mem_good.mp J.property).2
  rw [genTerm, span_generatorsEquiv, ξ.map_mul, mul_div_cancel_right₀ _ he, map_mul,
    Nat.mul_div_cancel _ hn]

theorem finite_units (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) :
    Finite (𝓞 K)ˣ := by
  have h := NumberField.discr_ne_zero K
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero (by omega) hK
  apply Nat.finite_of_card_ne_zero
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK]
  split_ifs <;> decide

private theorem genTerm_hasSum (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) (J : good f) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (genTerm ξ J q) ((Nat.card (𝓞 K)ˣ : ℂ) * classSum ξ J q) := by
  let := finite_units hK hd
  let := Fintype.ofFinite (𝓞 K)ˣ
  let t (I : Ideals J) := ξ.toFun I.val.val * q ^ absNorm I.val.val
  have hs : Summable t := ((summable_thetaIdealSum hK hd ξ hf hq).subtype
    (fun I ↦ I ∈ good f)).subtype _
  have hp : Summable fun p : Ideals J × (𝓞 K)ˣ ↦ t p.1 := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    refine ⟨fun I ↦ (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      hs.norm.mul_left (Fintype.card (𝓞 K)ˣ : ℝ)
  rw [← (generatorsEquiv J).hasSum_iff]
  simp only [Function.comp_def, genTerm_generate]
  convert hp.hasSum using 1
  rw [hp.tsum_prod]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, tsum_mul_left,
    Nat.card_eq_fintype_card, t, classSum]

/-- The finite part has the inverse convention in the ideal character series. -/
theorem principal_value (ξ : HeckeChar K σ f) (a : elements f) :
    ξ.toFun (span {a.val}) = σ (a.val : K) / (part ξ (residue f a)).val := by
  have h := congrArg Units.val (part_spec ξ a)
  change ξ.toFun (span {a.val}) = (↑(infinity σ f a / part ξ (residue f a)) : ℂ) at h
  rw [h, Units.val_div_eq_div_val]
  rfl

private theorem genTerm_translate (ξ : HeckeChar K σ f) (J : good f) (u : (𝓞 K ⧸ f)ˣ)
    (q : ℂ) :
    ∑' a : ResidueFiber J u, genTerm ξ J q a.val =
      (ξ.toFun J.val * (part ξ u).val)⁻¹ * latticeSum σ J u q := by
  rw [← (translateEquiv ξ.ne_top J u).tsum_eq, latticeSum, ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  let a := translateEquiv ξ.ne_top J u t
  change genTerm ξ J q a.val = _
  rw [genTerm, principal_value, a.property]
  change σ (a.val.val.val : K) / (part ξ u).val / ξ.toFun J.val *
    q ^ (absNorm (span {a.val.val.val}) / absNorm J.val) =
    _ * (σ (a.val.val.val : K) * q ^ (absNorm (span {a.val.val.val}) / absNorm J.val))
  rw [mul_inv]
  ring

/-- Class by class the lattice translates account for precisely the unit multiplicity. -/
theorem card_mul_classSum [Fintype (𝓞 K ⧸ f)ˣ]
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) (J : good f) {q : ℂ} (hq : ‖q‖ < 1) :
    (Nat.card (𝓞 K)ˣ : ℂ) * classSum ξ J q =
      ∑ u : (𝓞 K ⧸ f)ˣ, (ξ.toFun J.val * (part ξ u).val)⁻¹ * latticeSum σ J u q := by
  have e := ((genTerm_hasSum hK hd ξ hf J hq).tsum_fiberwise
    (fun a : Generators J ↦ residue f a.val)).tsum_eq
  rw [tsum_fintype] at e
  exact e.symm.trans (Finset.sum_congr rfl fun u _ ↦ genTerm_translate ξ J u q)

/-- The convergent ideal series as a finite linear combination of translated ideal sums. -/
theorem thetaIdealSum_eq_latticeSums [Fintype (𝓞 K ⧸ f)ˣ]
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) {q : ℂ} (hq : ‖q‖ < 1) :
    thetaIdealSum ξ q = (Nat.card (𝓞 K)ˣ : ℂ)⁻¹ *
      ∑ c : ClassGroup (𝓞 K), ∑ u : (𝓞 K ⧸ f)ˣ,
        (ξ.toFun (representative hf c).val * (part ξ u).val)⁻¹ *
          latticeSum σ (representative hf c) u q := by
  let := finite_units hK hd
  have hne : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel_left₀ hne, ← sum_classSum hK hd ξ hf hq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ card_mul_classSum hK hd ξ hf _ hq

end ThetaClasses
end

end Paper60.CMBridgeWork.IdealCharacters
