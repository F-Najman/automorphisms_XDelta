import Paper60.CMBridgeWork.PrimitiveFiber

/-! # Rigidity of ideal characters of infinity type σ

A nonzero value at a prime ideal determines that prime ideal. After raising to
a suitable power the ideal is principal and the character value is the image
under σ of a generator. This rules out interchanging the two split primes.
We also check recovery of the modulus from the original definition of primitivity. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

variable {g : Ideal (𝓞 K)}

theorem power_generator (ξ : HeckeChar K σ f) (hf : f ≠ ⊥)
    (I : Ideal (𝓞 K)) (h : ξ.toFun I ≠ 0) :
    ∃ (m : ℕ) (a : 𝓞 K), 0 < m ∧ I^m = span {a} ∧ ξ.toFun I ^ m = σ (a : K) := by
  have hi : I ≠ ⊥ := fun e ↦ h (e ▸ ξ.map_bot)
  let J : good f := ⟨I,mem_good.mpr ⟨hi,(ξ.ne_zero_iff I hi).mp h⟩⟩
  obtain ⟨r,hr,h₁⟩ := (isOfFinOrder_of_finite (idealClass f J)).exists_pow_eq_one
  rw [← map_pow,class_one] at h₁
  obtain ⟨b,hb⟩ := h₁
  have := Ring.HasFiniteQuotients.finiteQuotient hf
  obtain ⟨s,hs,h₂⟩ := (isOfFinOrder_of_finite (residue f b)).exists_pow_eq_one
  rw [← map_pow] at h₂
  have he : J^(r*s) = principal f (b^s) := by rw [map_pow,hb,pow_mul]
  refine ⟨r*s,(b^s).val,mul_pos hr hs,?_,?_⟩
  · have e := congrArg Subtype.val he
    change (good f).subtype (J ^ (r*s)) = span {(b^s).val} at e
    rw [map_pow] at e
    exact e
  · have e := part_spec ξ (b^s)
    rw [← he,map_pow] at e
    change onIdeals ξ J ^ (r*s) = infinity σ f (b^s) / part ξ (residue f (b^s)) at e
    rw [h₂,map_one,div_one] at e
    have e' := congrArg Units.val e
    rw [Units.val_pow_eq_pow_val] at e'
    exact e'

theorem prime_separation (ξ : HeckeChar K σ f) (η : HeckeChar K σ g)
    (hf : f ≠ ⊥) (hg : g ≠ ⊥) {P Q : Ideal (𝓞 K)} (hP : P.IsPrime) (hQ : Q.IsPrime)
    (hne : P ≠ Q) (h : ξ.toFun P = η.toFun Q) : ξ.toFun P = 0 := by
  by_contra h₀
  obtain ⟨m,a,hm,ha,ea⟩ := power_generator ξ hf P h₀
  obtain ⟨n,b,hn,hb,eb⟩ := power_generator η hg Q (h ▸ h₀)
  have he : a ^ n = b ^ m := by
    have e : (a : K)^n = (b : K)^m := by
      apply σ.injective
      rw [map_pow,map_pow, ← ea, ← eb,h,← pow_mul,← pow_mul,mul_comm]
    exact_mod_cast e
  have ep : P ^ (m*n) = Q ^ (m*n) := by
    rw [pow_mul,ha,Ideal.span_singleton_pow,he,← Ideal.span_singleton_pow,← hb,
      ← pow_mul,mul_comm]
  have hP0 : P ≠ ⊥ := fun e ↦ h₀ (e ▸ ξ.map_bot)
  apply hne
  apply (hP.isMaximal hP0).eq_of_le hQ.ne_top
  intro x hx
  apply hQ.mem_of_pow_mem (n := m*n)
  exact (Ideal.pow_le_self (mul_pos hm hn).ne') (ep ▸ Ideal.pow_mem_pow hx (m*n))

theorem support_sup (ξ : HeckeChar K σ f) (η : HeckeChar K σ g)
    (he : ∀ I, ξ.toFun I = η.toFun I) (I : Ideal (𝓞 K)) (hi : I ≠ ⊥) :
    I ⊔ (f ⊔ g) = ⊤ → I ⊔ f = ⊤ := by
  intro h
  by_contra hc
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal _ hc
  have hP0 : P ≠ ⊥ := fun e ↦ hi (bot_unique ((le_sup_left.trans hIP).trans e.le))
  have hPξ : ξ.toFun P = 0 := by
    by_contra hn
    exact hP.ne_top ((sup_eq_left.mpr (le_sup_right.trans hIP)).symm.trans
      ((ξ.ne_zero_iff _ hP0).mp hn))
  rw [he] at hPξ
  have hg : g ≤ P := by
    by_contra hg
    have ht : P ⊔ g = ⊤ := by
      by_contra h'
      exact hg (le_sup_right.trans (hP.eq_of_le h' le_sup_left).ge)
    exact (η.ne_zero_iff _ hP0).mpr ht hPξ
  exact hP.ne_top (top_unique (h.ge.trans (by rw [← sup_assoc]; exact sup_le hIP hg)))

/-- If the values agree everywhere, the common function is a character at
the gcd of the two moduli. -/
theorem gcd_character (ξ : HeckeChar K σ f) (η : HeckeChar K σ g)
    (he : ∀ I, ξ.toFun I = η.toFun I) :
    ∃ ζ : HeckeChar K σ (f ⊔ g), ∀ I, ζ.toFun I = ξ.toFun I := by
  refine ⟨{
    toFun := ξ.toFun
    map_top := ξ.map_top
    map_mul := ξ.map_mul
    map_bot := ξ.map_bot
    ne_zero_iff := fun I hi ↦ (ξ.ne_zero_iff I hi).trans ⟨fun h ↦ top_unique
      (h.ge.trans (sup_le_sup_left le_sup_left _)),support_sup ξ η he I hi⟩
    map_span := ?_ }, fun _ ↦ rfl⟩
  intro a ha h
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp h
  let b := y+1
  have hb : b-1 ∈ g := by simpa [b]
  have hb0 : b ≠ 0 := by
    intro ez
    exact η.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa [ez] using g.neg_mem hb))
  have hcop : span {b} ⊔ f = ⊤ := by
    apply (ξ.ne_zero_iff _ (by rwa [ne_eq,Ideal.span_singleton_eq_bot])).mp
    rw [he,η.map_span b hb0 hb,map_ne_zero]
    exact_mod_cast hb0
  have e := ξ.map_span_mul_eq hb0 ha
    (by rw [show b-a = -x by unfold b; linear_combination hxy]; exact f.neg_mem hx) hcop
  rw [he (span {b}),η.map_span b hb0 hb,mul_comm] at e
  exact (mul_right_cancel₀ (show σ (b : K) ≠ 0 by rw [map_ne_zero]; exact_mod_cast hb0) e).symm

theorem primitive_ext (x y : PrimChar K σ) (he : ∀ I, x.2.val.toFun I = y.2.val.toFun I) :
    x = y := by
  obtain ⟨f,ξ,hξ⟩ := x
  obtain ⟨g,η,hη⟩ := y
  change ∀ I, ξ.toFun I = η.toFun I at he
  obtain ⟨ζ,hζ⟩ := gcd_character ξ η he
  have h₁ := hξ _ ζ le_sup_left (fun I _ ↦ hζ I)
  have h₂ := hη _ ζ le_sup_right (fun I _ ↦ (hζ I).trans (he I))
  have : f = g := h₁.symm.trans h₂
  subst g
  have e : ξ = η := onIdeals_injective (MonoidHom.ext fun I ↦ Units.ext (he I.val))
  subst η
  rfl

end
end Paper60.CMBridgeWork.IdealCharacters
