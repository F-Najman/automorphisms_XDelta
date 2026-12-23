import Paper60.CMBridgeWork.LocalCharacterCount.Result

/-! # Extending principal-ideal characters (Lemma 6.2)

The source here may be a monoid. This lets us keep the integral-ideal convention of
`CMThetaForms.HeckeChar`. First pass to ratios in the ambient abelian group, then use
divisibility of the nonzero complex numbers. -/

namespace Paper60.CMBridgeWork.CharacterExtension

noncomputable section

@[instance_reducible] private def complexDivisible : DivisibleBy (Additive ℂˣ) ℕ :=
  divisibleByOfSMulRightSurj (Additive ℂˣ) ℕ fun {n} hn x ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have h : z ≠ 0 := by
      intro h
      rw [h, zero_pow hn] at hz
      exact x.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z h), ?_⟩
    change Units.mk0 z h ^ n = x.toMul
    exact Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hz)

private theorem groupExtension {H G : Type} [CommGroup H] [CommGroup G]
    (j : H →* G) (hj : Function.Injective j) (φ : H →* ℂˣ) :
    ∃ F : G →* ℂˣ, ∀ h, F (j h) = φ h := by
  let := complexDivisible
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive ℂˣ)
  let := (Module.Baer.of_divisible (Additive ℂˣ)).injective
  obtain ⟨L, hL⟩ := Module.Injective.out (MonoidHom.toAdditive j).toIntLinearMap
    (show Function.Injective _ from fun a b h ↦ Additive.toMul.injective (hj h))
    (MonoidHom.toAdditive φ).toIntLinearMap
  exact ⟨MonoidHom.toAdditive.symm L.toAddMonoidHom, fun h ↦ hL (Additive.ofMul h)⟩

/-- Descend along a surjective monoid map, without inverses in its source. -/
theorem descend {A B : Type} [Monoid A] [Monoid B] (q : A →* B)
    (hq : Function.Surjective q) (φ : A →* ℂˣ)
    (hφ : ∀ a b, q a = q b → φ a = φ b) :
    ∃ F : B →* ℂˣ, ∀ a, F (q a) = φ a := by
  choose s hs using hq
  have he (a : A) : φ (s (q a)) = φ a := hφ _ _ (hs _)
  have h1 : φ (s 1) = 1 := by rw [← map_one q, he, map_one]
  have hm (x y : B) : φ (s (x * y)) = φ (s x) * φ (s y) := by
    rw [← map_mul]; exact hφ _ _ (by rw [hs, map_mul, hs, hs])
  exact ⟨⟨⟨fun x ↦ φ (s x), h1⟩, hm⟩, he⟩

/-- A character on a submonoid of an abelian group extends to the group. We present
the submonoid by generators `j a` and check all relations via `hφ`. -/
theorem extend {A G : Type} [CommMonoid A] [CommGroup G] (j : A →* G) (φ : A →* ℂˣ)
    (hφ : ∀ a b, j a = j b → φ a = φ b) :
    ∃ F : G →* ℂˣ, ∀ a, F (j a) = φ a := by
  let H : Subgroup G := {
    carrier := {g | ∃ a b, j a / j b = g}
    one_mem' := ⟨1, 1, div_self' _⟩
    mul_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
      exact ⟨a*c,b*d,by rw [map_mul, map_mul, div_mul_div_comm]⟩
    inv_mem' := by
      rintro _ ⟨a,b,rfl⟩
      exact ⟨b,a,by rw [inv_div]⟩ }
  let q : A × A →* H := {
    toFun := fun x ↦ ⟨j x.1 / j x.2, x.1, x.2, rfl⟩
    map_one' := Subtype.ext (div_self' _)
    map_mul' := fun x y ↦ Subtype.ext (by
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul, div_mul_div_comm]) }
  have hq : Function.Surjective q := by
    rintro ⟨_,a,b,rfl⟩
    exact ⟨(a,b),rfl⟩
  let ψ := (φ.comp (MonoidHom.fst A A)) / (φ.comp (MonoidHom.snd A A))
  have hψ (x y : A × A) (h : q x = q y) : ψ x = ψ y := by
    have e : j x.1 / j x.2 = j y.1 / j y.2 := congrArg Subtype.val h
    change φ x.1 / φ x.2 = φ y.1 / φ y.2
    rw [div_eq_div_iff_mul_eq_mul, ← map_mul, ← map_mul]
    exact hφ _ _ (by rw [map_mul, map_mul]; exact div_eq_div_iff_mul_eq_mul.mp e)
  obtain ⟨ρ,hρ⟩ := descend q hq ψ hψ
  obtain ⟨F,hF⟩ := groupExtension H.subtype Subtype.val_injective ρ
  refine ⟨F, fun a ↦ ?_⟩
  have eq := (hF (q (a,1))).trans (hρ _)
  change F (j a / j 1) = φ a / φ 1 at eq
  simpa using eq

/-- A character of integral ideals trivial on principal ideals descends to the class group.
To compare representatives we multiply both by a representative of the inverse class. -/
theorem descendClass {A G : Type} [CommMonoid A] [CommGroup G] (q : A →* G)
    (hq : Function.Surjective q) (φ : A →* ℂˣ) (hφ : ∀ a, q a = 1 → φ a = 1) :
    ∃ F : G →* ℂˣ, ∀ a, F (q a) = φ a := by
  apply descend q hq φ
  intro a b hab
  obtain ⟨c, hc⟩ := hq (q b)⁻¹
  apply mul_right_cancel (b := φ c)
  rw [← map_mul, ← map_mul, hφ _ (by rw [map_mul, hab, hc, mul_inv_cancel]),
    hφ _ (by rw [map_mul, hc, mul_inv_cancel])]

end
end Paper60.CMBridgeWork.CharacterExtension
