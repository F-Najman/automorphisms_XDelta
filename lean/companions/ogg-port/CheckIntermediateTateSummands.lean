import CheckIntermediateTateInvariants

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggJacobianAudit
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℤ_[p] k]

local notation "W₁" => k ⊗[ℤ_[p]] TateModule p (JOne M)
local notation "WΔ" => k ⊗[ℤ_[p]] TateModule p (JH M H)

variable {I : Type} (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable (δ : I → H → k)

/-- Labels whose diamond scalars are all one on the indicated subgroup. -/
abbrev DiamondTrivialLabels {I U k : Type} [One k] (δ : I → U → k) :=
  {i : I // ∀ h : U, δ i h = 1}

local notation "IΔ" => DiamondTrivialLabels δ

/-- In a product decomposition on which the diamonds act by scalars, the
invariant submodule is the product over the labels with trivial character. -/
def diamondFixedTateEquiv_trivialSummands (b : W₁ ≃ₗ[k] ∀ i, V i)
    (hb : ∀ (h : H) (x : W₁) (i : I),
      b (oneDiamondTate M p k (diamondRepresentative M h) x) i = δ i h • b x i) :
    diamondFixedTateSubmodule M H p k ≃ₗ[k] ∀ i : IΔ, V i.val := by
  classical
  let r : diamondFixedTateSubmodule M H p k →ₗ[k] ∀ i : IΔ, V i.val :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp
      (b.toLinearMap.comp (diamondFixedTateSubmodule M H p k).subtype)
  have hzero (x : diamondFixedTateSubmodule M H p k) (i : I) (hi : ¬ ∀ h : H, δ i h = 1) :
      b x.val i = 0 := by
    obtain ⟨h, hh⟩ := not_forall.mp hi
    have hx := (mem_diamondFixedTateSubmodule M H p k x.val).mp x.property h
    have he := hb h x.val i
    rw [hx] at he
    have hz : (δ i h - 1) • b x.val i = 0 := by rw [sub_smul, one_smul, ← he, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hh)
  refine LinearEquiv.ofBijective r ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    apply b.injective
    funext i
    by_cases hi : ∀ h : H, δ i h = 1
    · exact congrFun he ⟨i, hi⟩
    · rw [hzero x i hi, hzero y i hi]
  · intro y
    let v (i : I) : V i := if hi : ∀ h : H, δ i h = 1 then y ⟨i, hi⟩ else 0
    have hv : b.symm v ∈ diamondFixedTateSubmodule M H p k := by
      apply (mem_diamondFixedTateSubmodule M H p k _).mpr
      intro h
      apply b.injective
      funext i
      rw [hb, b.apply_symm_apply]
      by_cases hi : ∀ h : H, δ i h = 1
      · rw [hi h, one_smul]
      · have hv₀ : v i = 0 := dite_eq_right hi
        rw [hv₀, smul_zero]
    refine ⟨⟨b.symm v, hv⟩, ?_⟩
    funext i
    change b (b.symm v) i.val = y i
    rw [b.apply_symm_apply]
    exact dite_eq_left i.property

/-- An arithmetic decomposition at level `X_1(M)` with scalar diamond action
restricts by the condition `δ|H = 1`. Pullback retains the Galois action and
all good-prime Hecke eigenvalues on the surviving coordinates. The final
identity is for the inverse diamond label in the paper’s normalization. -/
theorem exists_intermediateTateEquiv_trivialSummands
    (b : W₁ ≃ₗ[k] ∀ i, V i)
    (ρ : (i : I) → Gal → Module.End k (V i))
    (hρ : ∀ (s : Gal) (x : W₁) (i : I), b (oneGaloisTate M p k s x) i = ρ i s (b x i))
    (η : I → (ZMod M)ˣ → k)
    (hη : ∀ (d : ℕ) (hd : d.Coprime M) (x : W₁) (i : I),
      b (oneDiamondTate M p k d x) i = η i (ZMod.unitOfCoprime d hd)⁻¹ • b x i)
    (a : I → Nat.Primes → k)
    (ha : ∀ (ℓ : Nat.Primes), ¬ ℓ.val ∣ M → ∀ (x : W₁) (i : I),
      b (oneHeckeTate M p k ℓ x) i = a i ℓ • b x i) :
    let J := DiamondTrivialLabels (fun i (h : H) => η i h.val⁻¹)
    ∃ e : WΔ ≃ₗ[k] ∀ i : J, V i.val,
      (∀ (x : WΔ) (i : J), e x i = b (baseChangedTateMap p k (intermediatePullback M H) x) i.val) ∧
      (∀ (s : Gal) (x : WΔ) (i : J),
        e ((JH.tateGaloisRep M H p s).baseChange k x) i = ρ i.val s (e x i)) ∧
      (∀ (ℓ : Nat.Primes), ¬ ℓ.val ∣ M → ∀ (x : WΔ) (i : J),
        e (intermediateHeckeTate M H p k ℓ x) i = a i.val ℓ • e x i) ∧
      ∀ (d : (ZMod M)ˣ) (x : WΔ) (i : J),
        e ((JH.tateEnd M H p (diamondHBar M H d⁻¹)).baseChange k x) i = η i.val d • e x i := by
  obtain ⟨e, he, hg, ht, hd⟩ := exists_intermediateTateEquiv_diamondFixed_operators M H p k
  let δ : I → H → k := fun i h => η i h.val⁻¹
  have hb (h : H) (x : W₁) (i : I) :
      b (oneDiamondTate M p k (diamondRepresentative M h) x) i = δ i h • b x i := by
    have hc : (diamondRepresentative M h).Coprime M := ZMod.val_coe_unit_coprime h.val
    have hu : ZMod.unitOfCoprime (diamondRepresentative M h) hc = h.val := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime]
      exact ZMod.natCast_zmod_val _
    simpa only [hu] using hη (diamondRepresentative M h) hc x i
  let r := diamondFixedTateEquiv_trivialSummands M H p k V δ b hb
  refine ⟨e.trans r, ?_, ?_, ?_, ?_⟩
  · intro x i
    change b (e x : W₁) i.val = _
    rw [he]
  · intro s x i
    change b (e ((JH.tateGaloisRep M H p s).baseChange k x) : W₁) i.val = ρ i.val s (b (e x : W₁) i.val)
    rw [← hg]
    exact hρ s (e x : W₁) i.val
  · intro ℓ hℓ x i
    change b (e (intermediateHeckeTate M H p k ℓ x) : W₁) i.val = a i.val ℓ • b (e x : W₁) i.val
    rw [← ht ℓ hℓ]
    exact ha ℓ hℓ (e x : W₁) i.val
  · intro d x i
    let n := (↑d⁻¹ : ZMod M).val
    have hn : n.Coprime M := ZMod.val_coe_unit_coprime d⁻¹
    have hunit : ZMod.unitOfCoprime n hn = d⁻¹ := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime]
      exact ZMod.natCast_zmod_val _
    change b (e (intermediateDiamondTate M H p k d⁻¹ x) : W₁) i.val =
      η i.val d • b (e x : W₁) i.val
    rw [← hunit, ← hd n hn]
    simpa only [hunit, inv_inv] using hη n hn (e x : W₁) i.val

#print axioms diamondFixedTateEquiv_trivialSummands
#print axioms exists_intermediateTateEquiv_trivialSummands

end
end Paper60.OggPort
