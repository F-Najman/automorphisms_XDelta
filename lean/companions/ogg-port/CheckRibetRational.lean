import CheckRibetWeights

/-! # The rational part of the ray relation from the determinant -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.RibetRestriction CMBridgeWork.IdealCharacters
open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti.Multiquadratic ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

open NumberField Ideal CMThetaForms TauCeti
open scoped NumberField
open scoped Classical

variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]

namespace Ribet

variable (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime]

variable {ι : ℂ ≃+* PadicAlgCl p} {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ}


variable {g : Newform N 2}

theorem product_mul (v : Ideal (𝓞 K) → ℂˣ) {I J : Ideal (𝓞 K)} (hi : I ≠ ⊥)
    (hj : J ≠ ⊥) : primeProduct v (I * J) = primeProduct v I * primeProduct v J := by
  simp [primeProduct,UniqueFactorizationMonoid.normalizedFactors_mul
    (show I ≠ 0 from hi) (show J ≠ 0 from hj)]

theorem rational_prime (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (flip : ℕ → Bool)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hN : ¬ ℓ ∣ N) (hℓD : ¬ ℓ ∣ D) (hp : ℓ ≠ p) :
    (primeProduct (weight hd κ ι ψ flip) (span {(ℓ : 𝓞 K)}) : ℂ) =
      (kroneckerSym (-(D : ℤ)) ℓ : ℂ) * (ℓ * g.dirichletLift (ℓ : ZMod N)) := by
  obtain ⟨A,hA,hF⟩ := frob_good hℓ
  have hs := cmSign_frobenius hd κ hℓ (by simpa) A hA _ hF
  apply ι.injective
  rcases Int.units_eq_one_or (cmSign hd κ (frob ℓ)) with h | h
  · have hs' : kroneckerSym (-(D : ℤ)) ℓ = 1 := by rw [← hs,h]; rfl
    have hu := MonoidHom.mem_ker.mpr h
    obtain ⟨Q,hQ⟩ := first_spec hK hD hℓ hs'
    have hw := weight_pair hd κ (ι := ι) (ψ := ψ) flip hℓ hu hQ
    obtain ⟨hP,hQ,_,np,nq,hfac⟩ := hQ
    have hP0 := absNorm_eq_zero_iff.not.mp (np.trans_ne hℓ.ne_zero)
    have hQ0 := absNorm_eq_zero_iff.not.mp (nq.trans_ne hℓ.ne_zero)
    have he := (hg.split ℓ hℓ hN hp A hA _ hF hu _ (other_outside hd κ)
      (conjugate hd κ ⟨_,hu⟩).property).2
    rw [hs',Int.cast_one,one_mul,hfac,product_mul _ hP0 hQ0,
      primeProduct_prime _ hP0 hP,primeProduct_prime _ hQ0 hQ,
      Units.val_mul,map_mul,map_mul,map_natCast]
    exact (he.trans hw.2).symm
  · have hs' : kroneckerSym (-(D : ℤ)) ℓ = -1 := by rw [← hs,h]; rfl
    have hu : frob ℓ ∉ (cmSign hd κ).ker := by rw [MonoidHom.mem_ker,h]; decide
    obtain ⟨hP,hn⟩ := inert_prime_ideal hK hD hℓ (by simp [DimensionBridge.splitType,hs'])
    have hP0 := absNorm_eq_zero_iff.not.mp (hn.trans_ne (pow_ne_zero _ hℓ.ne_zero))
    have he := (hg.inert ℓ hℓ hN hp A hA _ hF hu (sq_mem hd κ _)).2
    rw [primeProduct_prime _ hP0 hP,weight_inert hd κ flip hn,hs',
      Int.cast_neg,Int.cast_one,neg_one_mul,map_neg,map_mul,map_natCast]
    exact (neg_eq_iff_eq_neg.mp he.symm)

theorem rational_product (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (flip : ℕ → Bool)
    {n : ℕ} (hn : n ≠ 0) (hc : n.Coprime (N * D * p)) :
    (primeProduct (weight hd κ ι ψ flip) (span {(n : 𝓞 K)}) : ℂ) =
      (fundamentalDiscriminantChar _ hd n : ℂ) * (n * g.dirichletLift (n : ZMod N)) := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one =>
    rw [Nat.cast_one,span_singleton_one,← Ideal.one_eq_top,primeProduct,
      UniqueFactorizationMonoid.normalizedFactors_one]
    simp
  | prime ℓ hℓ =>
    rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at hc
    have he := fundamentalDiscriminantChar_intCast hd (ℓ : ℤ)
    rw [Int.cast_natCast] at he
    rw [he]
    exact rational_prime hd κ hg hK hD flip hℓ (hℓ.coprime_iff_not_dvd.mp hc.1.1)
      (hℓ.coprime_iff_not_dvd.mp hc.1.2) (fun h ↦ hℓ.coprime_iff_not_dvd.mp hc.2 (h ▸ dvd_refl _))
  | mul a b ha hb =>
    obtain ⟨ha',hb'⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨hca,hcb⟩ := Nat.coprime_mul_iff_left.mp hc
    have hA := span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr ha' : (a : 𝓞 K) ≠ 0)
    have hB := span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hb' : (b : 𝓞 K) ≠ 0)
    rw [Nat.cast_mul,← span_singleton_mul_span_singleton,product_mul _ hA hB,Units.val_mul,
      ha ha' hca,hb hb' hcb]
    simp only [Nat.cast_mul,map_mul,Int.cast_mul]
    ring

/-- This part of reciprocity is unconditional. It handles all positive
rational generators congruent to one modulo N and D away from p. -/
theorem rational_ray (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) (flip : ℕ → Bool)
    {n : ℕ} (hn : n ≠ 0) (hc : n.Coprime (N * D * p))
    (hN : n ≡ 1 [MOD N]) (hm : n ≡ 1 [MOD D]) :
    (primeProduct (weight hd κ ι ψ flip) (span {(n : 𝓞 K)}) : ℂ) = n := by
  have h₁ := (ZMod.natCast_eq_natCast_iff n 1 N).mpr hN
  have h₂ := (ZMod.natCast_eq_natCast_iff n 1 (-(D : ℤ)).natAbs).mpr (by simpa)
  rw [rational_product hd κ hg hK hD flip hn hc,h₁,h₂]
  simp

#print axioms rational_prime
#print axioms rational_product
#print axioms rational_ray

end Ribet
end
end Paper60.OggPort
