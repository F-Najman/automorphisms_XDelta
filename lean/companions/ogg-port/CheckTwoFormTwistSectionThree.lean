import CheckTwoFormTwistComplete

/-! Corollary 3.4 on the arithmetic Fourier field of squarefree X₀
and Proposition 3.5 on the compact analytic Picard group. The hypothesis
on the genus is the numerical condition (CM) when the CM part is empty. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Paper60.GonalityBridge Paper60.Hecke
open TauCeti.RiemannSurface
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable (M : ℕ) [NeZero M]
local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "Fa" => xHFunctionFieldBar M H₀
local notation "Γ" => gammaDelta M H₀
local notation "D" => arithmeticDiamond M H₀

local instance : CompactSpace (Analytic.Curve Γ) :=
  (gammaDelta M H₀).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Corollary 3.4 for squarefree X₀ of genus at least two, on the
arithmetic Fourier field over the algebraic closure of the rationals. -/
theorem squarefreeTop_fourierAut_corollary34
    (hM : Squarefree M) (hg : 2 ≤ Analytic.genus Γ)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) (a : Fa ≃ₐ[ℚbar] Fa) :
    FourierAutDescendsToCyclotomic M κ H₀ a ∧
      (∀ s t : Gal, levelCyclotomicCharacter M κ s = levelCyclotomicCharacter M κ t →
        cyclotomicDiamondConj M H₀ κ s a = cyclotomicDiamondConj M H₀ κ t a) ∧
      ∀ (d : (ZMod M)ˣ) (s : Gal), levelCyclotomicCharacter M κ s = d ^ 2 →
        cyclotomicDiamondConj M H₀ κ s a = D d * a * (D d)⁻¹ := by
  classical
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (M + 1)
  let : Fact p.Prime := ⟨hpr⟩
  have hpM : ¬ p ∣ M := fun hd => (Nat.not_lt_of_ge (Nat.le_of_dvd (NeZero.pos M) hd)) hp
  let S : Set ℕ := {p}
  let k := PadicAlgCl p
  let I := IntermediateTateEigencharacters M H₀ S p k
  let T := intermediateGoodTateOperator M H₀ S p k
  let : Module.Finite ℤ_[p] (TateModule p (JH M H₀)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH M p H₀).1
  let : Fintype I := (heckeEigenspace_iSupIndep T (fun a : GoodHeckeGen M S → k => a)
    Function.injective_id).fintypeNeBotOfFiniteDimensional
  obtain ⟨P, _, ⟨R⟩⟩ := exists_squarefreeTop_nonCMRealization (p := p) (S := S)
    (hS := Set.finite_singleton p) (Set.mem_singleton p) hM hpM κ
  let J := Σ a : I, Fin (P a).copies
  let V : J → Type := fun i => ↥(P i.1).Space
  let : ∀ i : J, AddCommGroup (V i) := fun _ => Submodule.addCommGroup _
  let : ∀ i : J, FiniteDimensional k (V i) := fun i =>
    Module.finite_of_finrank_pos (by
      change 0 < Module.finrank (PadicAlgCl p) (P i.1).Space
      rw [(P i.1).finrank_space]
      decide)
  refine fourierAut_corollary34_of_cmProjection M H₀ p k (I := J) (V := V)
    κ IsAlgClosed.lift R ?_ (gCM := 0) ?_ ?_ a
  · exact fun _ => ⟨0, Subsingleton.elim _ _⟩
  · simp
  · omega

/-- The marked compact analytic Picard identity of Proposition 3.5 for
squarefree X₀. The Galois lift is arbitrary with prescribed cyclotomic
image. Both analytic automorphisms are obtained from the Fourier action. -/
theorem squarefreeTop_markedAnalyticHeckePicard_proposition35
    (hM : Squarefree M) (hg : 2 ≤ Analytic.genus Γ) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ M)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (s : Gal) (hs : levelCyclotomicCharacter M κ s = primeDiamond hℓ)
    (a : Fa ≃ₐ[ℚbar] Fa) :
    ∃ u v : Analytic.Aut Γ, AnalyticAutDescends M H₀ ι u a ∧
      AnalyticAutDescends M H₀ ι v (cyclotomicDiamondConj M H₀ κ s a) ∧
      let T := markedAnalyticHeckePicard M H₀ ℓ hℓ (goodPrimeDiamondRepresentative M ℓ hℓ)
      T.comp (analyticBiholomorphPicZero u) = (analyticBiholomorphPicZero v).comp T := by
  obtain ⟨_, hgal, hd⟩ := squarefreeTop_fourierAut_corollary34 M hM hg κ a
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (ℓ + 1)
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨A, t, hA, ht⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  have htℓ := levelCyclotomicCharacter_of_isFrobeniusAt M κ hℓ A hA t ht
  have ht₂ : levelCyclotomicCharacter M κ (t * t) = (primeDiamond hℓ) ^ 2 := by
    rw [map_mul, htℓ, pow_two]
  obtain ⟨u, hu⟩ := exists_analyticAutDescends M H₀ ι a
  obtain ⟨v, hv⟩ := exists_analyticAutDescends M H₀ ι (cyclotomicDiamondConj M H₀ κ t a)
  let x₀ : Analytic.Curve Γ := Subgroup.CompactifiedQuotient.ofCusp
    ((gammaDelta M H₀).cuspOrbitOfSL2Z 1)
  rw [hgal s t (hs.trans htℓ.symm)]
  exact ⟨u, v, hu, hv, markedAnalyticHeckePicard_twisted_of_cyclotomicConj M H₀ p ℓ
    hℓ (Subgroup.mem_top _) (by omega) (goodPrimeDiamondRepresentative M ℓ hℓ)
    (goodPrimeDiamondRepresentative_label M ℓ hℓ) κ ι x₀ A hA t ht a u v hu hv (hd _ _ ht₂)⟩

/-- In coefficient coordinates the same identity uses the direct
Picard action of the correspondence and coefficient Galois conjugation.
This form is independent of the choice of Frobenius above the good prime. -/
theorem squarefreeTop_analyticHeckePicard_proposition35
    (hM : Squarefree M) (hg : 2 ≤ Analytic.genus Γ) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ M)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (s : Gal) (hs : levelCyclotomicCharacter M κ s = primeDiamond hℓ)
    (a : Fa ≃ₐ[ℚbar] Fa) :
    ∃ u v : Analytic.Aut Γ, AnalyticAutDescends M H₀ ι u a ∧
      AnalyticAutDescends M H₀ ι v (arithmeticAutGaloisConj M H₀ s a) ∧
      let T := picardAction M ℓ H₀ hℓ
      T.comp (analyticBiholomorphPicZero u) = (analyticBiholomorphPicZero v).comp T := by
  obtain ⟨_, hgal, hd⟩ := squarefreeTop_fourierAut_corollary34 M hM hg κ a
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (ℓ + 1)
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨A, t, hA, ht⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  have htℓ := levelCyclotomicCharacter_of_isFrobeniusAt M κ hℓ A hA t ht
  have ht₂ : levelCyclotomicCharacter M κ (t * t) = (primeDiamond hℓ) ^ 2 := by
    rw [map_mul, htℓ, pow_two]
  have hst : arithmeticAutGaloisConj M H₀ s a = arithmeticAutGaloisConj M H₀ t a := by
    have hh := hgal s t (hs.trans htℓ.symm)
    rw [cyclotomicDiamondConj, cyclotomicDiamondConj, hs, htℓ] at hh
    exact mul_left_cancel (mul_right_cancel hh)
  obtain ⟨u, hu⟩ := exists_analyticAutDescends M H₀ ι a
  obtain ⟨v, hv⟩ := exists_analyticAutDescends M H₀ ι (arithmeticAutGaloisConj M H₀ t a)
  obtain ⟨w, hw⟩ := exists_analyticAutDescends M H₀ ι (arithmeticAutGaloisConj M H₀ t⁻¹ a)
  let x₀ : Analytic.Curve Γ := Subgroup.CompactifiedQuotient.ofCusp
    ((gammaDelta M H₀).cuspOrbitOfSL2Z 1)
  rw [hst]
  exact ⟨u, v, hu, hv, analyticHeckePicard_twisted_of_cyclotomicConj M H₀ p ℓ
    hℓ (Subgroup.mem_top _) (by omega) (goodPrimeDiamondRepresentative M ℓ hℓ)
    (goodPrimeDiamondRepresentative_label M ℓ hℓ) κ ι x₀ A hA t ht a u v w hu hv hw (hd _ _ ht₂)⟩

#print axioms squarefreeTop_analyticHeckePicard_proposition35
#print axioms squarefreeTop_fourierAut_corollary34
#print axioms squarefreeTop_markedAnalyticHeckePicard_proposition35

end
end Paper60.OggPort
