import CheckNebentypusInertia

/-! # The obstruction to a stable line at split primes

The finite-exponent and coefficient-extension arguments are adapted from
FLT's `S_RibetIrr_exists_dickson_eval_eq_of_span_ne_top` (Apache 2.0,
see FLT-LICENSE). Instead of a global Dickson polynomial identity, Chebotarev
gives one split prime where a diagonal character is trivial. -/

open P2MW.S_RibetIrr_exists_dickson_eval_eq_of_span_ne_top
open RibetIrr.Core IsLocalRing Polynomial
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Nebentypus
noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

private theorem isOpen_ker_of_exponent {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (ψ : Gal →* Aˣ)
    (hopen : ∀ k : ℕ, IsOpen
      (((Units.map (Ideal.Quotient.mk (maximalIdeal A ^ k)).toMonoidHom).comp ψ).ker : Set Gal))
    {m : ℕ} (hm : m ≠ 0) (hpow : ∀ s, ψ s ^ m = 1) : IsOpen (ψ.ker : Set Gal) := by
  classical
  have hf : {u : Aˣ | u ^ m = 1 ∧ u ≠ 1}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (X_pow_sub_C_ne_zero
      (Nat.pos_of_ne_zero hm) (1 : A))).of_injOn (f := Units.val) ?_ Units.val_injective.injOn
    intro u hu
    have hu' := congrArg Units.val hu.1
    simpa [Polynomial.IsRoot, sub_eq_zero] using hu'
  let r (k : ℕ) := Units.map (Ideal.Quotient.mk (maximalIdeal A ^ k)).toMonoidHom
  have sep (u : Aˣ) (hu : u ^ m = 1 ∧ u ≠ 1) : ∃ k : ℕ, r k u ≠ 1 := by
    by_contra! h
    exact hu.2 (units_eq_one_of_forall_level u h)
  let k (u : Aˣ) := if h : u ^ m = 1 ∧ u ≠ 1 then (sep u h).choose else 0
  have he : (ψ.ker : Set Gal) = ⋂ u ∈ {u : Aˣ | u ^ m = 1 ∧ u ≠ 1},
      (((r (k u)).comp ψ).ker : Set Gal) := by
    ext s
    simp only [Set.mem_iInter, Set.mem_ofPred, SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
    constructor
    · intro hs u _
      rw [hs, map_one]
    · intro hs
      by_contra hn
      have h := And.intro (hpow s) hn
      have h' := hs (ψ s) h
      rw [show k (ψ s) = (sep _ h).choose from dite_eq_left h] at h'
      exact (sep _ h).choose_spec h'
  rw [he]
  exact hf.isOpen_biInter (fun u _ => hopen (k u))


private theorem exists_split_trace {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    (p : ℕ) [Fact p.Prime] (N : ℕ) [NeZero N] (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    (τ : GaloisRepAdic A) (hpA : (p : A) ∈ maximalIdeal A)
    (hunr : ∀ q : ℕ, q.Prime → ¬ q ∣ N → q ≠ p → τ.IsUnramifiedAt q)
    (a : ℕ → A) (E₀ : Finset ℕ)
    (hfrob : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ E₀ → ¬ ℓ ∣ N → (ℓ : ZMod N) = 1 →
      ∀ P : ValuationSubring (AlgebraicClosure ℚ), P.LiesOverPrime ℓ →
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, P.IsFrobeniusAt σ ℓ →
          LinearMap.charpoly (τ.ρ σ) = X ^ 2 - C (a ℓ) * X + C ((ℓ : A)))
    (η θ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* F)
    (htr : ∀ σ, LinearMap.trace F _ ((τ.ρ σ).baseChange F) = η σ + θ σ)
    (hdet : ∀ σ, LinearMap.det ((τ.ρ σ).baseChange F) = η σ * θ σ)
    (hη : ∀ σ, ∃ u : Aˣ, algebraMap A F u = η σ)
    (hηp : ∃ n : ℕ, 0 < n ∧ ∀ P : ValuationSubring (AlgebraicClosure ℚ), P.LiesOverPrime p →
      ∀ σ ∈ P.inertiaSubgroupIn ℚ, η σ ^ n = 1) :
    ∃ q : ℕ, q.Prime ∧ q ∉ E₀ ∧ ¬ q ∣ N ∧ (q : ZMod N) = 1 ∧ a q = q + 1 := by
  classical
  obtain ⟨n, hn, hηp⟩ := hηp
  have hinj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F

  set ψ := liftUnits F η hη with hψ
  have hopen := isOpen_ker_liftUnits_level F τ η θ hη htr hdet

  set κ := Nat.card (ResidueField A) with hκ
  set m : ℕ := n * ((κ - 1) * ∏ q ∈ N.primeFactors, (q - 1)) with hm
  have hκ2 : 2 ≤ κ := by
    let : Fintype (ResidueField A) := Fintype.ofFinite _
    rw [hκ, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hm0 : m ≠ 0 := by
    rw [hm]
    refine mul_ne_zero hn.ne' ?_
    apply mul_ne_zero (by omega)
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    omega

  have hη1 : ∀ σ, τ.ρ σ = 1 → η σ = 1 := by
    intro σ h1
    have ht := htr σ; have hd := hdet σ
    rw [h1, LinearMap.baseChange_one, LinearMap.trace_one, Module.finrank_baseChange,
      τ.finrank_eq] at ht
    rw [h1, LinearMap.baseChange_one, map_one] at hd
    have hsq : (η σ - 1) ^ 2 = 0 := by
      have e : (η σ - 1) ^ 2 = η σ * (η σ + θ σ) - η σ * θ σ - 2 * η σ + 1 := by ring
      rw [e, ← ht, ← hd]; push_cast; ring
    exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)

  have hinert : ∀ q : ℕ, q.Prime → ∀ P : ValuationSubring (AlgebraicClosure ℚ),
      P.LiesOverPrime q → ∀ t ∈ P.inertiaSubgroupIn ℚ, ψ t ^ m = 1 := by
    intro q hq P hP t ht
    by_cases hqp : q = p
    · subst hqp
      have h1 : ψ t ^ n = 1 := by
        apply Units.ext; apply hinj
        rw [Units.val_pow_eq_pow_val, map_pow, hψ, algebraMap_liftUnits, hηp P hP t ht,
          Units.val_one, map_one]
      rw [hm, pow_mul, h1, one_pow]
    by_cases hqN : q ∣ N
    ·
      apply units_eq_one_of_forall_level
      intro k
      have hlev := RibetIrr.Tame.level_pow_eq_one_of_mem_inertia (Fact.out) hpA ψ hopen hq hqp P hP ht k
      have hdvd : (q - 1) * (κ - 1) ∣ m := by
        rw [hm]
        refine Dvd.dvd.mul_left ?_ n
        rw [mul_comm]
        exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr
          ⟨hq, hqN, NeZero.ne N⟩))
      obtain ⟨c, hc⟩ := hdvd
      rw [map_pow, hc, pow_mul, hlev, one_pow]
    ·
      have h1 : τ.ρ t = 1 := hunr q hq hqN hqp P hP t ht
      have : ψ t = 1 := by
        apply Units.ext; apply hinj
        rw [hψ, algebraMap_liftUnits, hη1 t h1, Units.val_one, map_one]
      rw [this, one_pow]

  have hM := RibetIrr.Aux.pow_eq_one_of_forall_inertia ψ m hopen hinert

  have hker := isOpen_ker_of_exponent ψ hopen hm0 hM
  obtain ⟨q, P, σ, g, hq, hqS, hqN, hq1, hP, hσ, hψσ⟩ :=
    split_frobenius (N := N) E₀ 1 (fun _ _ => rfl) ψ.ker hker
  have hψ1 : ψ σ = 1 := by
    rw [MonoidHom.mem_ker, inv_one, one_mul, map_mul, map_mul, map_inv, mul_comm (ψ g),
      mul_assoc, mul_inv_cancel, mul_one] at hψσ
    exact hψσ
  have hησ : η σ = 1 := by
    rw [← algebraMap_liftUnits F η hη σ, ← hψ, hψ1, Units.val_one, map_one]
  obtain ⟨htrA, hdetA⟩ := trace_det_of_charpoly_eq τ.finrank_eq (τ.ρ σ) _ _
    (hfrob q hq hqS hqN hq1 P hP σ hσ)
  have ht := htr σ
  have hd := hdet σ
  rw [LinearMap.trace_baseChange, htrA, hησ] at ht
  rw [LinearMap.det_baseChange, hdetA, hησ, one_mul] at hd
  refine ⟨q, hq, hqS, hqN, hq1, hinj ?_⟩
  rw [map_add, map_one, ht, hd, add_comm]

/-- At every auxiliary prime off the level, the strict split-prime trace
bound precludes a stable line over any finite coefficient extension. -/
theorem span_of_split_traces
    (p : ℕ) [Fact p.Prime] (N : ℕ) [NeZero N]
    (𝒪 : Type) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Finite (ResidueField 𝒪)] [CharZero 𝒪]
    (K : Type) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (ρ : GaloisRepAdic 𝒪) (hp : (p : 𝒪) ∈ maximalIdeal 𝒪) (hpN : ¬ p ∣ N)
    (hunr : ∀ q : ℕ, q.Prime → ¬ q ∣ N → q ≠ p → ρ.IsUnramifiedAt q)
    (hflat : ρ.IsFlatAt p)
    (a : ℕ → 𝒪) (E₀ : Finset ℕ)
    (hfrob : ∀ q : ℕ, q.Prime → q ∉ E₀ → ¬ q ∣ N → (q : ZMod N) = 1 →
      ∀ P : ValuationSubring ℚbar, P.LiesOverPrime q →
        ∀ s : Gal, P.IsFrobeniusAt s q →
          LinearMap.charpoly (ρ.ρ s) = X ^ 2 - C (a q) * X + C (q : 𝒪))
    (hstrict : ∀ q : ℕ, q.Prime → q ∉ E₀ → ¬ q ∣ N → (q : ZMod N) = 1 → a q ≠ q + 1) :
    Submodule.span K (Set.range fun s => (ρ.ρ s).baseChange K) = ⊤ := by
  classical
  by_contra hspan


  obtain ⟨L, _i1, _i2, _i3, _i4, _i5, W, hW0, hW1, hWst⟩ := exists_stable_line_of_span_ne_top 𝒪 K ρ hspan

  obtain ⟨_dvr, _cpl, _finres, _frac, hφl, hinjL⟩ := RibetIrr.Aux.integralClosure_complete_dvr 𝒪 K L


  set φ : 𝒪 →+* integralClosure 𝒪 L := algebraMap 𝒪 (integralClosure 𝒪 L) with hφ
  obtain ⟨hunrL', hchL⟩ := transport_baseChangeAlong 𝒪 ρ φ hφl
  have hpL : ((p : ℕ) : integralClosure 𝒪 L) ∈ IsLocalRing.maximalIdeal _ := by
    have h := map_nonunit φ (p : 𝒪) hp
    rwa [map_natCast] at h

  obtain ⟨e, he⟩ := exists_genericFibre_equiv φ hφl ρ L
    (fun x => IsScalarTower.algebraMap_apply 𝒪 (integralClosure 𝒪 L) L x)

  have hflatL := GaloisRepAdic.isFlatAt_baseChangeAlong_of_finite_residueField φ hφl ρ hflat
  generalize hρLdef : ρ.baseChangeAlong φ hφl = ρL at hflatL hunrL' hchL e he
  have hunrL : ∀ q : ℕ, q.Prime → ¬ q ∣ N → q ≠ p → ρL.IsUnramifiedAt q :=
    fun q hq hqN hqp => hunrL' q (hunr q hq hqN hqp)
  set aL : ℕ → integralClosure 𝒪 L := fun ℓ => φ (a ℓ) with haL
  have hfrobL : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ E₀ → ¬ ℓ ∣ N → (ℓ : ZMod N) = 1 →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ →
          LinearMap.charpoly (ρL.ρ σ) =
            X ^ 2 - C (aL ℓ) * X + C ((ℓ : integralClosure 𝒪 L)) := by
    intro ℓ hℓ hℓE hℓN hℓ1 A hA σ hσ
    rw [hchL σ, hfrob ℓ hℓ hℓE hℓN hℓ1 A hA σ hσ, haL]
    simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  set W' : Submodule L (L ⊗[integralClosure 𝒪 L] ρL.V) := W.map e.symm.toLinearMap with hW'
  have heW : ∀ w, w ∈ W' ↔ e w ∈ W := by
    intro w
    rw [hW', Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hw
      exact ⟨e w, hw, by simp⟩
  have hW'st : ∀ σ, ∀ w ∈ W', (ρL.ρ σ).baseChange L w ∈ W' := by
    intro σ w hw
    rw [heW] at hw ⊢
    rw [he]
    exact hWst σ _ hw
  have hW'0 : W' ≠ ⊥ := by
    intro h
    apply hW0
    rw [hW'] at h
    exact Submodule.map_injective_of_injective e.symm.injective
      (h.trans (Submodule.map_bot _).symm)
  have hW'1 : W' ≠ ⊤ := by
    intro h
    apply hW1
    rw [hW'] at h
    exact Submodule.map_injective_of_injective e.symm.injective
      (h.trans ((Submodule.map_top _).trans e.symm.range).symm)


  have hV' : Module.finrank L (L ⊗[integralClosure 𝒪 L] ρL.V) = 2 := by
    rw [Module.finrank_baseChange, ρL.finrank_eq]
  have hW'fr := finrank_eq_one_of_ne_bot_ne_top hV' W' hW'0 hW'1
  have hd := determinant_on_inertia ρL hpL hpN E₀
    (fun q hq hqE hqN hq1 P hP s hs =>
      (trace_det_of_charpoly_eq ρL.finrank_eq (ρL.ρ s) _ _ (hfrobL q hq hqE hqN hq1 P hP s hs)).2)
  have hloc := line_or_quotient_fixed p (integralClosure 𝒪 L) L ρL hflatL hpL hd W' hW'fr hW'st
  obtain ⟨η, θ, htr, hdet, hint, hη⟩ := exists_facePair p L ρL W' hW'0 hW'1 hW'st (by
    rcases hloc with h | h
    · exact .inl ⟨1, one_pos, by simpa only [pow_one]⟩
    · exact .inr ⟨1, one_pos, by simpa only [pow_one]⟩)
  obtain ⟨q, hq, hqE, hqN, hq1, hqeq⟩ :=
    exists_split_trace p N L ρL hpL hunrL aL E₀ hfrobL η θ htr hdet hint hη
  apply hstrict q hq hqE hqN hq1
  apply hinjL
  rw [map_add, map_natCast, map_one]
  exact hqeq

#print axioms span_of_split_traces

end
end Paper60.OggPort.Nebentypus
