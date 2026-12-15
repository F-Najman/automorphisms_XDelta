import CheckRibetFrobeniusChoice
import CheckRibetResidue
import CheckRibetField

/-! # Choosing the two labels from the centre of one absolute Frobenius -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort.Ribet

open CMBridgeWork CMBridgeWork.IdealCharacters NumberField Ideal TauCeti
open scoped NumberField Classical Pointwise
noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable {K : Type} [Field K] [NumberField K] [Algebra K ℚbar] [IsScalarTower ℚ K ℚbar]
    {D : ℕ} (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)


private def place (ℓ : ℕ) (h : ℓ.Prime) := (frob_good h).choose

/-- A single choice of labels, independent of the character and the finite
quotient. The chosen centre receives the value at the chosen Frobenius. -/
def frobLabels (K : Type) [Field K] [NumberField K] [Algebra K ℚbar] (ℓ : ℕ) : Bool :=
  if h : ℓ.Prime then decide (center K (place ℓ h) 1 = first K ℓ) else false

private theorem move_center (hK : Module.finrank ℚ K = 2)
    {A : ValuationSubring ℚbar} {ℓ : ℕ} (hℓ : ℓ.Prime) (ha : A.LiesOverPrime ℓ)
    {P : Ideal (𝓞 K)} (hp : P.IsPrime) (hm : (ℓ : 𝓞 K) ∈ P) :
    ∃ t : Gal, center K A t = P := by
  obtain ⟨t,ht⟩ := exists_move_prime hK hℓ (center_isPrime K A 1) hp
    (mem_center_natCast K 1 ha) hm
  have hn : P ≠ ⊥ := by
    intro hz
    rw [hz, Ideal.mem_bot] at hm
    exact hℓ.ne_zero (by exact_mod_cast hm)
  refine ⟨t, ((hp.isMaximal hn).eq_of_le (center_isPrime K A t).ne_top ?_).symm⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := (ht x).mp hx
  rw [mem_center,he]
  simpa only [mem_center, inv_one, AlgEquiv.one_apply] using hy

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra L ℚbar]
    [IsScalarTower K L ℚbar]

/-- At all primes prime to N D p the two Frobenius weights are the
restrictions of an absolute Frobenius or its conjugate, with the square
used at inert primes. -/
theorem labelled_frobeniusLifts (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (N : ℕ) (ι : ℂ ≃+* k) (ψ : U →* kˣ) (π : U →* (L ≃ₐ[K] L))
    (hπ : ∀ s z, algebraMap L ℚbar (π s z) = s.val (algebraMap L ℚbar z)) :
    FrobeniusLifts (span {((N * D * p : ℕ) : 𝓞 K)}) π ψ ι (weight hd κ ι ψ (frobLabels K)) := by
  intro R hr hr0 h
  obtain ⟨ℓ,hℓ,hm,hgood⟩ := prime_below hr hr0 h
  have hn : ¬ ℓ ∣ (-(D:ℤ)).natAbs := by
    simpa using (show ¬ ℓ ∣ D from fun h => hgood
      ((dvd_mul_of_dvd_right h N).trans (dvd_mul_right _ _)))
  let A := place ℓ hℓ
  have ha : A.LiesOverPrime ℓ := (frob_good hℓ).choose_spec.1
  have hf : A.IsFrobeniusAt (frob ℓ) ℓ := (frob_good hℓ).choose_spec.2
  have hs := cmSign_frobenius hd κ hℓ hn A ha _ hf
  let P := center K A 1
  have hp := center_isPrime K A 1
  have hm' := mem_center_natCast K 1 ha
  rcases Int.units_eq_one_or (cmSign hd κ (frob ℓ)) with hsg | hsg
  · have hsplit : kroneckerSym (-(D : ℤ)) ℓ = 1 := by rw [← hs,hsg]; rfl
    have hu := MonoidHom.mem_ker.mpr hsg
    let u : U := ⟨frob ℓ,hu⟩
    obtain ⟨Q,hQ⟩ := first_spec hK hD hℓ hsplit
    have hop : R = first K ℓ ∨ R = Q := pair_options hℓ hQ hr hm
    have hop' : P = first K ℓ ∨ P = Q := pair_options hℓ hQ hp hm'
    have hnorm : absNorm R = ℓ :=
      hop.elim (fun h => h ▸ hQ.2.2.2.1) (fun h => h ▸ hQ.2.2.2.2.1)
    have hw := weight_split hd κ (ι := ι) (ψ := ψ) (frobLabels K) hℓ hu hnorm
    have hlabel : decide (R = first K ℓ) = frobLabels K ℓ ↔ P = R := by
      rw [frobLabels, dite_eq_left hℓ]
      change decide (R = first K ℓ) = decide (P = first K ℓ) ↔ _
      have hneq := hQ.2.2.1
      rcases hop with h | h <;> rcases hop' with e | e <;> simp [h,e,hneq,hneq.symm]
    by_cases he : P = R
    · rw [ite_eq_left (hlabel.mpr he)] at hw
      refine ⟨u,hw.symm,isArithFrobAt_center hf 1 1 (π u) ?_ he (by simpa)⟩
      intro z
      simpa [u] using hπ u z
    obtain ⟨t,ht⟩ := move_center hK hℓ ha hr hm
    have hout : t ∉ U := by
      intro hmU
      have hi : t⁻¹ ∈ U := Subgroup.inv_mem _ hmU
      have hw' := (mem_cmSign_ker_iff_fixes hK hD hd κ t⁻¹).mp hi
      apply he
      rw [← ht]
      ext x
      simp only [P, mem_center, inv_one, AlgEquiv.one_apply, hw']
    have hv : t * u.val * t⁻¹ ∈ U := Subgroup.Normal.conj_mem _ u.property t
    let v : U := ⟨_,hv⟩
    rw [ite_eq_right (mt hlabel.mp he)] at hw
    refine ⟨v,?_,isArithFrobAt_center hf t 1 (π v) ?_ ht (by simpa)⟩
    · rw [hw]
      exact congrArg Units.val (character_conjugate hd κ (s := u) ψ hout hv)
    · intro z
      rw [pow_one]
      exact hπ v z
  · have hi : kroneckerSym (-(D : ℤ)) ℓ = -1 := by rw [← hs,hsg]; rfl
    obtain ⟨hi',hne⟩ := inert_prime_ideal hK hD hℓ (by simp [DimensionBridge.splitType,hi])
    have hmax := hi'.isMaximal (absNorm_eq_zero_iff.not.mp
      (hne.trans_ne (pow_ne_zero _ hℓ.ne_zero)))
    have hr' := hmax.eq_of_le hr.ne_top ((span_singleton_le_iff_mem R).mpr hm)
    have hp' := hmax.eq_of_le hp.ne_top ((span_singleton_le_iff_mem P).mpr hm')
    have hnorm := hr' ▸ hne
    let u : U := ⟨_,sq_mem hd κ (frob ℓ)⟩
    refine ⟨u,(weight_inert hd κ _ hnorm).symm,
      isArithFrobAt_center hf 1 2 (π u) ?_ (hp'.symm.trans hr') hnorm⟩
    intro z
    rw [one_mul,inv_one,mul_one,sq]
    exact hπ u z

theorem exists_frobeniusLifts (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (N : ℕ) (ι : ℂ ≃+* k) (ψ : U →* kˣ) (π : U →* (L ≃ₐ[K] L))
    (hπ : ∀ s z, algebraMap L ℚbar (π s z) = s.val (algebraMap L ℚbar z)) :
    ∃ l : ℕ → Bool, FrobeniusLifts (span {((N * D * p : ℕ) : 𝓞 K)}) π ψ ι (weight hd κ ι ψ l) :=
  ⟨_, labelled_frobeniusLifts hd κ hK hD N ι ψ π hπ⟩

#print axioms labelled_frobeniusLifts
#print axioms exists_frobeniusLifts

end
end Paper60.OggPort.Ribet
