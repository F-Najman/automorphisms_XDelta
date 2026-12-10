import Paper60.CharacterHeckeWork.Hecke1440.MultiSource

/-! # Reusable: joint independence of degeneracy images by distinct leading exponents

`Hecke720.linearIndependent_V` treats the images `V_d f` of **one** source. Images of **two**
sources with the **same** `Tₚ`-eigenvalue land in the same eigenspace, so
`Hecke1440.trace_sq_ge_of_two_eigen` (distinct eigenvalues) does not apply to them.

Here:
* `HasLead f n`: the `q`-expansion of `f ∈ S₂(Γ₀(N))` starts exactly at `qⁿ`.
* `linearIndependent_of_lead`: forms with pairwise distinct leading exponents are linearly
  independent. Take the nonzero coefficient with the least leading exponent and read off that
  `q`-coefficient.
* `hasLead_V`: `HasLead f k → HasLead (V_d f) (d k)`, from Tau Ceti's
  `qExpansion_levelRaise_coeff`.
* `card_le_finrank_eigen_two_same`: if `f₁ ∈ S₂(Γ₀(M₁))` and `f₂ ∈ S₂(Γ₀(M₂))` both start at
  `q¹` and have the same eigenvalue `a`, then
  `τ(N/M₁) + #(div(N/M₂) \ div(N/M₁)) ≤ dim(a-eigenspace of Tₚ on S₂(Γ₀(N)))`. -/

namespace Paper60.CharacterHeckeWork.Hecke900

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (V eigenW mem_eigenW hecke_V dvd_of_mem_divisors_div)
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

/-- `f` has leading exponent `n`: `aₙ(f) ≠ 0` and `aₘ(f) = 0` for `m < n`. -/
def HasLead {N : ℕ} (f : SH (Gamma0 N)) (n : ℕ) : Prop :=
  (qExpansion 1 (f : ℍ → ℂ)).coeff n ≠ 0 ∧ ∀ m < n, (qExpansion 1 (f : ℍ → ℂ)).coeff m = 0

/-- The `n`-th `q`-coefficient as a linear functional on `S₂(Γ₀(N))`. -/
def coeffL (N n : ℕ) : SH (Gamma0 N) →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp <|
    (TauCeti.ModularForm.qExpansionLinearMap one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map N) (2 : ℤ)).comp CuspForm.toModularFormₗ

theorem coeffL_apply (N n : ℕ) (f : SH (Gamma0 N)) :
    coeffL N n f = (qExpansion 1 (f : ℍ → ℂ)).coeff n := by
  simp [coeffL]
  rfl

/-- **Distinct leading exponents give linear independence** (any finite family, any level). -/
theorem linearIndependent_of_lead {N : ℕ} {ι : Type*} [Fintype ι] (g : ι → SH (Gamma0 N))
    (n : ι → ℕ) (hn : Function.Injective n) (hg : ∀ i, HasLead (g i) (n i)) :
    LinearIndependent ℂ g := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  set S := Finset.univ.filter (fun i ↦ c i ≠ 0) with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simp [hS, hi]⟩
  obtain ⟨i, hiS, hmin⟩ := S.exists_min_image n hSne
  have hci : c i ≠ 0 := by simpa [hS] using hiS
  have h := congrArg (coeffL N (n i)) hc
  rw [map_sum, map_zero] at h
  simp only [map_smul, coeffL_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single i] at h
  · exact mul_ne_zero hci (hg i).1 h
  · intro j _ hji
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hle : n i ≤ n j := hmin j (by simp [hS, hcj])
      have hlt : n i < n j := lt_of_le_of_ne hle (fun h' ↦ hji (hn h'.symm))
      rw [(hg j).2 _ hlt, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ i) h'

variable {M N : ℕ} [NeZero M] [NeZero N]

omit [NeZero M] [NeZero N] in
theorem coeff_V (d : ℕ) [NeZero d] (h : d * M ∣ N) (f : SH (Gamma0 M)) (n : ℕ) :
    (qExpansion 1 (V d h f : ℍ → ℂ)).coeff n =
      if d ∣ n then (qExpansion 1 (f : ℍ → ℂ)).coeff (n / d) else 0 :=
  TauCeti.CuspForm.qExpansion_levelRaise_coeff (TauCeti.one_mem_strictPeriods_Gamma0_map M) _ f n

omit [NeZero M] [NeZero N] in
/-- **Leading exponent of a degeneracy image:** `HasLead f k → HasLead (V_d f) (d k)`. -/
theorem hasLead_V (d : ℕ) [NeZero d] (h : d * M ∣ N) {f : SH (Gamma0 M)} {k : ℕ}
    (hf : HasLead f k) : HasLead (V d h f) (d * k) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨?_, ?_⟩
  · rw [coeff_V]
    split_ifs with hdk
    · rw [Nat.mul_div_cancel_left k hd]
      exact hf.1
    · exact absurd (dvd_mul_right d k) hdk
  · intro m hm
    rw [coeff_V]
    split_ifs with hdm
    · obtain ⟨q, rfl⟩ := hdm
      rw [Nat.mul_div_cancel_left q hd]
      exact hf.2 q (Nat.lt_of_mul_lt_mul_left hm)
    · rfl

/-- Positivity of elements of `div(N/M) \ t`, for `V`. -/
instance instNeZeroSdiff (t : Finset ℕ) (e : (((N / M) : ℕ).divisors \ t : Finset ℕ)) :
    NeZero (e : ℕ) :=
  ⟨(Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp e.2).1).ne'⟩

omit [NeZero M] [NeZero N] in
theorem dvd_of_mem_sdiff (hMN : M ∣ N) (t : Finset ℕ)
    (e : (((N / M) : ℕ).divisors \ t : Finset ℕ)) : (e : ℕ) * M ∣ N := by
  rw [mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd hMN).mp
    (Nat.dvd_of_mem_divisors (Finset.mem_sdiff.mp e.2).1)

variable {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]

/-- **Joint multiplicity bound for two sources with the same eigenvalue.** Let `p ∤ N` be prime,
`M₁, M₂ ∣ N`, and let `f₁ ∈ S₂(Γ₀(M₁))`, `f₂ ∈ S₂(Γ₀(M₂))` both have leading exponent `1` and
`Tₚ`-eigenvalue `a`. Then the `V_d f₁` (`d ∣ N/M₁`) together with the `V_e f₂`
(`e ∣ N/M₂`, `e ∉ div(N/M₁)`) are independent elements of the `a`-eigenspace. -/
theorem card_le_finrank_eigen_two_same (h₁ : M₁ ∣ N) (h₂ : M₂ ∣ N) {p : ℕ} [NeZero p]
    (hp : p.Prime) (hpN : p.Coprime N) {f₁ : SH (Gamma0 M₁)} {f₂ : SH (Gamma0 M₂)}
    (hf₁ : HasLead f₁ 1) (hf₂ : HasLead f₂ 1) {a : ℂ}
    (hT₁ : heckeGamma0 M₁ p f₁ = a • f₁) (hT₂ : heckeGamma0 M₂ p f₂ = a • f₂) :
    (N / M₁).divisors.card + ((N / M₂).divisors \ (N / M₁).divisors).card ≤
      Module.finrank ℂ (eigenW N p a) := by
  classical
  let ι := (N / M₁).divisors ⊕ ((N / M₂).divisors \ (N / M₁).divisors : Finset ℕ)
  let g : ι → SH (Gamma0 N) := Sum.elim
    (fun d ↦ V (d : ℕ) (dvd_of_mem_divisors_div h₁ d) f₁)
    (fun e ↦ V (e : ℕ) (dvd_of_mem_sdiff h₂ _ e) f₂)
  let n : ι → ℕ := Sum.elim (fun d ↦ (d : ℕ)) (fun e ↦ (e : ℕ))
  have hn : Function.Injective n := by
    rintro (d | e) (d' | e') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have h' : (d : ℕ) = e' := h
      exact ((Finset.mem_sdiff.mp e'.2).2 (by rw [← h']; exact d.2)).elim
    · have h' : (e : ℕ) = d' := h
      exact ((Finset.mem_sdiff.mp e.2).2 (by rw [h']; exact d'.2)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have hg : ∀ i, HasLead (g i) (n i) := by
    rintro (d | e)
    · have h := hasLead_V (d : ℕ) (dvd_of_mem_divisors_div h₁ d) hf₁
      rw [mul_one] at h
      exact h
    · have h := hasLead_V (e : ℕ) (dvd_of_mem_sdiff h₂ _ e) hf₂
      rw [mul_one] at h
      exact h
  have hmem : ∀ i, g i ∈ eigenW N p a := by
    rintro (d | e)
    · change V _ _ f₁ ∈ _
      rw [mem_eigenW, hecke_V _ _ hp hpN, hT₁, map_smul]
    · change V _ _ f₂ ∈ _
      rw [mem_eigenW, hecke_V _ _ hp hpN, hT₂, map_smul]
  let w : ι → eigenW N p a := fun i ↦ ⟨g i, hmem i⟩
  have hw : LinearIndependent ℂ w :=
    LinearIndependent.of_comp (v := w) (eigenW N p a).subtype
      (linearIndependent_of_lead g n hn hg)
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  have hc := hw.fintype_card_le_finrank
  simpa [ι, Fintype.card_sum] using hc

end

end Paper60.CharacterHeckeWork.Hecke900
