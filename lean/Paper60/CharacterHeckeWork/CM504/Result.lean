import Paper60.CharacterHeckeWork.CMScore504.Result
import Paper60.CharacterHeckeWork.CM510.Result

/-! # Stage CM504 (parent C09): the actual trivial-nebentypus CM bound at level 504

Required endpoint (`scripts/character-hecke-510/stages.json`):
`2 * Module.finrank ℂ (cmSubspace 504 1) + 1 < Analytic.genus (Gamma0 504)`.

**This module does NOT state `result`**: the unconditional endpoint is not proved (see
`HANDOFF.md`). Everything below is on the actual objects (`cmSubspace`, `cmSubspaceBy`,
`actualSpace`, `lrEndFamily` = Tau Ceti's `heckeTCuspNat` on `S₂(Γ₁(504))`), standard axioms only.

* `genus_504`, `endpoint_iff`: the endpoint is `dim S₂(504,1)^CM ≤ 39`.
* `discSet_504 = {3,4,7,8,24,56,84,168}` (kernel certificate).
* From the single local input `CM510.CMRamifiedSquare` (route A): every CM discriminant at a level
  dividing 504 is in `{3,4,8,24}` (`disc_mem_of_ramifiedSquare`), which **discharges the support
  hypothesis** of CMResidualKernelBound at 504 (`support_504_of_ramifiedSquare`) and gives
  `dim CM ≤ Σ_{D ∈ {3,4,8,24}} dim CM_D`.
* With the additional 2-adic local input `CMTwoAdicSixteen`, `cmSubspace 504 1 = cmSubspaceBy 504 1 3`
  and it lies in the joint kernel of `T₅, T₁₁, T₁₇` (inert in `ℚ(√-3)`) on the actual space.
* The remaining input is the inert-kernel rank `dim (S₂(504,1) ∩ ker T₅ ∩ ker T₁₁ ∩ ker T₁₇) ≤ 39`;
  it follows from `dim S₂(Γ₀(504)) ≤ g(X₀(504))` (`CuspDimLeGenus 504`) plus 42 dimensions of
  actual forms meeting that joint kernel trivially (`kernel_le_39_of_complement`), e.g. spans of
  `T_q`-eigenvectors with nonzero eigenvalue (`disjoint_ker_of_le_iSup_eigenspace`). -/

namespace Paper60.CharacterHeckeWork.CM504

open CongruenceSubgroup TauCeti HeckeRing.GL2
open Paper60.CMBridgeWork

noncomputable section

/-- The stage endpoint, as a proposition (exact `stages.json` type). -/
abbrev Endpoint : Prop :=
  2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 504 1) + 1 <
    Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 504)

/-! ## 1. Genus and the numerical reduction -/

/-- `g(X₀(504)) = 81` on the actual compact analytic curve (reused from CMScore504). -/
theorem genus_504 : Analytic.genus (Gamma0 504) = 81 := CMScore504.genus_504

/-- The endpoint is equivalent to `dim S₂(504, 1)^CM ≤ 39`. -/
theorem endpoint_iff :
    Endpoint ↔ Module.finrank ℂ (DimensionBridge.cmSubspace 504 1) ≤ 39 := by
  unfold Endpoint
  rw [genus_504]
  omega

theorem endpoint_of_finrank_le (h : Module.finrank ℂ (DimensionBridge.cmSubspace 504 1) ≤ 39) :
    Endpoint :=
  endpoint_iff.mpr h

/-- **Conditional (named Ribet hypothesis)**, reused from CMScore504: `dim CM ≤ B(504,1) = 16`. -/
theorem endpoint_of_ribet (HR : DimensionBridge.RibetHeckeCount) : Endpoint :=
  CMScore504.cm504_endpoint_of_ribet HR

/-! ## 2. The discriminant set at 504 (kernel certificate) -/

theorem discSet_504 : DimensionBridge.discSet 504 = {3, 4, 7, 8, 24, 56, 84, 168} := by
  have h : (504 : ℕ).divisors.filter (fun D : ℕ ↦ Int.IsFundamentalDiscr (-(D : ℤ))) =
      {3, 4, 7, 8, 24, 56, 84, 168} := by decide +kernel
  rw [← h]
  ext D
  simp [DimensionBridge.mem_discSet]

/-! ## 3. Fundamental discriminants supported on `{2, 3}` -/

theorem not_sixteen_dvd_of_fundamental {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    ¬ 16 ∣ D := by
  rintro ⟨k, rfl⟩
  have h := (hD.2.1 (-(4 * (k : ℤ))) (by push_cast; ring)).1
  exact h ⟨-(k : ℤ), by ring⟩

theorem not_nine_dvd_of_fundamental {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    ¬ 9 ∣ D := by
  rintro ⟨k, rfl⟩
  exact hD.2.2 3 Nat.prime_three ⟨1, rfl⟩ ⟨-(k : ℤ), by push_cast; ring⟩

/-- A fundamental `-D` whose prime factors lie in `{2, 3}` has `D ∣ 24`. -/
theorem dvd_24_of_fundamental {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hp : ∀ p, p.Prime → p ∣ D → p = 2 ∨ p = 3) : D ∣ 24 := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hD.ne_zero (by simp)
  refine (Nat.factorization_prime_le_iff_dvd hD0 (by norm_num)).mp fun p hpp ↦ ?_
  by_cases hpD : p ∣ D
  · rcases hp p hpp hpD with rfl | rfl
    · have h1 : ¬ 4 ≤ D.factorization 2 := fun h ↦
        not_sixteen_dvd_of_fundamental hD ((Nat.prime_two.pow_dvd_iff_le_factorization hD0).mpr h)
      have h2 : 3 ≤ (24 : ℕ).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      omega
    · have h1 : ¬ 2 ≤ D.factorization 3 := fun h ↦
        not_nine_dvd_of_fundamental hD ((Nat.prime_three.pow_dvd_iff_le_factorization hD0).mpr h)
      have h2 : 1 ≤ (24 : ℕ).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpD]
    exact Nat.zero_le _

/-- The fundamental `-D` with `D ∣ 24` are `D ∈ {3, 4, 8, 24}`. -/
theorem mem_of_dvd_24 {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (h24 : D ∣ 24) :
    D ∈ ({3, 4, 8, 24} : Finset ℕ) := by
  have key : ∀ E ∈ (24 : ℕ).divisors,
      (E % 4 = 1 ∨ E % 4 = 2) ∨ E = 12 ∨ E ∈ ({3, 4, 8, 24} : Finset ℕ) := by decide
  rcases key D (Nat.mem_divisors.mpr ⟨h24, by norm_num⟩) with h | rfl | h
  · exact absurd hD (CMScore504.not_fund_of_mod h)
  · exact absurd (hD.2.1 (-3) (by norm_num)).2 (by decide)
  · exact h

/-! ## 4. Route A at 504: the ramified-square input restricts `D` to `{3, 4, 8, 24}` -/

theorem prime_sq_dvd_504 {p : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ 504) : p = 2 ∨ p = 3 := by
  have hp504 : p ∈ (504 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p two_ne_zero).trans h, by norm_num⟩
  rw [CMScore504.primeFactors_504] at hp504
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp504
  rcases hp504 with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h (by decide)

/-- **Route A at 504.** A trivial-nebentypus CM newform of level `M ∣ 504` has CM discriminant
`D ∈ {3, 4, 8, 24}`, given `CM510.CMRamifiedSquare`. -/
theorem disc_mem_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) {M : ℕ} [NeZero M]
    (g : Newform M 2) (hM : M ∣ 504) (hχ : g.χ = 1) {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hcm : DimensionBridge.HasCMBy g D) :
    D ∈ ({3, 4, 8, 24} : Finset ℕ) :=
  mem_of_dvd_24 hD (dvd_24_of_fundamental hD fun p hp hpD ↦
    prime_sq_dvd_504 hp ((hA M g D hD hχ hcm p hp hpD).trans hM))

theorem dvd_504_of_mem {D : ℕ} (h : D ∈ ({3, 4, 8, 24} : Finset ℕ)) : D ∣ 504 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

/-- **Support at 504 from route A.** This is exactly the `hsupp` antecedent of
`CMResidualKernelBound.result` at `N = 504`, discharged by `CMRamifiedSquare` alone. -/
theorem support_504_of_ramifiedSquare (hA : CM510.CMRamifiedSquare) :
    ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) →
      ∀ x ∈ DimensionBridge.cmIndexBy 504 1 D, D ∣ 504 := by
  rintro D hD ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, hcm⟩
  have hMN : (M : ℕ) ∣ 504 := dvd_of_mul_left_dvd hdM
  exact dvd_504_of_mem
    (disc_mem_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm)

/-- Route A: every CM index at 504 lies in one of the four blocks `D ∈ {3, 4, 8, 24}`. -/
theorem cmIndex_504_subset (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmIndex 504 1 ⊆
      DimensionBridge.cmIndexBy 504 1 3 ∪ DimensionBridge.cmIndexBy 504 1 4 ∪
        DimensionBridge.cmIndexBy 504 1 8 ∪ DimensionBridge.cmIndexBy 504 1 24 := by
  rintro ⟨⟨⟨M, d⟩, hdM⟩, g⟩ ⟨hind, D, hD, hcm⟩
  have hMN : (M : ℕ) ∣ 504 := dvd_of_mul_left_dvd hdM
  have hmem := disc_mem_of_ramifiedSquare hA g hMN (CM510.trivChar_of_induces g hMN hind) hD hcm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl ⟨hind, hcm⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hind, hcm⟩))
  · exact Or.inl (Or.inr ⟨hind, hcm⟩)
  · exact Or.inr ⟨hind, hcm⟩

/-- Route A: `cmSubspace 504 1 ≤ CM₃ ⊔ CM₄ ⊔ CM₈ ⊔ CM₂₄`. -/
theorem cmSubspace_504_le_sup (hA : CM510.CMRamifiedSquare) :
    DimensionBridge.cmSubspace 504 1 ≤
      DimensionBridge.cmSubspaceBy 504 1 3 ⊔ DimensionBridge.cmSubspaceBy 504 1 4 ⊔
        DimensionBridge.cmSubspaceBy 504 1 8 ⊔ DimensionBridge.cmSubspaceBy 504 1 24 := by
  unfold DimensionBridge.cmSubspace DimensionBridge.cmSubspaceBy
  refine (Submodule.span_mono (Set.image_mono (cmIndex_504_subset hA))).trans ?_
  simp only [Set.image_union, Submodule.span_union, le_refl]

/-- **Route A at 504 (dimension form).**
`dim S₂(504,1)^CM ≤ dim CM₃ + dim CM₄ + dim CM₈ + dim CM₂₄`. -/
theorem finrank_cm_le_four (hA : CM510.CMRamifiedSquare) :
    Module.finrank ℂ (DimensionBridge.cmSubspace 504 1) ≤
      Module.finrank ℂ (DimensionBridge.cmSubspaceBy 504 1 3) +
        Module.finrank ℂ (DimensionBridge.cmSubspaceBy 504 1 4) +
        Module.finrank ℂ (DimensionBridge.cmSubspaceBy 504 1 8) +
        Module.finrank ℂ (DimensionBridge.cmSubspaceBy 504 1 24) := by
  refine (Submodule.finrank_mono (cmSubspace_504_le_sup hA)).trans ?_
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
  refine Nat.add_le_add_right ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_) _
  exact Nat.add_le_add_right (Submodule.finrank_add_le_finrank_add_finrank _ _) _

/-- **Endpoint from route A plus four block bounds.** -/
theorem endpoint_of_ramifiedSquare_blocks (hA : CM510.CMRamifiedSquare) (b3 b4 b8 b24 : ℕ)
    (h3 : Module.finrank ℂ (DimensionBridge.cmSubspaceBy 504 1 3) ≤ b3)
    (h4 : Module.finrank ℂ (DimensionBridge.cmSubspaceBy 504 1 4) ≤ b4)
    (h8 : Module.finrank ℂ (DimensionBridge.cmSubspaceBy 504 1 8) ≤ b8)
    (h24 : Module.finrank ℂ (DimensionBridge.cmSubspaceBy 504 1 24) ≤ b24)
    (hsum : b3 + b4 + b8 + b24 ≤ 39) : Endpoint :=
  endpoint_of_finrank_le ((finrank_cm_le_four hA).trans (by omega))

/-! ## 5. The 2-adic local input: only `D = 3` survives at 504 -/

/-- **Named 2-adic local input (NOT proved).** A trivial-nebentypus newform with CM by
`ℚ(√-D)` with `2 ∣ D` (2 ramified) has `16 ∣ M`. (Local reason: the 2-component is induced from
a character `ψ` of the ramified `K₂`, with `ψ|_{ℤ₂ˣ} = ε_{K₂}|_{ℤ₂ˣ} ≠ 1` by triviality of the
central character, so `a₂ = d(K₂/ℚ₂) + f(ψ) ≥ 2 + 3 = 5` for `K₂ = ℚ₂(i)` and `≥ 3 + 1` for
`ℚ₂(√-2), ℚ₂(√-6)`.) Needs the local conductor of dihedral representations; not formalized. -/
def CMTwoAdicSixteen : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2) (D : ℕ), Int.IsFundamentalDiscr (-(D : ℤ)) →
    g.χ = 1 → DimensionBridge.HasCMBy g D → 2 ∣ D → 16 ∣ M

theorem fund_three : Int.IsFundamentalDiscr (-((3 : ℕ) : ℤ)) := CMScore504.fund_three

/-- Under route A and the 2-adic input, every CM index at 504 has CM by `ℚ(√-3)`. -/
theorem cmIndex_504_eq (hA : CM510.CMRamifiedSquare) (h2 : CMTwoAdicSixteen) :
    DimensionBridge.cmIndex 504 1 = DimensionBridge.cmIndexBy 504 1 3 := by
  ext ⟨⟨⟨M, d⟩, hdM⟩, g⟩
  constructor
  · rintro ⟨hind, D, hD, hcm⟩
    have hMN : (M : ℕ) ∣ 504 := dvd_of_mul_left_dvd hdM
    have hχ := CM510.trivChar_of_induces g hMN hind
    have hmem := disc_mem_of_ramifiedSquare hA g hMN hχ hD hcm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | h | h | h
    · exact ⟨hind, hcm⟩
    all_goals
      exfalso
      have h16 := (h2 M g D hD hχ hcm (by subst h; norm_num)).trans hMN
      exact absurd h16 (by decide)
  · rintro ⟨hind, hcm⟩
    exact ⟨hind, 3, fund_three, hcm⟩

theorem cmSubspace_504_eq (hA : CM510.CMRamifiedSquare) (h2 : CMTwoAdicSixteen) :
    DimensionBridge.cmSubspace 504 1 = DimensionBridge.cmSubspaceBy 504 1 3 := by
  rw [DimensionBridge.cmSubspace, DimensionBridge.cmSubspaceBy, cmIndex_504_eq hA h2]

/-! ## 6. Inert primes for `ℚ(√-3)` and the inert-kernel containment -/

/-- The good primes `5, 11, 17` (all `≡ 2 mod 3`, coprime to 504). -/
def q5 : {q : ℕ // q.Prime ∧ Nat.Coprime q 504} := ⟨5, by norm_num, by norm_num⟩
def q11 : {q : ℕ // q.Prime ∧ Nat.Coprime q 504} := ⟨11, by norm_num, by norm_num⟩
def q17 : {q : ℕ // q.Prime ∧ Nat.Coprime q 504} := ⟨17, by norm_num, by norm_num⟩

/-- The set of inert test primes. -/
def inertQ : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q 504} := {q5, q11, q17}

theorem inertQ_inert : ∀ q ∈ inertQ, kroneckerSym (-((3 : ℕ) : ℤ)) q.val = -1 := by
  intro q hq
  simp only [inertQ, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 5 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 11 = -1
    decide +kernel
  · show kroneckerSym (-((3 : ℕ) : ℤ)) 17 = -1
    decide +kernel

/-- The joint inert kernel at 504. -/
abbrev inertKernel :
    Submodule ℂ (CuspForm ((Gamma1 504).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :=
  ⨅ q ∈ inertQ, LinearMap.ker (DimensionBridge.lrEndFamily 504 2 (Sum.inr q))

/-- `S₂(504,1)^{CM by -3} ⊆ S₂(504,1) ∩ ker T₅ ∩ ker T₁₁ ∩ ker T₁₇` (unconditional). -/
theorem cmSubspaceBy3_le_kernel :
    DimensionBridge.cmSubspaceBy 504 1 3 ≤ DimensionBridge.actualSpace 504 1 ⊓ inertKernel :=
  CMInertKernel.cmSubspaceBy_le_actualSpace_inf_iInf_ker 504 1 3 inertQ inertQ_inert

/-- Under route A and the 2-adic input, the whole CM space lies in the joint inert kernel. -/
theorem cmSubspace_504_le_kernel (hA : CM510.CMRamifiedSquare) (h2 : CMTwoAdicSixteen) :
    DimensionBridge.cmSubspace 504 1 ≤ DimensionBridge.actualSpace 504 1 ⊓ inertKernel := by
  rw [cmSubspace_504_eq hA h2]
  exact cmSubspaceBy3_le_kernel

/-- **Endpoint from the two local inputs and the inert-kernel rank at 504.** -/
theorem endpoint_of_local_kernel (hA : CM510.CMRamifiedSquare) (h2 : CMTwoAdicSixteen)
    (hK : Module.finrank ℂ (DimensionBridge.actualSpace 504 1 ⊓ inertKernel :
      Submodule ℂ _) ≤ 39) : Endpoint :=
  endpoint_of_finrank_le ((Submodule.finrank_mono (cmSubspace_504_le_kernel hA h2)).trans hK)

/-! ## 7. The dimension route to the inert-kernel rank -/

/-- **Named geometric comparison (NOT proved).** `dim S₂(Γ₀(N)) ≤ g(X₀(N))`: `f ↦ f(τ) dτ`
descends to a holomorphic differential on the compact curve (charts at elliptic points and cusps),
and `dim Ω¹ = genus` is Tau Ceti's `finrank_holomorphicOneForms_eq_genus`. -/
def CuspDimLeGenus (N : ℕ) [NeZero N] : Prop :=
  Module.finrank ℂ (CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) ≤
    Analytic.genus (Gamma0 N)

/-- Disjoint subspaces of `S` have total dimension at most `dim S`. -/
theorem finrank_add_le_of_disjoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {A W S : Submodule ℂ V} (hA : A ≤ S) (hW : W ≤ S)
    (hd : Disjoint A W) : Module.finrank ℂ A + Module.finrank ℂ W ≤ Module.finrank ℂ S := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]
  exact Submodule.finrank_mono (sup_le hA hW)

/-- **Inert-kernel rank from the dimension comparison and a 42-dimensional complement.** -/
theorem kernel_le_39_of_complement (hdim : CuspDimLeGenus 504)
    (W : Submodule ℂ (CuspForm ((Gamma1 504).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2))
    (hW : W ≤ DimensionBridge.actualSpace 504 1) (hd : Disjoint W inertKernel)
    (h42 : 42 ≤ Module.finrank ℂ W) :
    Module.finrank ℂ (DimensionBridge.actualSpace 504 1 ⊓ inertKernel : Submodule ℂ _) ≤ 39 := by
  have hsum := finrank_add_le_of_disjoint (S := DimensionBridge.actualSpace 504 1)
    inf_le_left hW (hd.symm.mono_left inf_le_right)
  have h81 : Module.finrank ℂ (DimensionBridge.actualSpace 504 1) ≤ 81 := by
    rw [CM510.finrank_actualSpace_one_eq]
    exact hdim.trans genus_504.le
  omega

/-- If `W` lies in a sum of `T_q`-eigenspaces with nonzero eigenvalues for some `q ∈ inertQ`,
then `W` meets the joint inert kernel trivially. -/
theorem disjoint_ker_of_le_iSup_eigenspace
    (W : Submodule ℂ (CuspForm ((Gamma1 504).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2))
    (q : {q : ℕ // q.Prime ∧ Nat.Coprime q 504}) (hq : q ∈ inertQ) (S : Set ℂ) (h0 : (0 : ℂ) ∉ S)
    (hW : W ≤ ⨆ μ ∈ S, (DimensionBridge.lrEndFamily 504 2 (Sum.inr q)).eigenspace μ) :
    Disjoint W inertKernel := by
  have hK : inertKernel ≤ (DimensionBridge.lrEndFamily 504 2 (Sum.inr q)).eigenspace 0 := by
    rw [Module.End.eigenspace_zero]
    exact iInf₂_le q hq
  refine (Disjoint.mono hW hK) ?_
  exact ((Module.End.eigenspaces_iSupIndep _).disjoint_biSup h0).symm

/-- **Endpoint from the named inputs of the dimension route.** -/
theorem endpoint_of_local_dim_complement (hA : CM510.CMRamifiedSquare) (h2 : CMTwoAdicSixteen)
    (hdim : CuspDimLeGenus 504)
    (W : Submodule ℂ (CuspForm ((Gamma1 504).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2))
    (hW : W ≤ DimensionBridge.actualSpace 504 1) (hd : Disjoint W inertKernel)
    (h42 : 42 ≤ Module.finrank ℂ W) : Endpoint :=
  endpoint_of_local_kernel hA h2 (kernel_le_39_of_complement hdim W hW hd h42)

end

end Paper60.CharacterHeckeWork.CM504
