import Paper60.CMBridgeWork.DimensionBridge.Result
import Paper60.CMBridgeWork.CMThetaForms.Result
import Paper60.CMBridgeWork.EvenCharacterTypes.Result

/-! # Stage BridgeAssembly (parent C03): Proposition 6.3 assembled, and its use in Prop. 6.9

This module imports the stage modules `DimensionBridge`, `CMThetaForms` and
`EvenCharacterTypes` and composes their theorems.

* `CMThetaForms.card_cmNewforms_eq` (theta correspondence, given Prop. 6.1) reduces
  DimensionBridge's named input `RibetHeckeCount` to the explicit input `CMInputs`. That input
  is Prop. 6.1 together with a count of primitive Hecke characters, i.e. Lemma 6.2 plus the
  ideal / local-tuple correspondence.
* `DimensionBridge.result` then gives Proposition 6.3 on the actual space `S₂(N, χ)`.
* Odd characters carry no CM forms (`CMThetaForms.isEvenChar_of_thetaInduces`).
* `EvenCharacterTypes` identifies `B(χ)` with the scan's `paperScore`. With `Global69Bound`
  this gives the hypothesis `2 M(N) < g(X₀(N)) − 1` of Lemma 6.6 for every `N > 200` outside
  the exceptional list. That is the geometric content of Proposition 6.9.

See `HANDOFF.md` for the precise list of unresolved inputs. -/

namespace Paper60.CMBridgeWork.BridgeAssembly

open NumberField Module TauCeti HeckeRing.GL2

noncomputable section

/-! ## 1. Bridges between the verbatim-copied notions of the stages -/

theorem hasCMBy_iff {M : ℕ} [NeZero M] (g : Newform M 2) (D : ℕ) :
    DimensionBridge.HasCMBy g D ↔ CMThetaForms.HasCMBy g D := Iff.rfl

theorem induces_iff {N M : ℕ} [NeZero M] (g : Newform M 2) (hM : M ∣ N)
    (χ : (ZMod N)ˣ →* ℂˣ) : DimensionBridge.Induces g hM χ ↔ CMThetaForms.Induces g hM χ :=
  Iff.rfl

theorem isEvenChar_iff_CT {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ) :
    DimensionBridge.IsEvenChar χ ↔ CMThetaForms.IsEvenChar χ := Iff.rfl

theorem isEvenChar_iff_EC {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ) :
    DimensionBridge.IsEvenChar χ ↔ EvenCharacterTypes.IsEvenChar χ := Iff.rfl

/-- The splitting types of DimensionBridge and EvenCharacterTypes (separate inductives). -/
def toEC : DimensionBridge.LocalSplit → EvenCharacterTypes.LocalSplit
  | .split => .split
  | .inert => .inert
  | .ram => .ram

theorem splitType_toEC (D p : ℕ) :
    EvenCharacterTypes.splitType D p = toEC (DimensionBridge.splitType D p) := by
  unfold EvenCharacterTypes.splitType DimensionBridge.splitType
  split_ifs <;> rfl

theorem normExp_toEC (t : DimensionBridge.LocalSplit) (g : ℕ × ℕ) :
    EvenCharacterTypes.normExp (toEC t) g = DimensionBridge.normExp t g := by
  cases t <;> rfl

theorem eLocal_toEC (p : ℕ) (t : DimensionBridge.LocalSplit) (s : ℕ) (f : ℕ × ℕ) :
    EvenCharacterTypes.eLocal p (toEC t) s f = DimensionBridge.eLocal p t s f := by
  cases t <;> rfl

theorem localIdeals_toEC (e δ : ℕ) (t : DimensionBridge.LocalSplit) :
    EvenCharacterTypes.localIdeals e δ (toEC t) = DimensionBridge.localIdeals e δ t := by
  cases t <;> rfl

theorem condExp_EC (N D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (p : ℕ) :
    EvenCharacterTypes.condExp N D χ p = DimensionBridge.condExp N D χ p := by
  unfold EvenCharacterTypes.condExp DimensionBridge.condExp EvenCharacterTypes.epsChar
    DimensionBridge.epsChar
  congr

theorem discSet_EC (N : ℕ) : EvenCharacterTypes.discSet N = DimensionBridge.discSet N := by
  unfold EvenCharacterTypes.discSet DimensionBridge.discSet
  congr

theorem classNum_EC (D : ℕ) : EvenCharacterTypes.classNum D = DimensionBridge.classNum D := by
  unfold EvenCharacterTypes.classNum DimensionBridge.classNum
  rfl

theorem EFactor_EC (N D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (p : ℕ) :
    EvenCharacterTypes.EFactor N D χ p = DimensionBridge.EFactor N D χ p := by
  unfold EvenCharacterTypes.EFactor DimensionBridge.EFactor
  simp only [splitType_toEC, normExp_toEC, eLocal_toEC, localIdeals_toEC, condExp_EC]

/-- **`B(χ)` of DimensionBridge is `B(χ)` of EvenCharacterTypes** (unconditional). -/
theorem B_eq_EC (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) :
    DimensionBridge.B N χ = EvenCharacterTypes.B N χ := by
  unfold EvenCharacterTypes.B DimensionBridge.B
  simp only [EFactor_EC, discSet_EC, classNum_EC]

/-! ## 2. The explicit input replacing `RibetHeckeCount` -/

/-- **Named input (count of primitive Hecke characters): Lemma 6.2 + ideal factorization.**
For the imaginary quadratic field `K` of discriminant `−D`, an even `χ` modulo `N` and `M ∣ N`,
the number of primitive Hecke characters `ξ` of infinity type `σ` with `D · N(𝔣_ξ) = M` and
`ε_F ω_ξ = χ` at level `N` is at most `h(−D) ∑_{𝔣 : D N(𝔣) = M} ∏_p e_p(𝔣_p)`, with equality
when `D > 4`. Not proved (see `HANDOFF.md`). -/
def HeckeCharCount (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ), DimensionBridge.IsEvenChar χ →
    ∀ M : ℕ+, (M : ℕ) ∣ N →
      (Nat.card {x : CMThetaForms.PrimChar K σ //
          (M : ℕ) = D * Ideal.absNorm x.1 ∧ CMThetaForms.ThetaInduces x.2.1 D N χ} : ℤ) ≤
        DimensionBridge.classNum D * DimensionBridge.idealSum N D χ M ∧
      (4 < D → (Nat.card {x : CMThetaForms.PrimChar K σ //
          (M : ℕ) = D * Ideal.absNorm x.1 ∧ CMThetaForms.ThetaInduces x.2.1 D N χ} : ℤ) =
        DimensionBridge.classNum D * DimensionBridge.idealSum N D χ M)

/-- **Named input `CMInputs`.** For every fundamental discriminant `−D` there is an imaginary
quadratic field `K` of discriminant `−D` with an embedding `σ` such that Proposition 6.1
(`CMThetaForms.HeckeRibet`) holds and the primitive Hecke characters are counted by
`HeckeCharCount` (Lemma 6.2 with the ideal / local-tuple correspondence). -/
def CMInputs : Prop :=
  ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ),
      finrank ℚ K = 2 ∧ discr K = -(D : ℤ) ∧ CMThetaForms.HeckeRibet K σ D ∧
        HeckeCharCount K σ D

/-- **Reduction:** `CMInputs` implies DimensionBridge's `RibetHeckeCount`, via the theta
correspondence `CMThetaForms.card_cmNewforms_eq`. -/
theorem ribetHeckeCount_of_cmInputs (H : CMInputs) : DimensionBridge.RibetHeckeCount := by
  intro N _ χ hχ D hD M hM
  obtain ⟨K, _, _, σ, hK, hDK, HR, HC⟩ := H D hD
  have e : Nat.card {g : Newform M 2 //
        DimensionBridge.Induces g hM χ ∧ DimensionBridge.HasCMBy g D} =
      Nat.card {x : CMThetaForms.PrimChar K σ //
        (M : ℕ) = D * Ideal.absNorm x.1 ∧ CMThetaForms.ThetaInduces x.2.1 D N χ} :=
    CMThetaForms.card_cmNewforms_eq hK hDK HR χ M hM
  rw [e]
  exact HC N χ hχ M hM

/-! ## 3. Odd characters carry no CM forms -/

theorem isEvenChar_of_mem_cmIndex (H : CMInputs) {N : ℕ} [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}
    {x : DimensionBridge.LRIndex N 2} (hx : x ∈ DimensionBridge.cmIndex N χ) :
    DimensionBridge.IsEvenChar χ := by
  obtain ⟨hind, D, hD, hcm⟩ := hx
  obtain ⟨K, _, _, σ, hK, hDK, HR, -⟩ := H D hD
  obtain ⟨ξ, ⟨hlev, hth⟩, -⟩ := HR.classify x.1.val.1 x.2 hcm
  have hneb := HR.neben ξ x.1.val.1 x.2 hlev hth
  have hθ := (CMThetaForms.induces_iff_thetaInduces (dvd_of_mul_left_dvd x.1.property) x.2
    ξ.2.1 D hneb χ).mp hind
  exact CMThetaForms.isEvenChar_of_thetaInduces hK hDK ξ.2.1 χ hθ

/-- Under `CMInputs`, `S₂(N, χ)^CM = 0` for odd `χ`. -/
theorem cmSubspace_eq_bot_of_not_even (H : CMInputs) {N : ℕ} [NeZero N]
    {χ : (ZMod N)ˣ →* ℂˣ} (hχ : ¬ DimensionBridge.IsEvenChar χ) :
    DimensionBridge.cmSubspace N χ = ⊥ := by
  rw [DimensionBridge.cmSubspace, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  exact absurd (isEvenChar_of_mem_cmIndex H hx) hχ

/-! ## 4. Proposition 6.3, assembled -/

/-- **Proposition 6.3 (assembled; conditional on `CMInputs`).** -/
theorem prop63 (H : CMInputs) (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (hχ : DimensionBridge.IsEvenChar χ) :
    DimensionBridge.cmSubspace N χ ≤ DimensionBridge.actualSpace N χ ∧
    (finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) ≤ DimensionBridge.B N χ ∧
    ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) → D ∣ N → 4 < D →
      (finrank ℂ (DimensionBridge.cmSubspaceBy N χ D) : ℤ) =
        DimensionBridge.classNum D * ∏ p ∈ N.primeFactors, DimensionBridge.EFactor N D χ p :=
  DimensionBridge.result (ribetHeckeCount_of_cmInputs H) N χ hχ

/-! ## 5. The geometric deduction in Proposition 6.9 -/

/-- From `RibetHeckeCount`, the two local inputs of EvenCharacterTypes and `Global69Bound`:
`2 dim S₂(N, χ)^CM + 1 < g(X₀(N))` for every even `χ`, `N > 200`, `N ∉ exactLevels`. -/
theorem two_mul_finrank_add_one_lt_genus_of_even (HG : FullScanSpec.Goal.Global69Bound)
    (HE : EvenCharacterTypes.EpsLocalId) (HC : EvenCharacterTypes.ConductorLocal)
    (HR : DimensionBridge.RibetHeckeCount) (N : ℕ) [NeZero N] (h200 : 200 < N)
    (hN : N ∉ Levels.exactLevels) (χ : (ZMod N)ˣ →* ℂˣ) (hχ : DimensionBridge.IsEvenChar χ) :
    2 * (finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) + 1 <
      (Analytic.genus (CongruenceSubgroup.Gamma0 N) : ℤ) := by
  have hle := (DimensionBridge.result HR N χ hχ).2.1
  rw [B_eq_EC] at hle
  exact (EvenCharacterTypes.result.2.2.2.2.2.2 HG N h200 hN χ hχ).2.2 HE HC _ hle

/-- **Hypothesis of Lemma 6.6 for every character** (`2 M(N) < g(X₀(N)) − 1`). -/
theorem two_mul_finrank_add_one_lt_genus (HG : FullScanSpec.Goal.Global69Bound)
    (HE : EvenCharacterTypes.EpsLocalId) (HC : EvenCharacterTypes.ConductorLocal)
    (H : CMInputs) (N : ℕ) [NeZero N] (h200 : 200 < N) (hN : N ∉ Levels.exactLevels)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    2 * (finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) + 1 <
      (Analytic.genus (CongruenceSubgroup.Gamma0 N) : ℤ) := by
  have HR := ribetHeckeCount_of_cmInputs H
  by_cases hχ : DimensionBridge.IsEvenChar χ
  · exact two_mul_finrank_add_one_lt_genus_of_even HG HE HC HR N h200 hN χ hχ
  · have h1 := two_mul_finrank_add_one_lt_genus_of_even HG HE HC HR N h200 hN 1
      (by simp [DimensionBridge.IsEvenChar])
    rw [cmSubspace_eq_bot_of_not_even H hχ, finrank_bot]
    have h0 : (0 : ℤ) ≤ (finrank ℂ (DimensionBridge.cmSubspace N 1) : ℤ) := by positivity
    push_cast
    linarith

/-! ## 6. Stage endpoint -/

/-- **Stage BridgeAssembly endpoint (conditional).**
0. Unconditionally, `S₂(N, χ)^CM ≤ S₂(N, χ)`, the contribution of CM by `ℚ(√−D)` has dimension
   exactly `∑_{M ∣ N} σ₀(N/M) · #{CM newforms of level M inducing χ}`, and DimensionBridge's
   `B(χ)` is EvenCharacterTypes' `B(χ)`.
1. `CMInputs` (Prop. 6.1 + primitive Hecke-character count) implies `RibetHeckeCount`.
2. Proposition 6.3 on the actual space, given `CMInputs`.
3. Given `CMInputs`, odd characters have `S₂(N, χ)^CM = 0`.
4. Proposition 6.9, geometric part: given `Global69Bound`, `EpsLocalId`, `ConductorLocal` and
   `CMInputs`, for `N > 200` outside `Levels.exactLevels` and every character `χ` modulo `N`,
   `2 dim S₂(N, χ)^CM + 1 < g(X₀(N))`, the hypothesis of Lemma 6.6. -/
theorem result :
    (∀ (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ),
      DimensionBridge.cmSubspace N χ ≤ DimensionBridge.actualSpace N χ ∧
      DimensionBridge.B N χ = EvenCharacterTypes.B N χ ∧
      ∀ D : ℕ, finrank ℂ (DimensionBridge.cmSubspaceBy N χ D) =
        ∑ M : {M : ℕ+ // (M : ℕ) ∣ N},
          (N / M.val).divisors.card * DimensionBridge.cmCount N χ D M.val) ∧
    (CMInputs → DimensionBridge.RibetHeckeCount) ∧
    (CMInputs → ∀ (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ), DimensionBridge.IsEvenChar χ →
      DimensionBridge.cmSubspace N χ ≤ DimensionBridge.actualSpace N χ ∧
      (finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) ≤ DimensionBridge.B N χ ∧
      ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) → D ∣ N → 4 < D →
        (finrank ℂ (DimensionBridge.cmSubspaceBy N χ D) : ℤ) =
          DimensionBridge.classNum D * ∏ p ∈ N.primeFactors, DimensionBridge.EFactor N D χ p) ∧
    (CMInputs → ∀ (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ),
      ¬ DimensionBridge.IsEvenChar χ → DimensionBridge.cmSubspace N χ = ⊥) ∧
    (FullScanSpec.Goal.Global69Bound → EvenCharacterTypes.EpsLocalId →
      EvenCharacterTypes.ConductorLocal → CMInputs →
      ∀ (N : ℕ) [NeZero N], 200 < N → N ∉ Levels.exactLevels → ∀ χ : (ZMod N)ˣ →* ℂˣ,
        2 * (finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) + 1 <
          (Analytic.genus (CongruenceSubgroup.Gamma0 N) : ℤ)) :=
  ⟨fun N _ χ ↦ ⟨DimensionBridge.cmSubspace_le_actualSpace χ, B_eq_EC N χ,
      fun D ↦ DimensionBridge.finrank_cmSubspaceBy χ D⟩,
    ribetHeckeCount_of_cmInputs, prop63,
    fun H _ _ _ hχ ↦ cmSubspace_eq_bot_of_not_even H hχ,
    fun HG HE HC H N _ h200 hN χ ↦ two_mul_finrank_add_one_lt_genus HG HE HC H N h200 hN χ⟩

end

end Paper60.CMBridgeWork.BridgeAssembly
