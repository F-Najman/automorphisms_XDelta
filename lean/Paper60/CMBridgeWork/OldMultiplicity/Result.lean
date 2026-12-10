import Mathlib
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-! # Stage OldMultiplicity (parent C03): degeneracy multiplicities of CM newforms

On the actual space `S₂(Γ₁(N))` (Tau Ceti's `CuspForm ((Gamma1 N).map (mapGL ℝ)) 2`), with its
actual old subspace `cuspFormsOld N 2` and nebentypus spaces `cuspFormCharSpace 2 χ`, a newform
`g` of level `M ∣ N` contributes the block `span {V_d g : d M ∣ N}` (degeneracy maps
`(V_d g)(τ) = g(dτ)`). We prove that

* the `V_d g` are linearly independent, so the block has dimension exactly `τ(N/M)`;
* `τ(N/M) = ∏_{p ∣ N} (v_p(N) - v_p(M) + 1)` (product of the local multiplicities);
* the block is the **whole** joint eigenspace of `g`'s diamond/good-Hecke eigenvalue system in
  `S₂(Γ₁(N))`, so every space of forms attached to `g` has dimension `≤ τ(N/M)`;
* with matching nebentypus the block lies in `S₂(N, χ)` and, for `M ≠ N`, in the actual old
  subspace of `S₂(N, χ)`; with non-matching nebentypus it meets `S₂(N, χ)` in `0`; for `M = N`
  it meets the old subspace in `0`;
* blocks of different newforms are independent, so CM newforms contribute
  `∑ τ(N/M)` to the actual old subspace of `S₂(N, χ)`.

See `HANDOFF.md`. -/

namespace Paper60.CMBridgeWork.OldMultiplicity

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2 _root_.CuspForm
open scoped MatrixGroups ModularForm

noncomputable section

variable {N : ℕ} {k : ℤ}

/-! ## 1. Degeneracy blocks -/

/-- A newform of some level `M ∣ N` (with `M` a positive natural number). -/
abbrev NewIdx (N : ℕ) (k : ℤ) := Σ M : {M : ℕ+ // (M : ℕ) ∣ N}, Newform M.val k

/-- Degeneracy indices: `d ≥ 1` with `d M ∣ N`, i.e. `d ∣ N / M`. -/
abbrev DegIndex (N M : ℕ) := {d : ℕ+ // (d : ℕ) * M ∣ N}

/-- The degeneracy image `V_d g ∈ S_k(Γ₁(N))`, `(V_d g)(τ) = g(dτ)`. -/
def degForm (N : ℕ) (k : ℤ) (j : NewIdx N k) (d : DegIndex N j.1.val) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  CuspForm.levelRaise d.val (Gamma1_map_le_conjAct_scaleGL_of_dvd d.property) j.2.toCuspForm

/-- The degeneracy block of a newform `g` of level `M ∣ N`: `span {V_d g : d M ∣ N}`. -/
def degeneracySpan (N : ℕ) (k : ℤ) (j : NewIdx N k) :
    Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Submodule.span ℂ (Set.range (degForm N k j))

/-- **Linear independence of the degeneracy images of one newform.** -/
theorem linearIndependent_degForm (j : NewIdx N k) : LinearIndependent ℂ (degForm N k j) :=
  _root_.CuspForm.linearIndependent_levelRaise (one_mem_strictPeriods_Gamma1_map _)
    (d := fun d : DegIndex N j.1.val ↦ (d.val : ℕ))
    (fun _ _ h ↦ Subtype.ext (PNat.eq h))
    (fun d ↦ Gamma1_map_le_conjAct_scaleGL_of_dvd d.property) j.2.ne_zero

/-- `{d ≥ 1 : d M ∣ N}` is the set of divisors of `N / M`. -/
def degIndexEquiv {M : ℕ} (hN : N ≠ 0) (hM : M ∣ N) (hM0 : M ≠ 0) :
    DegIndex N M ≃ (N / M).divisors where
  toFun d := ⟨d.val, Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hM).mpr (by
      rw [mul_comm]; exact d.property),
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hM) (Nat.pos_of_ne_zero hM0)).ne'⟩⟩
  invFun e := ⟨⟨e.val, Nat.pos_of_mem_divisors e.property⟩, by
    rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hM).mp (Nat.dvd_of_mem_divisors e.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_degIndex {M : ℕ} (hN : N ≠ 0) (hM : M ∣ N) (hM0 : M ≠ 0) :
    Nat.card (DegIndex N M) = (N / M).divisors.card := by
  rw [Nat.card_congr (degIndexEquiv hN hM hM0), Nat.card_eq_finsetCard]

instance [NeZero N] (M : ℕ) : Finite (DegIndex N M) :=
  Finite.of_injective (fun d : DegIndex N M ↦ (⟨d.val, by
      have hN : N ≠ 0 := NeZero.ne N
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hN)
        (dvd_of_mul_right_dvd d.property)))⟩ : Finset.range (N + 1)))
    (fun _ _ h ↦ Subtype.ext (PNat.eq (by simpa using congrArg Subtype.val h)))

instance [NeZero N] : Finite {M : ℕ+ // (M : ℕ) ∣ N} :=
  Finite.of_injective (fun M : {M : ℕ+ // (M : ℕ) ∣ N} ↦ (⟨M.val, by
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (NeZero.ne N)) M.property))⟩ : Finset.range (N + 1)))
    (fun _ _ h ↦ Subtype.ext (PNat.eq (by simpa using congrArg Subtype.val h)))

instance [NeZero N] : Fintype {M : ℕ+ // (M : ℕ) ∣ N} := Fintype.ofFinite _

/-- **Degeneracy multiplicity of one newform (exact).** The block of a newform of level `M ∣ N`
has dimension exactly `τ(N / M)`. -/
theorem finrank_degeneracySpan [NeZero N] (j : NewIdx N k) :
    Module.finrank ℂ (degeneracySpan N k j) = (N / (j.1.val : ℕ)).divisors.card := by
  classical
  have : Fintype (DegIndex N j.1.val) := Fintype.ofFinite _
  rw [degeneracySpan, finrank_span_eq_card (linearIndependent_degForm j),
    ← Nat.card_eq_fintype_card, card_degIndex (NeZero.ne N) j.1.property j.1.val.ne_zero]

/-- **Product of the local multiplicities.** For `M ∣ N`,
`τ(N / M) = ∏_{p ∣ N} (v_p(N) - v_p(M) + 1)`. -/
theorem card_divisors_div_eq_prod_local {M : ℕ} (hN : N ≠ 0) (hM : M ∣ N) (hM0 : M ≠ 0) :
    (N / M).divisors.card =
      ∏ p ∈ N.primeFactors, (N.factorization p - M.factorization p + 1) := by
  have hQ : N / M ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hM) (Nat.pos_of_ne_zero hM0)).ne'
  rw [Nat.card_divisors hQ]
  have hsub : (N / M).primeFactors ⊆ N.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd hM) hN
  rw [Finset.prod_subset hsub (fun q hq hq' ↦ by
    simp [Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hq' (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, hd, hQ⟩))])]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_div hM, Finsupp.tsub_apply]

/-! ## 2. The block is the full joint eigenspace of the newform -/

/-- Diamond operators and good Hecke operators `T_q` (`q ∤ N` prime) on `S_k(Γ₁(N))`. -/
def heckeFamily (N : ℕ) [NeZero N] (k : ℤ) :
    (ZMod N)ˣ ⊕ {q : ℕ // q.Prime ∧ Nat.Coprime q N} →
      Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Sum.elim (diamondOpCuspHom k) (fun q ↦ heckeTCuspNat k q.val (_hn := ⟨q.property.1.ne_zero⟩))

/-- The eigenvalue system of `g` for `heckeFamily`: `⟨u⟩ ↦ χ_g(u mod M)`, `T_q ↦ a_q(g)`. -/
def eigenSystem (N : ℕ) (k : ℤ) (j : NewIdx N k) :
    (ZMod N)ˣ ⊕ {q : ℕ // q.Prime ∧ Nat.Coprime q N} → ℂ :=
  Sum.elim (fun u ↦ (j.2.χ (ZMod.unitsMap j.1.property u) : ℂ))
    (fun q ↦ j.2.eigenvalue ⟨q.val, q.property.1.pos⟩ (q.property.2.coprime_dvd_right j.1.property))

/-- The joint eigenspace in `S_k(Γ₁(N))` of the eigenvalue system of `g`: all forms `F` with
`⟨u⟩F = χ_g(u)F` for all `u` and `T_q F = a_q(g) F` for all primes `q ∤ N`. -/
def jointEigenspace (N : ℕ) [NeZero N] (k : ℤ) (j : NewIdx N k) :
    Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  ⨅ i, (heckeFamily N k i).eigenspace (eigenSystem N k j i)

/-- Strong multiplicity one across levels: distinct newforms of levels dividing `N` have distinct
eigenvalue systems. -/
theorem eigenSystem_injective [NeZero N] (k : ℤ) : Function.Injective (eigenSystem N k) := by
  rintro ⟨⟨M₁, hM₁⟩, g₁⟩ ⟨⟨M₂, hM₂⟩, g₂⟩ heq
  have hχ : g₁.χ.comp (ZMod.unitsMap hM₁) = g₂.χ.comp (ZMod.unitsMap hM₂) :=
    MonoidHom.ext fun u ↦ Units.ext (congrFun heq (Sum.inl u))
  obtain ⟨hM, hcoe⟩ := Newform.level_eq_and_coe_eq_of_comp_unitsMap_eq g₁ g₂ hM₁ hM₂ rfl hχ.symm
    (S := ∅) fun p hp hpN _ ↦ congrFun heq (Sum.inr ⟨p, hp, hpN⟩)
  obtain rfl : M₁ = M₂ := PNat.eq hM
  exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Newform.ext (DFunLike.coe_injective hcoe)))

theorem degeneracySpan_le_jointEigenspace [NeZero N] (k : ℤ) (j : NewIdx N k) :
    degeneracySpan N k j ≤ jointEigenspace N k j := by
  rw [degeneracySpan, Submodule.span_le, Set.range_subset_iff]
  intro d
  refine (Submodule.mem_iInf _).mpr ?_
  rintro (u | q)
  · have hχ := (mem_cuspFormCharSpace_iff k _ _).mp
      (CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd d.property j.2.χ j.2.mem_charSpace) u
    rw [Module.End.mem_eigenspace_iff]
    exact hχ
  · rw [Module.End.mem_eigenspace_iff]
    exact j.2.heckeTCuspNat_levelRaise_eq_eigenvalue_smul d.property q.property.1 q.property.2

theorem iSupIndep_jointEigenspace [NeZero N] (k : ℤ) :
    iSupIndep (jointEigenspace N k) :=
  (iSupIndep_iInf_eigenspace (heckeFamily N k)).comp (eigenSystem_injective k)

/-- The blocks of all newforms of levels dividing `N` span `S_k(Γ₁(N))` (Tau Ceti's
`Newform.span_levelRaise_eq_top`). -/
theorem iSup_degeneracySpan_eq_top (N : ℕ) [NeZero N] (k : ℤ) :
    ⨆ j : NewIdx N k, degeneracySpan N k j = ⊤ := by
  refine eq_top_iff.mpr ((Newform.span_levelRaise_eq_top N k).ge.trans (Submodule.span_le.mpr ?_))
  rintro F ⟨M, d, hM0, hd0, h, g, rfl⟩
  let j : NewIdx N k := ⟨⟨⟨M, Nat.pos_of_ne_zero hM0.out⟩, dvd_of_mul_left_dvd h⟩, g⟩
  exact Submodule.mem_iSup_of_mem j
    (Submodule.subset_span ⟨⟨⟨d, Nat.pos_of_ne_zero hd0.out⟩, h⟩, rfl⟩)

/-- **The block of `g` is the whole joint eigenspace of `g`'s eigenvalue system.** -/
theorem jointEigenspace_eq_degeneracySpan [NeZero N] (k : ℤ) (j : NewIdx N k) :
    jointEigenspace N k j = degeneracySpan N k j := by
  refine le_antisymm (fun F hF ↦ ?_) (degeneracySpan_le_jointEigenspace k j)
  have htop : F ∈ degeneracySpan N k j ⊔ ⨆ j' ≠ j, degeneracySpan N k j' := by
    rw [← iSup_split_single, iSup_degeneracySpan_eq_top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp htop
  have hbE : b ∈ jointEigenspace N k j := by
    have := Submodule.sub_mem _ hF (degeneracySpan_le_jointEigenspace k j ha)
    simpa using this
  have hbO : b ∈ ⨆ j' ≠ j, jointEigenspace N k j' :=
    iSup₂_mono (fun j' _ ↦ degeneracySpan_le_jointEigenspace k j') hb
  have hb0 : b = 0 := (Submodule.disjoint_def.mp (iSupIndep_jointEigenspace k j)) b hbE hbO
  simpa [hb0] using ha

/-- **At most `τ(N/M)`:** every space of forms carrying the eigenvalue system of a newform `g`
of level `M ∣ N` has dimension at most `τ(N / M)`. -/
theorem finrank_le_of_le_jointEigenspace [NeZero N] (j : NewIdx N k)
    {W : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)} (hW : W ≤ jointEigenspace N k j) :
    Module.finrank ℂ W ≤ (N / (j.1.val : ℕ)).divisors.card := by
  rw [← finrank_degeneracySpan j, ← jointEigenspace_eq_degeneracySpan k j]
  exact Submodule.finrank_mono hW

/-! ## 3. Nebentypus and the actual old subspace -/

/-- **The actual space** `S_k(N, χ)` inside `S_k(Γ₁(N))`. -/
abbrev actualSpace (N : ℕ) (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  cuspFormCharSpace k χ

/-- **The actual old subspace** `S_k(N, χ)^old = S_k(Γ₁(N))^old ∩ S_k(N, χ)`, with Tau Ceti's
`cuspFormsOld N k` (the span of all `V_d S_k(Γ₁(M))`, `d M ∣ N`, `M ≠ N`). -/
abbrev actualOldSpace (N : ℕ) [NeZero N] (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  cuspFormsOld N k ⊓ cuspFormCharSpace k χ

/-- The nebentypus of `g` (level `M ∣ N`) induces `χ` modulo `N`. -/
def Induces (j : NewIdx N k) (χ : (ZMod N)ˣ →* ℂˣ) : Prop :=
  j.2.χ.comp (ZMod.unitsMap j.1.property) = χ

theorem disjoint_cuspFormCharSpace {ψ χ : (ZMod N)ˣ →* ℂˣ} (h : ψ ≠ χ) :
    Disjoint (cuspFormCharSpace k ψ) (cuspFormCharSpace k χ) := by
  rw [Submodule.disjoint_def]
  intro f hψ hχ
  obtain ⟨u, hu⟩ : ∃ u, ψ u ≠ χ u := by
    by_contra hc
    push Not at hc
    exact h (MonoidHom.ext hc)
  have e := ((mem_cuspFormCharSpace_iff k ψ f).mp hψ u).symm.trans
    ((mem_cuspFormCharSpace_iff k χ f).mp hχ u)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
  refine e.resolve_left fun e' ↦ hu (Units.ext (sub_eq_zero.mp e'))

theorem degeneracySpan_le_cuspFormCharSpace (j : NewIdx N k) :
    degeneracySpan N k j ≤ cuspFormCharSpace k (j.2.χ.comp (ZMod.unitsMap j.1.property)) := by
  rw [degeneracySpan, Submodule.span_le, Set.range_subset_iff]
  intro d
  exact CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd d.property j.2.χ j.2.mem_charSpace

/-- **Matching nebentypus:** the block lies in `S_k(N, χ)`. -/
theorem degeneracySpan_le_actualSpace {j : NewIdx N k} {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : Induces j χ) : degeneracySpan N k j ≤ actualSpace N k χ :=
  hχ ▸ degeneracySpan_le_cuspFormCharSpace j

/-- **Non-matching nebentypus:** the block meets `S_k(N, χ)` only in `0`. -/
theorem degeneracySpan_inf_actualSpace_eq_bot {j : NewIdx N k} {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : ¬ Induces j χ) : degeneracySpan N k j ⊓ actualSpace N k χ = ⊥ :=
  disjoint_iff.mp ((disjoint_cuspFormCharSpace hχ).mono_left
    (degeneracySpan_le_cuspFormCharSpace j))

/-- For a proper level `M ≠ N`, the block lies in the actual old subspace of `S_k(Γ₁(N))`. -/
theorem degeneracySpan_le_cuspFormsOld [NeZero N] {j : NewIdx N k} (hMN : (j.1.val : ℕ) ≠ N) :
    degeneracySpan N k j ≤ cuspFormsOld N k := by
  rw [degeneracySpan, Submodule.span_le, Set.range_subset_iff]
  intro d
  exact levelRaise_mem_cuspFormsOld d.property hMN k _

/-- **Matching nebentypus, proper level:** the block lies in the actual old subspace of
`S_k(N, χ)`. -/
theorem degeneracySpan_le_actualOldSpace [NeZero N] {j : NewIdx N k} {χ : (ZMod N)ˣ →* ℂˣ}
    (hMN : (j.1.val : ℕ) ≠ N) (hχ : Induces j χ) :
    degeneracySpan N k j ≤ actualOldSpace N k χ :=
  le_inf (degeneracySpan_le_cuspFormsOld hMN) (degeneracySpan_le_actualSpace hχ)

/-- A newform of level exactly `N` spans its own block, which lies in the new subspace. -/
theorem degeneracySpan_le_cuspFormsNew [NeZero N] {j : NewIdx N k} (hMN : (j.1.val : ℕ) = N) :
    degeneracySpan N k j ≤ cuspFormsNew N k := by
  obtain ⟨⟨M, hdvd⟩, g⟩ := j
  dsimp only at hMN g
  subst hMN
  rw [degeneracySpan, Submodule.span_le, Set.range_subset_iff]
  rintro ⟨d, hd⟩
  have hd1 : (d : ℕ) = 1 := by
    have h1 := Nat.le_of_dvd M.pos hd
    have h2 := d.pos
    have h3 := M.pos
    nlinarith
  obtain rfl : d = 1 := PNat.eq hd1
  have key : ∀ h, CuspForm.levelRaise (k := k) 1 h g.toCuspForm ∈ cuspFormsNew (M : ℕ) k :=
    fun h ↦ by rw [CuspForm.levelRaise_one_self]; exact g.isNew
  exact key _

/-- A newform of level exactly `N` contributes nothing to the old subspace. -/
theorem degeneracySpan_inf_cuspFormsOld_eq_bot [NeZero N] {j : NewIdx N k}
    (hMN : (j.1.val : ℕ) = N) : degeneracySpan N k j ⊓ cuspFormsOld N k = ⊥ :=
  disjoint_iff.mp ((disjoint_cuspFormsOld_cuspFormsNew N k).symm.mono_left
    (degeneracySpan_le_cuspFormsNew hMN))

/-- **Contribution of one newform to `S_k(N, χ)` (exact):** `τ(N/M)` if its nebentypus induces
`χ`, and `0` otherwise. -/
theorem finrank_degeneracySpan_inf_actualSpace [NeZero N] (j : NewIdx N k)
    (χ : (ZMod N)ˣ →* ℂˣ) [Decidable (Induces j χ)] :
    Module.finrank ℂ (degeneracySpan N k j ⊓ actualSpace N k χ : Submodule ℂ _) =
      if Induces j χ then (N / (j.1.val : ℕ)).divisors.card else 0 := by
  split_ifs with hχ
  · rw [inf_eq_left.mpr (degeneracySpan_le_actualSpace hχ), finrank_degeneracySpan]
  · rw [degeneracySpan_inf_actualSpace_eq_bot hχ, finrank_bot]

/-- **Contribution of one newform to the actual old subspace of `S_k(N, χ)` (exact):**
`τ(N/M)` if `M ≠ N` and its nebentypus induces `χ`, and `0` otherwise. -/
theorem finrank_degeneracySpan_inf_actualOldSpace [NeZero N] (j : NewIdx N k)
    (χ : (ZMod N)ˣ →* ℂˣ) [Decidable (Induces j χ)] :
    Module.finrank ℂ (degeneracySpan N k j ⊓ actualOldSpace N k χ : Submodule ℂ _) =
      if (j.1.val : ℕ) ≠ N ∧ Induces j χ then (N / (j.1.val : ℕ)).divisors.card else 0 := by
  split_ifs with h
  · rw [inf_eq_left.mpr (degeneracySpan_le_actualOldSpace h.1 h.2), finrank_degeneracySpan]
  · rw [not_and_or, not_not] at h
    rcases h with hMN | hχ
    · have : degeneracySpan N k j ⊓ actualOldSpace N k χ = ⊥ :=
        eq_bot_iff.mpr ((inf_le_inf_left _ inf_le_left).trans
          (degeneracySpan_inf_cuspFormsOld_eq_bot hMN).le)
      rw [this, finrank_bot]
    · have : degeneracySpan N k j ⊓ actualOldSpace N k χ = ⊥ :=
        eq_bot_iff.mpr ((inf_le_inf_left _ inf_le_right).trans
          (degeneracySpan_inf_actualSpace_eq_bot hχ).le)
      rw [this, finrank_bot]

/-! ## 4. Several newforms: independence of blocks and the CM old contribution -/

theorem iSupIndep_degeneracySpan [NeZero N] (k : ℤ) : iSupIndep (degeneracySpan N k) :=
  (iSupIndep_jointEigenspace k).mono fun j ↦ degeneracySpan_le_jointEigenspace k j

/-- **All `V_d g` (`g` a newform of level `M ∣ N`, `d M ∣ N`) are linearly independent**
(Diamond–Shurman 5.8.3, independence half). -/
theorem linearIndependent_degForm_sigma (N : ℕ) [NeZero N] (k : ℤ) :
    LinearIndependent ℂ (fun x : Σ j : NewIdx N k, DegIndex N j.1.val ↦ degForm N k x.1 x.2) :=
  linearIndependent_iUnion_finite (fun j ↦ linearIndependent_degForm j)
    fun _ _ _ hjt ↦ (iSupIndep_degeneracySpan k).disjoint_biSup hjt

/-- Degeneracy indices of a family `P` of newforms. -/
abbrev AggIndex (N : ℕ) (k : ℤ) (P : NewIdx N k → Prop) :=
  Σ j : {j : NewIdx N k // P j}, DegIndex N j.1.1.val

/-- The span of all `V_d g` with `g` in the family `P` and `d M ∣ N`. -/
def aggSpan (N : ℕ) (k : ℤ) (P : NewIdx N k → Prop) :
    Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Submodule.span ℂ (Set.range fun x : AggIndex N k P ↦ degForm N k x.1.1 x.2)

theorem aggSpan_eq_iSup (P : NewIdx N k → Prop) :
    aggSpan N k P = ⨆ j : {j : NewIdx N k // P j}, degeneracySpan N k j.1 := by
  rw [aggSpan, Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion]
  rfl

theorem linearIndependent_aggForm [NeZero N] (P : NewIdx N k → Prop) :
    LinearIndependent ℂ (fun x : AggIndex N k P ↦ degForm N k x.1.1 x.2) :=
  (linearIndependent_degForm_sigma N k).comp (fun x : AggIndex N k P ↦ ⟨x.1.1, x.2⟩)
    fun ⟨⟨j₁, _⟩, d₁⟩ ⟨⟨j₂, _⟩, d₂⟩ h ↦ by
      simp only [Sigma.mk.inj_iff] at h
      obtain ⟨rfl, hd⟩ := h
      obtain rfl := eq_of_heq hd
      rfl

/-- Regrouping the indices by level. -/
def aggIndexEquiv (P : NewIdx N k → Prop) :
    AggIndex N k P ≃ Σ M : {M : ℕ+ // (M : ℕ) ∣ N},
      {g : Newform M.val k // P ⟨M, g⟩} × DegIndex N M.val where
  toFun x := ⟨x.1.1.1, ⟨x.1.1.2, x.1.2⟩, x.2⟩
  invFun y := ⟨⟨⟨y.1, y.2.1.1⟩, y.2.1.2⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Dimension of the contribution of a family of newforms:**
`dim span {V_d g : g ∈ P, d M ∣ N} = ∑_{M ∣ N} τ(N/M) · #{g ∈ P of level M}`. -/
theorem finrank_aggSpan [NeZero N] (P : NewIdx N k → Prop) :
    Module.finrank ℂ (aggSpan N k P) =
      ∑ M : {M : ℕ+ // (M : ℕ) ∣ N},
        (N / (M.val : ℕ)).divisors.card * Nat.card {g : Newform M.val k // P ⟨M, g⟩} := by
  classical
  have : Fintype (AggIndex N k P) := Fintype.ofFinite _
  rw [aggSpan, finrank_span_eq_card (linearIndependent_aggForm P), ← Nat.card_eq_fintype_card,
    Nat.card_congr (aggIndexEquiv P), Nat.card_sigma]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Nat.card_prod, card_degIndex (NeZero.ne N) M.property M.val.ne_zero, mul_comm]

/-- **CM by `ℚ(√-D)`** (Ribet's notion, all-good-primes form; same as in `DimensionBridge`):
`a_p(g) = 0` for every prime `p ∤ M` with `(-D/p) = -1`. -/
def HasCMBy {M : ℕ} [NeZero M] (g : Newform M 2) (D : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ M → kroneckerSym (-(D : ℤ)) p = -1 →
    (qExpansion 1 g.toCuspForm).coeff p = 0

/-- CM newforms by `ℚ(√-D)` of proper level `M ∣ N`, `M ≠ N`, with nebentypus inducing `χ`. -/
def IsCMOld (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) (j : NewIdx N 2) : Prop :=
  Induces j χ ∧ HasCMBy j.2 D ∧ (j.1.val : ℕ) ≠ N

/-- The span of all `V_d g`, `g` in `IsCMOld N χ D`, lies in the actual old subspace. -/
theorem aggSpan_cmOld_le_actualOldSpace [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) :
    aggSpan N 2 (IsCMOld N χ D) ≤ actualOldSpace N 2 χ := by
  rw [aggSpan_eq_iSup]
  exact iSup_le fun j ↦ degeneracySpan_le_actualOldSpace j.2.2.2 j.2.1

theorem degeneracySpan_le_aggSpan {P : NewIdx N k → Prop} {j : NewIdx N k} (hj : P j) :
    degeneracySpan N k j ≤ aggSpan N k P := by
  rw [aggSpan_eq_iSup]
  exact le_iSup (fun j : {j : NewIdx N k // P j} ↦ degeneracySpan N k j.1) ⟨j, hj⟩

/-! ## 5. Stage endpoint -/

/-- The index of a newform `g` of level `M ∣ N`. -/
abbrev ofNewform {M : ℕ+} (hM : (M : ℕ) ∣ N) (g : Newform M k) : NewIdx N k := ⟨⟨M, hM⟩, g⟩

open Classical in
/-- **Stage endpoint (OldMultiplicity).** Let `N ≥ 1`, `χ` a character modulo `N`, `D ∈ ℕ`,
and `g` a weight-two newform of level `M ∣ N` with CM by `ℚ(√-D)`. Write
`V_d g = g(dτ)` for `d M ∣ N`. Then:
1. the `V_d g` are linearly independent;
2. their span (the block of `g`) has dimension exactly `τ(N/M)`;
3. `τ(N/M) = ∏_{p ∣ N} (v_p(N) - v_p(M) + 1)`;
4. the block is the whole joint eigenspace of `g`'s eigenvalues for the diamond operators and the
   `T_q`, `q ∤ N`, so every space of forms attached to `g` has dimension `≤ τ(N/M)`;
5. if the nebentypus of `g` induces `χ`, the block lies in `S₂(N, χ)`; otherwise it meets
   `S₂(N, χ)` in `0`;
6. if `M ≠ N` and the nebentypus matches, the block lies in the actual old subspace
   `S₂(Γ₁(N))^old ∩ S₂(N, χ)`, and inside the span of all CM old blocks; if `M = N` the block
   meets the old subspace in `0`;
7. the dimension of the intersection of the block with the actual old subspace of `S₂(N, χ)` is
   `τ(N/M)` if `M ≠ N` and the nebentypus matches, and `0` otherwise;
8. all CM-by-`ℚ(√-D)` newforms of proper level `M' ∣ N` with nebentypus inducing `χ` together
   contribute a subspace of the actual old subspace of dimension exactly
   `∑_{M' ∣ N} τ(N/M') · #{such newforms of level M'}`. -/
theorem result (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) {M : ℕ+} (hM : (M : ℕ) ∣ N)
    (g : Newform M 2) (hCM : HasCMBy g D) :
    LinearIndependent ℂ (degForm N 2 (ofNewform hM g)) ∧
    Module.finrank ℂ (degeneracySpan N 2 (ofNewform hM g)) = (N / (M : ℕ)).divisors.card ∧
    (N / (M : ℕ)).divisors.card =
      ∏ p ∈ N.primeFactors, (N.factorization p - (M : ℕ).factorization p + 1) ∧
    jointEigenspace N 2 (ofNewform hM g) = degeneracySpan N 2 (ofNewform hM g) ∧
    (∀ W : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) 2),
      W ≤ jointEigenspace N 2 (ofNewform hM g) → Module.finrank ℂ W ≤ (N / (M : ℕ)).divisors.card) ∧
    (Induces (ofNewform hM g) χ → degeneracySpan N 2 (ofNewform hM g) ≤ actualSpace N 2 χ) ∧
    (¬ Induces (ofNewform hM g) χ →
      degeneracySpan N 2 (ofNewform hM g) ⊓ actualSpace N 2 χ = ⊥) ∧
    ((M : ℕ) ≠ N → Induces (ofNewform hM g) χ →
      degeneracySpan N 2 (ofNewform hM g) ≤ actualOldSpace N 2 χ ∧
      degeneracySpan N 2 (ofNewform hM g) ≤ aggSpan N 2 (IsCMOld N χ D)) ∧
    ((M : ℕ) = N → degeneracySpan N 2 (ofNewform hM g) ⊓ cuspFormsOld N 2 = ⊥) ∧
    Module.finrank ℂ
        (degeneracySpan N 2 (ofNewform hM g) ⊓ actualOldSpace N 2 χ : Submodule ℂ _) =
      (if (M : ℕ) ≠ N ∧ Induces (ofNewform hM g) χ then (N / (M : ℕ)).divisors.card else 0) ∧
    aggSpan N 2 (IsCMOld N χ D) ≤ actualOldSpace N 2 χ ∧
    Module.finrank ℂ (aggSpan N 2 (IsCMOld N χ D)) =
      ∑ M' : {M' : ℕ+ // (M' : ℕ) ∣ N}, (N / (M'.val : ℕ)).divisors.card *
        Nat.card {g' : Newform M'.val 2 // IsCMOld N χ D ⟨M', g'⟩} :=
  ⟨linearIndependent_degForm _,
    finrank_degeneracySpan _,
    card_divisors_div_eq_prod_local (NeZero.ne N) hM M.ne_zero,
    jointEigenspace_eq_degeneracySpan 2 _,
    fun _ hW ↦ finrank_le_of_le_jointEigenspace _ hW,
    degeneracySpan_le_actualSpace,
    degeneracySpan_inf_actualSpace_eq_bot,
    fun hMN hχ ↦ ⟨degeneracySpan_le_actualOldSpace hMN hχ,
      degeneracySpan_le_aggSpan ⟨hχ, hCM, hMN⟩⟩,
    fun hMN ↦ degeneracySpan_inf_cuspFormsOld_eq_bot (j := ofNewform hM g) hMN,
    finrank_degeneracySpan_inf_actualOldSpace _ χ,
    aggSpan_cmOld_le_actualOldSpace χ D,
    finrank_aggSpan _⟩

end

end Paper60.CMBridgeWork.OldMultiplicity
