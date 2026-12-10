import Mathlib
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
import TauCeti.NumberTheory.Divisors

/-! # Stage DimensionBridge (parent C03): Proposition 6.3 on the actual space

See `HANDOFF.md` for the statement, the hypotheses and the audit. -/

namespace Paper60.CMBridgeWork.DimensionBridge

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2 _root_.CuspForm
open scoped MatrixGroups ModularForm

noncomputable section

/-! ## 1. Linear independence of all level-raised newforms

Local port of `HeckeRing.GL2.Newform.linearIndependent_levelRaise` from Tau Ceti's
`Newforms/DirectSum.lean` (same pin), whose olean is not built in this environment. -/

variable {N : ℕ} {k : ℤ}

/-- Joint diamond/Hecke eigenvalue system of `V_d g`. -/
def lrEigenvalues (N : ℕ) (k : ℤ) (j : Σ M : {M : ℕ+ // (M : ℕ) ∣ N}, Newform M.val k) :
    (ZMod N)ˣ ⊕ {q : ℕ // q.Prime ∧ Nat.Coprime q N} → ℂ :=
  Sum.elim (fun u ↦ (j.2.χ (ZMod.unitsMap j.1.property u) : ℂ))
    (fun q ↦ j.2.eigenvalue ⟨q.val, q.property.1.pos⟩ (q.property.2.coprime_dvd_right j.1.property))

theorem lrEigenvalues_injective [NeZero N] (k : ℤ) : Function.Injective (lrEigenvalues N k) := by
  rintro ⟨⟨M₁, hM₁⟩, g₁⟩ ⟨⟨M₂, hM₂⟩, g₂⟩ heq
  have hχ : g₁.χ.comp (ZMod.unitsMap hM₁) = g₂.χ.comp (ZMod.unitsMap hM₂) :=
    MonoidHom.ext fun u ↦ Units.ext (congrFun heq (Sum.inl u))
  obtain ⟨hM, hcoe⟩ := Newform.level_eq_and_coe_eq_of_comp_unitsMap_eq g₁ g₂ hM₁ hM₂ rfl hχ.symm
    (S := ∅) fun p hp hpN _ ↦ congrFun heq (Sum.inr ⟨p, hp, hpN⟩)
  obtain rfl : M₁ = M₂ := PNat.eq hM
  exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Newform.ext (DFunLike.coe_injective hcoe)))

/-- Diamond operators and good Hecke operators on `S_k(Γ₁(N))`. -/
def lrEndFamily (N : ℕ) [NeZero N] (k : ℤ) :
    (ZMod N)ˣ ⊕ {q : ℕ // q.Prime ∧ Nat.Coprime q N} →
      Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Sum.elim (diamondOpCuspHom k) (fun q ↦ heckeTCuspNat k q.val (_hn := ⟨q.property.1.ne_zero⟩))

/-- The fiber `d ↦ V_d g`. -/
def lrFiber (N : ℕ) (k : ℤ) (j : Σ M : {M : ℕ+ // (M : ℕ) ∣ N}, Newform M.val k)
    (d : {d : ℕ+ // (d : ℕ) * j.1.val ∣ N}) : CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  CuspForm.levelRaise d.val (Gamma1_map_le_conjAct_scaleGL_of_dvd d.property) j.2.toCuspForm

theorem span_range_lrFiber_le [NeZero N] (k : ℤ)
    (j : Σ M : {M : ℕ+ // (M : ℕ) ∣ N}, Newform M.val k) :
    Submodule.span ℂ (Set.range (lrFiber N k j)) ≤
      ⨅ i, (lrEndFamily N k i).eigenspace (lrEigenvalues N k j i) := by
  rw [Submodule.span_le, Set.range_subset_iff]
  intro d
  refine (Submodule.mem_iInf _).mpr ?_
  rintro (u | q)
  · have hχ := (mem_cuspFormCharSpace_iff k _ _).mp
      (CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd d.property j.2.χ j.2.mem_charSpace) u
    rw [Module.End.mem_eigenspace_iff]
    exact hχ
  · rw [Module.End.mem_eigenspace_iff]
    exact j.2.heckeTCuspNat_levelRaise_eq_eigenvalue_smul d.property q.property.1 q.property.2

theorem linearIndependent_lrFiber_sigma (N : ℕ) [NeZero N] (k : ℤ) :
    LinearIndependent ℂ
      (fun ji : Σ j : (Σ M : {M : ℕ+ // (M : ℕ) ∣ N}, Newform M.val k),
        {d : ℕ+ // (d : ℕ) * j.1.val ∣ N} ↦ lrFiber N k ji.1 ji.2) := by
  have hfib (j : Σ M : {M : ℕ+ // (M : ℕ) ∣ N}, Newform M.val k) :
      LinearIndependent ℂ (lrFiber N k j) :=
    _root_.CuspForm.linearIndependent_levelRaise (one_mem_strictPeriods_Gamma1_map _)
      (d := fun d : {d : ℕ+ // (d : ℕ) * j.1.val ∣ N} ↦ (d.val : ℕ))
      (fun _ _ h ↦ Subtype.ext (PNat.eq h))
      (fun d ↦ Gamma1_map_le_conjAct_scaleGL_of_dvd d.property) j.2.ne_zero
  have hindep : iSupIndep fun j ↦ Submodule.span ℂ (Set.range (lrFiber N k j)) :=
    ((iSupIndep_iInf_eigenspace (lrEndFamily N k)).comp
      (lrEigenvalues_injective k)).mono (span_range_lrFiber_le k)
  exact linearIndependent_iUnion_finite hfib fun _ _ _ hjt ↦ hindep.disjoint_biSup hjt

/-- Index of the level-raise family: `(M, d)` with `d * M ∣ N` and a newform `g` of level `M`. -/
abbrev LRIndex (N : ℕ) (k : ℤ) := Σ p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N}, Newform p.val.1 k

/-- The degeneracy image `V_d g ∈ S_k(Γ₁(N))`, `(V_d g)(τ) = g(dτ)`. -/
def lrForm (N : ℕ) (k : ℤ) (x : LRIndex N k) : CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  CuspForm.levelRaise x.1.val.2 (Gamma1_map_le_conjAct_scaleGL_of_dvd x.1.property) x.2.toCuspForm

/-- **All `V_d g` (`d * M ∣ N`, `g` a newform of level `M`) are linearly independent**
(Diamond–Shurman 5.8.3; port of Tau Ceti's `Newform.linearIndependent_levelRaise`). -/
theorem linearIndependent_lrForm (N : ℕ) [NeZero N] (k : ℤ) :
    LinearIndependent ℂ (lrForm N k) := by
  exact (linearIndependent_lrFiber_sigma N k).comp
    (fun x : LRIndex N k ↦
      ⟨⟨⟨x.1.val.1, dvd_of_mul_left_dvd x.1.property⟩, x.2⟩, ⟨x.1.val.2, x.1.property⟩⟩)
    fun ⟨⟨⟨M₁, d₁⟩, h₁⟩, g₁⟩ ⟨⟨⟨M₂, d₂⟩, h₂⟩, g₂⟩ h ↦ by
      simp only [Sigma.mk.inj_iff, Subtype.mk.injEq] at h
      obtain ⟨⟨rfl, hg⟩, hd⟩ := h
      obtain rfl : d₁ = d₂ := Subtype.ext_iff.mp (eq_of_heq hd)
      obtain rfl : g₁ = g₂ := eq_of_heq hg
      rfl

instance (N : ℕ) [NeZero N] (k : ℤ) : Finite (LRIndex N k) := inferInstance

/-- The span of `V_d g` over any set of indices has dimension the size of the set. -/
theorem finrank_span_lrForm_image [NeZero N] (S : Set (LRIndex N k)) :
    Module.finrank ℂ (Submodule.span ℂ (lrForm N k '' S)) = Nat.card S := by
  classical
  have : Fintype S := Fintype.ofFinite S
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card (b := fun x : S ↦ lrForm N k x)
    ((linearIndependent_lrForm N k).comp Subtype.val Subtype.val_injective)).trans
    Nat.card_eq_fintype_card.symm

/-! ## 2. The actual space, CM newforms and the CM subspace -/

/-- **The actual space** `S₂(N, χ)`: weight-two cusp forms on `Γ₁(N)` on which every diamond
operator `⟨u⟩` acts by `χ(u)` (Tau Ceti's `cuspFormCharSpace`), as a subspace of
`S₂(Γ₁(N))`. -/
abbrev actualSpace (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) :
    Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :=
  cuspFormCharSpace 2 χ

/-- `χ` is even: `χ(-1) = 1`. -/
def IsEvenChar (χ : (ZMod N)ˣ →* ℂˣ) : Prop := χ (-1) = 1

/-- **CM by `ℚ(√-D)`** (Ribet's notion, in its all-good-primes form): the Fourier coefficient
`a_p(g)` vanishes at every prime `p ∤ M` that is inert in `ℚ(√-D)`, i.e. with Kronecker symbol
`(-D/p) = -1`. Equivalently `a_p(g) = (-D/p) a_p(g)` for all `p ∤ MD`. -/
def HasCMBy {M : ℕ} [NeZero M] (g : Newform M 2) (D : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ M → kroneckerSym (-(D : ℤ)) p = -1 →
    (qExpansion 1 g.toCuspForm).coeff p = 0

/-- The nebentypus of `g` (level `M`) induces `χ` (level `N`). -/
def Induces {M : ℕ} [NeZero M] (g : Newform M 2) (hM : M ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) : Prop :=
  g.χ.comp (ZMod.unitsMap hM) = χ

/-- Indices `(M, d, g)` with `g` a newform of level `M ∣ N` with CM by `ℚ(√-D)` whose
nebentypus induces `χ`. -/
def cmIndexBy (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) : Set (LRIndex N 2) :=
  {x | Induces x.2 (dvd_of_mul_left_dvd x.1.property) χ ∧ HasCMBy x.2 D}

/-- Indices `(M, d, g)` with `g` a CM newform (by some imaginary quadratic field) of level
`M ∣ N` whose nebentypus induces `χ`. -/
def cmIndex (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) : Set (LRIndex N 2) :=
  {x | Induces x.2 (dvd_of_mul_left_dvd x.1.property) χ ∧
    ∃ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) ∧ HasCMBy x.2 D}

/-- **The contribution of forms with CM by `ℚ(√-D)`**: the span in `S₂(Γ₁(N))` of all
degeneracy images `V_d g` (`d M ∣ N`) of newforms `g` of level `M` with CM by `ℚ(√-D)` whose
nebentypus induces `χ`. -/
def cmSubspaceBy (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) :
    Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :=
  Submodule.span ℂ (lrForm N 2 '' cmIndexBy N χ D)

/-- **The CM subspace** `S₂(N, χ)^CM`: the span of all degeneracy images `V_d g` (`d M ∣ N`) of
CM newforms `g` of level `M` whose nebentypus induces `χ`. -/
def cmSubspace (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) :
    Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :=
  Submodule.span ℂ (lrForm N 2 '' cmIndex N χ)

theorem lrForm_mem_actualSpace [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ} (x : LRIndex N 2)
    (hx : Induces x.2 (dvd_of_mul_left_dvd x.1.property) χ) : lrForm N 2 x ∈ actualSpace N χ := by
  have h := CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd x.1.property x.2.χ x.2.mem_charSpace
  rw [Induces] at hx
  rw [hx] at h
  exact h

/-- The CM subspace is a subspace of the actual space `S₂(N, χ)`. -/
theorem cmSubspace_le_actualSpace [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) :
    cmSubspace N χ ≤ actualSpace N χ :=
  Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact lrForm_mem_actualSpace x hx.1)

theorem cmSubspaceBy_le_actualSpace [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) :
    cmSubspaceBy N χ D ≤ actualSpace N χ :=
  Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact lrForm_mem_actualSpace x hx.1)

/-- Number of newforms of level `M ∣ N` with CM by `ℚ(√-D)` whose nebentypus induces `χ`
(zero if `M ∤ N`). -/
def cmCount (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) (M : ℕ+) : ℕ :=
  if h : (M : ℕ) ∣ N then Nat.card {g : Newform M 2 // Induces g h χ ∧ HasCMBy g D} else 0

/-- Regrouping the CM indices by `(M, d)`. -/
def cmIndexByEquiv (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) :
    cmIndexBy N χ D ≃ Σ p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N},
      {g : Newform p.val.1 2 // Induces g (dvd_of_mul_left_dvd p.property) χ ∧ HasCMBy g D} where
  toFun x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Degeneracy multiplicity, exact (unconditional).** The contribution of forms with CM by
`ℚ(√-D)` to `S₂(N, χ)` has dimension `∑_{M ∣ N} σ₀(N / M) · #{CM newforms of level M}`. -/
theorem finrank_cmSubspaceBy [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) :
    Module.finrank ℂ (cmSubspaceBy N χ D) =
      ∑ M : {M : ℕ+ // (M : ℕ) ∣ N}, (N / M.val).divisors.card * cmCount N χ D M.val := by
  rw [cmSubspaceBy, finrank_span_lrForm_image, Nat.card_congr (cmIndexByEquiv N χ D),
    Nat.card_sigma]
  have h : ∀ p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N},
      Nat.card {g : Newform p.val.1 2 // Induces g (dvd_of_mul_left_dvd p.property) χ ∧
        HasCMBy g D} = cmCount N χ D p.val.1 := fun p ↦ by
    simp only [cmCount, dvd_of_mul_left_dvd p.property, dite_true]
  simp_rw [h]
  simpa only [smul_eq_mul] using
    sum_pnatMulDvd_eq_sum_card_divisors_smul (N := N) (fun M ↦ cmCount N χ D M)

theorem finrank_cmSubspace [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) :
    Module.finrank ℂ (cmSubspace N χ) = Nat.card (cmIndex N χ) :=
  finrank_span_lrForm_image _

/-! ## 3. Local data of Lemma 6.2 / Proposition 6.3 and the semantic `B(χ)`

A local ideal of `O_{F,p}` is encoded by `(x, y) : ℕ × ℕ`: `𝔭^x 𝔭̄^y` if `p` splits,
`p^x` if `p` is inert, `𝔭^x` if `p` ramifies (with `y = 0` in the last two cases). -/

/-- Splitting type of a prime in `F = ℚ(√-D)`. -/
inductive LocalSplit
  | split
  | inert
  | ram
  deriving DecidableEq

/-- Splitting of `p` in `ℚ(√-D)`, read off the Kronecker symbol `(-D/p)`. -/
def splitType (D p : ℕ) : LocalSplit :=
  if kroneckerSym (-(D : ℤ)) p = 1 then .split
  else if kroneckerSym (-(D : ℤ)) p = -1 then .inert else .ram

/-- `v_p` of the norm of a local ideal. -/
def normExp : LocalSplit → ℕ × ℕ → ℕ
  | .split, g => g.1 + g.2
  | .inert, g => 2 * g.1
  | .ram, g => g.1

/-- `v` with `𝔤 ∩ ℤ_p = p^v ℤ_p`. -/
def vExp : LocalSplit → ℕ × ℕ → ℕ
  | .split, g => max g.1 g.2
  | .inert, g => g.1
  | .ram, g => (g.1 + 1) / 2

/-- `#(O_{F,p}^× / U(𝔤))`, as displayed in the manuscript. -/
def unitIndex (p : ℕ) : LocalSplit → ℕ × ℕ → ℕ
  | .split, g => Nat.totient (p ^ g.1) * Nat.totient (p ^ g.2)
  | .inert, g => if g.1 = 0 then 1 else p ^ (2 * g.1) - p ^ (2 * g.1 - 2)
  | .ram, g => if g.1 = 0 then 1 else p ^ g.1 - p ^ (g.1 - 1)

/-- `r(𝔤) = #(O_{F,p}^×/U(𝔤)) / φ(p^v)` if `s ≤ v`, and `0` otherwise. -/
def rLocal (p : ℕ) (t : LocalSplit) (s : ℕ) (g : ℕ × ℕ) : ℕ :=
  if s ≤ vExp t g then unitIndex p t g / Nat.totient (p ^ vExp t g) else 0

/-- `e_p(𝔣_p) = ∑_{𝔤 ∣ 𝔣_p, 𝔣_p 𝔤⁻¹ square-free} μ(𝔣_p 𝔤⁻¹) r(𝔤)`. -/
def eLocal (p : ℕ) (t : LocalSplit) (s : ℕ) (f : ℕ × ℕ) : ℤ :=
  ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range (if t = .split then 2 else 1),
    if a ≤ f.1 ∧ b ≤ f.2 then (-1) ^ (a + b) * (rLocal p t s (f.1 - a, f.2 - b) : ℤ) else 0

/-- Local ideals `𝔣_p` with `v_p(D) + n_p(𝔣_p) ≤ e`. -/
def localIdeals (e δ : ℕ) (t : LocalSplit) : Finset (ℕ × ℕ) :=
  (Finset.range (e + 1) ×ˢ Finset.range (if t = .split then e + 1 else 1)).filter
    (fun g ↦ δ + normExp t g ≤ e)

open Classical in
/-- `ε_F = (-D/·)` raised to level `N` (the trivial character if `-D` is not a fundamental
discriminant dividing `N`; it is used only for those). -/
def epsChar (N D : ℕ) : DirichletCharacter ℂ N :=
  if h : Int.IsFundamentalDiscr (-(D : ℤ)) ∧ D ∣ N then
    DirichletCharacter.changeLevel (show (-(D : ℤ)).natAbs ∣ N by simpa using h.2)
      (kroneckerChar ℂ (-(D : ℤ)) h.1.emod_four_eq_zero_or_one h.1.ne_zero)
  else 1

/-- `s_p(D, χ)`: the conductor exponent at `p` of `χ ε_F`, i.e. of `χ_p ε_{F,p}` on `ℤ_p^×`. -/
def condExp (N D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (p : ℕ) : ℕ :=
  (DirichletCharacter.conductor (MulChar.ofUnitHom χ * epsChar N D)).factorization p

/-- `E_p(D, χ) = ∑_{𝔣_p} e_p(𝔣_p) (v_p(N) - v_p(D) - n_p(𝔣_p) + 1)`. -/
def EFactor (N D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (p : ℕ) : ℤ :=
  ∑ f ∈ localIdeals (N.factorization p) (D.factorization p) (splitType D p),
    eLocal p (splitType D p) (condExp N D χ p) f *
      ((N.factorization p - D.factorization p - normExp (splitType D p) f + 1 : ℕ) : ℤ)

/-- `h(-D)`, as the number of primitive reduced forms of discriminant `-D` (equal to the class
number of `ℚ(√-D)` by Tau Ceti's `classNumber_eq_card_primitiveReducedForms_of_discr_eq`). -/
def classNum (D : ℕ) : ℕ := (primitiveReducedForms D).card

open Classical in
/-- The `D` with `D ∣ N` and `-D` a fundamental discriminant. -/
def discSet (N : ℕ) : Finset ℕ :=
  N.divisors.filter (fun D : ℕ ↦ Int.IsFundamentalDiscr (-(D : ℤ)))

theorem mem_discSet {N D : ℕ} :
    D ∈ discSet N ↔ (D ∣ N ∧ N ≠ 0) ∧ Int.IsFundamentalDiscr (-(D : ℤ)) := by
  classical
  simp [discSet]

/-- **`B(χ) = ∑_D h(-D) ∏_{p ∣ N} E_p(D, χ)`**, over fundamental discriminants `-D` with
`D ∣ N`, defined from the character `χ` itself. -/
def B (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) : ℤ :=
  ∑ D ∈ discSet N, (classNum D : ℤ) * ∏ p ∈ N.primeFactors, EFactor N D χ p

/-- Primes dividing `N`, as a type. -/
abbrev PF (N : ℕ) := {p : ℕ // p ∈ N.primeFactors}

/-- Tuples `(𝔣_p)_{p ∣ N}` of local ideals with `v_p(D) + n_p(𝔣_p) ≤ v_p(N)`; these are the
ideals `𝔣` of `O_F` with `D · N(𝔣) ∣ N` (supported above primes dividing `N`). -/
def tuples (N D : ℕ) : Finset (PF N → ℕ × ℕ) :=
  Fintype.piFinset fun p ↦ localIdeals (N.factorization p) (D.factorization p) (splitType D p)

/-- `N(𝔣) = ∏_p p^{n_p(𝔣_p)}`. -/
def idealNorm (N D : ℕ) (f : PF N → ℕ × ℕ) : ℕ :=
  ∏ p : PF N, (p : ℕ) ^ normExp (splitType D p) (f p)

/-- `∑_{𝔣 : D N(𝔣) = M} ∏_{p ∣ N} e_p(𝔣_p)`. -/
def idealSum (N D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (M : ℕ) : ℤ :=
  ∑ f ∈ tuples N D, if D * idealNorm N D f = M then
    ∏ p : PF N, eLocal p (splitType D p) (condExp N D χ p) (f p) else 0

/-! ### The local–global factorization (unconditional) -/

theorem factorization_idealNorm (N D : ℕ) (f : PF N → ℕ × ℕ) (q : ℕ) :
    (idealNorm N D f).factorization q =
      if h : q ∈ N.primeFactors then normExp (splitType D q) (f ⟨q, h⟩) else 0 := by
  rw [idealNorm, Nat.factorization_prod fun p _ ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero,
    Finset.sum_apply']
  simp_rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨q, h⟩]
    · simp [(Nat.prime_of_mem_primeFactors h).factorization_self]
    · intro p _ hp
      have hpq : (p : ℕ) ≠ q := fun e ↦ hp (Subtype.ext e)
      simp [(Nat.prime_of_mem_primeFactors p.2).factorization, hpq]
    · simp
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hpq : (p : ℕ) ≠ q := fun e ↦ h (e ▸ p.2)
    simp [(Nat.prime_of_mem_primeFactors p.2).factorization, hpq]

theorem idealNorm_ne_zero (N D : ℕ) (f : PF N → ℕ × ℕ) : idealNorm N D f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero

theorem mem_tuples {N D : ℕ} {f : PF N → ℕ × ℕ} (hf : f ∈ tuples N D) (p : PF N) :
    D.factorization p + normExp (splitType D p) (f p) ≤ N.factorization p := by
  have := Fintype.mem_piFinset.mp hf p
  exact (Finset.mem_filter.mp this).2

/-- For a tuple `𝔣`, `D N(𝔣) ∣ N`. -/
theorem dvd_of_mem_tuples {N D : ℕ} (hN : N ≠ 0) (hDN : D ∣ N) {f : PF N → ℕ × ℕ}
    (hf : f ∈ tuples N D) : D * idealNorm N D f ∣ N := by
  have hD : D ≠ 0 := fun h ↦ hN (Nat.eq_zero_of_zero_dvd (h ▸ hDN))
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hD (idealNorm_ne_zero N D f)) hN]
  intro q
  rw [Nat.factorization_mul hD (idealNorm_ne_zero N D f), Finsupp.add_apply,
    factorization_idealNorm]
  split_ifs with h
  · exact mem_tuples hf ⟨q, h⟩
  · simpa using (Nat.factorization_le_iff_dvd hD hN).mpr hDN q

/-- The degeneracy multiplicity `σ₀(N / (D N(𝔣)))` factors as `∏_p (v_p(N) - v_p(D) - n_p + 1)`. -/
theorem card_divisors_div_eq_prod {N D : ℕ} (hN : N ≠ 0) (hDN : D ∣ N) {f : PF N → ℕ × ℕ}
    (hf : f ∈ tuples N D) :
    (N / (D * idealNorm N D f)).divisors.card =
      ∏ p : PF N, (N.factorization p - D.factorization p - normExp (splitType D p) (f p) + 1) := by
  have hD : D ≠ 0 := fun h ↦ hN (Nat.eq_zero_of_zero_dvd (h ▸ hDN))
  have hK := dvd_of_mem_tuples hN hDN hf
  have hQ : N / (D * idealNorm N D f) ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨mul_ne_zero hD (idealNorm_ne_zero N D f), Nat.le_of_dvd
      (Nat.pos_of_ne_zero hN) hK⟩
  have hfac : ∀ q, (N / (D * idealNorm N D f)).factorization q =
      N.factorization q - (D.factorization q + (idealNorm N D f).factorization q) := fun q ↦ by
    rw [Nat.factorization_div hK, Finsupp.tsub_apply,
      Nat.factorization_mul hD (idealNorm_ne_zero N D f), Finsupp.add_apply]
  rw [Nat.card_divisors hQ]
  have hsub : (N / (D * idealNorm N D f)).primeFactors ⊆ N.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd hK) hN
  rw [Finset.prod_subset hsub (fun q hq hq' ↦ by
    simp [Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hq' (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, hd, hQ⟩))]), ← Finset.prod_coe_sort N.primeFactors]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [hfac, factorization_idealNorm, dite_eq_left_of_eq_true (eq_true p.2), Nat.sub_sub]

/-- **Local–global factorization (unconditional).** For `D ∣ N`,
`∑_{M ∣ N} σ₀(N/M) ∑_{𝔣 : D N(𝔣) = M} ∏_p e_p(𝔣_p) = ∏_{p ∣ N} E_p(D, χ)`. -/
theorem sum_card_divisors_mul_idealSum [NeZero N] {D : ℕ} (hDN : D ∣ N)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    ∑ M : {M : ℕ+ // (M : ℕ) ∣ N}, ((N / M.val).divisors.card : ℤ) * idealSum N D χ M.val =
      ∏ p ∈ N.primeFactors, EFactor N D χ p := by
  classical
  have hN : N ≠ 0 := NeZero.ne N
  have hD : D ≠ 0 := fun h ↦ hN (Nat.eq_zero_of_zero_dvd (h ▸ hDN))
  set P : (PF N → ℕ × ℕ) → ℤ := fun f ↦
    ∏ p : PF N, eLocal p (splitType D p) (condExp N D χ p) (f p) with hP
  simp_rw [idealSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have step : ∀ f ∈ tuples N D,
      ∑ M : {M : ℕ+ // (M : ℕ) ∣ N}, ((N / M.val).divisors.card : ℤ) *
        (if D * idealNorm N D f = M.val then P f else 0) =
      ∏ p : PF N, (eLocal p (splitType D p) (condExp N D χ p) (f p) *
        ((N.factorization p - D.factorization p - normExp (splitType D p) (f p) + 1 : ℕ) : ℤ)) := by
    intro f hf
    have hK := dvd_of_mem_tuples hN hDN hf
    have hKpos : 0 < D * idealNorm N D f := Nat.pos_of_ne_zero (mul_ne_zero hD (idealNorm_ne_zero N D f))
    rw [Finset.sum_eq_single ⟨⟨D * idealNorm N D f, hKpos⟩, hK⟩]
    · simp only [PNat.mk_coe, ite_true]
      rw [card_divisors_div_eq_prod hN hDN hf, Finset.prod_mul_distrib, mul_comm, Nat.cast_prod]
    · intro M _ hM
      have hne : D * idealNorm N D f ≠ (M.val : ℕ) := fun h ↦
        hM (Subtype.ext (PNat.eq (by simpa using h.symm)))
      simp [hne]
    · simp
  rw [Finset.sum_congr rfl step, tuples, ← Finset.prod_coe_sort N.primeFactors]
  exact (Finset.prod_univ_sum
    (fun p : PF N ↦ localIdeals (N.factorization p) (D.factorization p) (splitType D p))
    (fun p f ↦ eLocal p (splitType D p) (condExp N D χ p) f *
      ((N.factorization p - D.factorization p - normExp (splitType D p) f + 1 : ℕ) : ℤ))).symm

/-! ## 4. The named input and Proposition 6.3 -/

/-- **Named input `RibetHeckeCount`: Ribet's classification (Proposition 6.1) together with the
Hecke-character count (Lemma 6.2) and the factorization of ideals of `O_F` into local
components.** For an even character `χ` modulo `N`, a fundamental discriminant `-D` and a level
`M ∣ N`, the number of newforms of level `M` and weight two with CM by `ℚ(√-D)` whose
nebentypus induces `χ` is at most `h(-D) ∑_{𝔣 : D N(𝔣) = M} ∏_{p ∣ N} e_p(𝔣_p)`, with equality
when `D > 4`. (By Ribet, these newforms are the `f_ξ` with conductor `𝔣`, `M = D N(𝔣)`,
`ω_p = χ_p ε_{F,p}`; Lemma 6.2 counts the `ξ`.) This is not proved here: Hecke characters of
imaginary quadratic fields and theta series of Hecke characters are not in the library. -/
def RibetHeckeCount : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ), IsEvenChar χ →
    ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) → ∀ (M : ℕ+) (hM : (M : ℕ) ∣ N),
      (Nat.card {g : Newform M 2 // Induces g hM χ ∧ HasCMBy g D} : ℤ) ≤
          classNum D * idealSum N D χ M ∧
        (4 < D → (Nat.card {g : Newform M 2 // Induces g hM χ ∧ HasCMBy g D} : ℤ) =
          classNum D * idealSum N D χ M)

theorem cmCount_eq [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) (M : {M : ℕ+ // (M : ℕ) ∣ N}) :
    cmCount N χ D M.val = Nat.card {g : Newform M.val 2 // Induces g M.2 χ ∧ HasCMBy g D} := by
  simp [cmCount, M.2]

/-- `finrank (cmSubspaceBy N χ D) = ∑_{M ∣ N} σ₀(N/M) · cmCount`, over `ℤ`. -/
theorem natCast_finrank_cmSubspaceBy [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (D : ℕ) :
    (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) =
      ∑ M : {M : ℕ+ // (M : ℕ) ∣ N}, ((N / M.val).divisors.card : ℤ) * cmCount N χ D M.val := by
  rw [finrank_cmSubspaceBy]
  push_cast
  rfl

/-- **Bound for each `D` (conditional on `RibetHeckeCount`).** -/
theorem finrank_cmSubspaceBy_le (H : RibetHeckeCount) [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : IsEvenChar χ) {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hDN : D ∣ N) :
    (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) ≤
      classNum D * ∏ p ∈ N.primeFactors, EFactor N D χ p := by
  rw [natCast_finrank_cmSubspaceBy, ← sum_card_divisors_mul_idealSum hDN χ, Finset.mul_sum]
  refine Finset.sum_le_sum fun M _ ↦ ?_
  calc ((N / M.val).divisors.card : ℤ) * cmCount N χ D M.val
      ≤ ((N / M.val).divisors.card : ℤ) * (classNum D * idealSum N D χ M.val) :=
        mul_le_mul_of_nonneg_left (by rw [cmCount_eq]; exact (H N χ hχ D hD M.val M.2).1)
          (by positivity)
    _ = classNum D * (((N / M.val).divisors.card : ℤ) * idealSum N D χ M.val) := by ring

/-- **Equality for each `D > 4` (conditional on `RibetHeckeCount`).** -/
theorem finrank_cmSubspaceBy_eq (H : RibetHeckeCount) [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : IsEvenChar χ) {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hDN : D ∣ N)
    (h4 : 4 < D) :
    (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) =
      classNum D * ∏ p ∈ N.primeFactors, EFactor N D χ p := by
  rw [natCast_finrank_cmSubspaceBy, ← sum_card_divisors_mul_idealSum hDN χ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [cmCount_eq, (H N χ hχ D hD M.val M.2).2 h4]
  ring

/-- A CM newform by `ℚ(√-D)` contributing to `S₂(N, χ)` forces `D ∣ N` (from the input). -/
theorem dvd_of_mem_cmIndexBy (H : RibetHeckeCount) [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : IsEvenChar χ) {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {x : LRIndex N 2}
    (hx : x ∈ cmIndexBy N χ D) : D ∣ N := by
  classical
  have hM : ((x.1.val.1 : ℕ+) : ℕ) ∣ N := dvd_of_mul_left_dvd x.1.property
  have : Nonempty {g : Newform x.1.val.1 2 // Induces g hM χ ∧ HasCMBy g D} := ⟨⟨x.2, hx⟩⟩
  have hpos : 0 < Nat.card {g : Newform x.1.val.1 2 // Induces g hM χ ∧ HasCMBy g D} :=
    Nat.card_pos
  have hle := (H N χ hχ D hD x.1.val.1 hM).1
  have hne : idealSum N D χ x.1.val.1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hle
    have : (0 : ℤ) < Nat.card {g : Newform x.1.val.1 2 // Induces g hM χ ∧ HasCMBy g D} := by
      exact_mod_cast hpos
    linarith
  obtain ⟨f, -, hf⟩ : ∃ f ∈ tuples N D, D * idealNorm N D f = x.1.val.1 := by
    by_contra hcon
    push Not at hcon
    exact hne (Finset.sum_eq_zero fun f hf ↦ by simp [hcon f hf])
  exact (Dvd.intro _ hf).trans hM

/-- Forms with CM by `ℚ(√-D)`, `D ∤ N`, do not contribute (conditional on the input). -/
theorem finrank_cmSubspaceBy_eq_zero (H : RibetHeckeCount) [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : IsEvenChar χ) {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hDN : ¬ D ∣ N) :
    Module.finrank ℂ (cmSubspaceBy N χ D) = 0 := by
  rw [cmSubspaceBy, finrank_span_lrForm_image, Nat.card_eq_zero]
  left
  exact ⟨fun x ↦ hDN (dvd_of_mem_cmIndexBy H hχ hD x.2)⟩

/-- Every CM index lies in the index set of some `D ∈ discSet N`. -/
theorem card_cmIndex_le (H : RibetHeckeCount) [NeZero N] {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : IsEvenChar χ) :
    Nat.card (cmIndex N χ) ≤ ∑ D ∈ discSet N, Nat.card (cmIndexBy N χ D) := by
  classical
  have : Fintype (LRIndex N 2) := Fintype.ofFinite _
  simp only [Nat.card_eq_card_toFinset]
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro x hx
  rw [Set.mem_toFinset] at hx
  obtain ⟨hind, D, hD, hcm⟩ := hx
  rw [Finset.mem_biUnion]
  exact ⟨D, mem_discSet.mpr ⟨⟨dvd_of_mem_cmIndexBy H hχ hD ⟨hind, hcm⟩, NeZero.ne N⟩, hD⟩,
    Set.mem_toFinset.mpr ⟨hind, hcm⟩⟩

/-- **Stage endpoint: Proposition 6.3 on the actual space `S₂(N, χ)`, conditional on the named
input `RibetHeckeCount`.** For every `N ≥ 1` and every even character `χ` modulo `N`:
1. the CM subspace `cmSubspace N χ` (span of all `V_d g` with `g` a CM newform of level
   `M`, `d M ∣ N`, nebentypus inducing `χ`) is a subspace of `S₂(N, χ)`;
2. `dim S₂(N, χ)^CM ≤ B(χ)`;
3. for every fundamental discriminant `-D` with `D ∣ N` and `D > 4`, the contribution of the
   forms with CM by `ℚ(√-D)` has dimension exactly `h(-D) ∏_{p ∣ N} E_p(D, χ)`. -/
theorem result (H : RibetHeckeCount) (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (hχ : IsEvenChar χ) :
    cmSubspace N χ ≤ actualSpace N χ ∧
    (Module.finrank ℂ (cmSubspace N χ) : ℤ) ≤ B N χ ∧
    ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) → D ∣ N → 4 < D →
      (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) =
        classNum D * ∏ p ∈ N.primeFactors, EFactor N D χ p := by
  refine ⟨cmSubspace_le_actualSpace χ, ?_, fun D hD hDN h4 ↦ finrank_cmSubspaceBy_eq H hχ hD hDN h4⟩
  rw [finrank_cmSubspace, B]
  calc (Nat.card (cmIndex N χ) : ℤ) ≤ ∑ D ∈ discSet N, (Nat.card (cmIndexBy N χ D) : ℤ) := by
        exact_mod_cast card_cmIndex_le H hχ
    _ = ∑ D ∈ discSet N, (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) :=
        Finset.sum_congr rfl fun D _ ↦ by rw [cmSubspaceBy, finrank_span_lrForm_image]
    _ ≤ _ := Finset.sum_le_sum fun D hD ↦
        finrank_cmSubspaceBy_le H hχ (mem_discSet.mp hD).2 (mem_discSet.mp hD).1.1

/-! ## 5. Sanity values of the local factors (kernel-checked)

For `s = 0`: the trivial ideal has `e_p = 1`; `p` inert, `𝔣_p = p`: `e_p = (p²-1)/(p-1) - 1 = p`;
`p` split, `𝔣_p = 𝔭`: `e_p = φ(p)/φ(p) - 1 = 0`; `p` ramified, `𝔣_p = 𝔭`: `e_p = (p-1)/φ(p) - 1 = 0`.
A primitive conductor `s = 1` kills the trivial ideal. -/

example : eLocal 5 .split 0 (0, 0) = 1 := by decide
example : eLocal 5 .inert 0 (1, 0) = 5 := by decide
example : eLocal 7 .split 0 (1, 0) = 0 := by decide
example : eLocal 3 .ram 0 (1, 0) = 0 := by decide
example : eLocal 5 .split 1 (0, 0) = 0 := by decide
example : eLocal 5 .split 1 (1, 0) = 1 := by decide

end

end Paper60.CMBridgeWork.DimensionBridge
