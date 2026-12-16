import CheckPacketCMIndex

/-! # Count the old copies attached to imaginary quadratic self-twists

Use the primitive level, divisor and newform as a classical CM index.
This counts a copy only once, regardless of the choice of discriminant.
Only the final comparison needs the exclusion of real quadratic twists.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open scoped Classical

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters N Δ ∅ p K
local notation "Packet" => IntermediateTatePrimitivePacket
  (M := N) (H := Δ) (S := ∅) (p := p) (k := K) Set.finite_empty

/-- Cofinite vanishing at inert primes for some imaginary quadratic field. -/
def HasImaginaryTwist {L : ℕ} (g : CuspForm (Gamma1 L) 2) : Prop :=
  ∃ (d : ℤ) (_ : Int.IsFundamentalDiscr d), d < 0 ∧
    ∃ B : Finset ℕ, ∀ q : ℕ, q.Prime → q.Coprime L → q ∉ B →
      kroneckerSym d (q : ℤ) = -1 → qCoeff g q = 0

/-- Only primitive forms compatible with Δ at divisors of N enter this test. -/
def ExcludeRealTwists : Prop :=
  ∀ (L : ℕ) [NeZero L] (hL : L ∣ N) (ε : DirichletCharacter ℂ L)
    (g : CuspForm (Gamma1 L) 2), CuspForm.IsPrimitiveForm ε g →
    (∀ u ∈ Δ, DirichletCharacter.changeLevel hL ε (u : ZMod N) = 1) →
    ∀ d : ℤ, Int.IsFundamentalDiscr d → 1 < d → ∀ B : Finset ℕ,
      ∃ q : ℕ, q.Prime ∧ q.Coprime L ∧ q ∉ B ∧ kroneckerSym d (q : ℤ) = -1 ∧ qCoeff g q ≠ 0

variable {Δ}

/-- The divisor, together with the primitive system, recovers the copy. -/
private def copyDivisor {a : I} (P : Packet a) :
    Fin P.copies ≃ ↥(N / P.level).divisors :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (N / P.level).divisors)).symm

/-- The good Hecke system of a classical index. -/
def classicalIndexSystem (x : LRIndex N 2) : GoodHeckeGen N ∅ → ℂ :=
  primitivePacket N ∅ (dvd_of_mul_left_dvd x.1.property) x.2.dirichletLift x.2.toCuspForm

private theorem index_of_copy {a : I} (P : Packet a) (i : Fin P.copies) :
    ∃ v : compatibleIndices Δ,
      classicalIndexSystem v.val = primitivePacket N ∅ P.level_dvd P.nebentypus P.form ∧
      (v.val.1.val.2 : ℕ) = (copyDivisor P i).val ∧
      (HasImaginaryTwist P.form ↔ v.val ∈ compatibleCMIndices Δ) := by
  obtain ⟨F, hF, hε⟩ := exists_tauceti_newform_eq_of_flt_isPrimitiveForm P.isPrimitive
  let t := copyDivisor P i
  have ht := Nat.mem_divisors.mp t.property
  have htpos : 0 < t.val := Nat.pos_of_dvd_of_pos ht.1 (Nat.pos_of_ne_zero ht.2)
  have htN : t.val * P.level ∣ N := by
    rw [mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd P.level_dvd).mp ht.1
  let v : LRIndex N 2 := ⟨⟨(⟨P.level, NeZero.pos _⟩, ⟨t.val, htpos⟩), htN⟩, F⟩
  let χ := F.χ.comp (ZMod.unitsMap P.level_dvd)
  have hχ : χ ∈ deltaCharacters Δ := by
    apply (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ).mpr
    intro u hu
    apply Units.ext
    unfold χ
    rw [← F.changeLevel_dirichletLift_toUnitHom, MulChar.coe_toUnitHom, hε]
    exact P.trivialOnSubgroup u hu
  have hv : v ∈ compatibleIndices Δ := ⟨⟨χ, hχ⟩, rfl⟩
  refine ⟨⟨v, hv⟩, ?_, rfl, ?_⟩
  · change primitivePacket N ∅ P.level_dvd F.dirichletLift F.toCuspForm = _
    rw [hε, hF]
  rw [← hF]
  constructor
  · rintro ⟨d, hd, hd₀, B, hB⟩
    have he : -(d.natAbs : ℤ) = d := by omega
    have hd' : Int.IsFundamentalDiscr (-(d.natAbs : ℤ)) := by rwa [he]
    refine ⟨⟨χ, hχ⟩, rfl, d.natAbs, hd', ?_⟩
    apply CMBridgeWork.IdealCharacters.hasCMBy_of_inert_away hd' F B
    intro q hq hqL hqB hs
    rw [he] at hs
    exact hB q hq hqL hqB hs
  · rintro ⟨_, _, D, hd, hc⟩
    have hne := hd.ne_zero
    refine ⟨-(D : ℤ), hd, by omega, ∅, fun q hq hqL _ hs => ?_⟩
    exact hc q hq (hq.coprime_iff_not_dvd.mp hqL) hs

variable (P : (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) →
  IntermediateTatePrimitivePacket (M := N) (H := Δ) (S := ∅) (p := p) (k := PadicAlgCl p)
    Set.finite_empty a)

abbrev ImaginaryTwistCopies :=
  {i : Σ a : I, Fin (P a).copies // HasImaginaryTwist (P i.1).form}

local notation "J" => (Σ a : I, Fin (P a).copies)

/-- Every packet copy has its own level-raise index. Both the system of
eigenvalues and the imaginary-twist predicate are preserved. -/
theorem exists_classicalIndex_injection (τ : K ≃+* ℂ)
    (hτ : ∀ (a : I) (j : GoodHeckeGen N ∅),
      primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form j = τ (a.val j)) :
    ∃ f : J → compatibleIndices Δ, Function.Injective f ∧
      (∀ i j, classicalIndexSystem (f i).val j = τ (i.1.val j)) ∧
      (∀ i, HasImaginaryTwist (P i.1).form ↔ (f i).val ∈ compatibleCMIndices Δ) := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun i : J => index_of_copy (P i.1) i.2)
  have he (i : J) (j : GoodHeckeGen N ∅) : classicalIndexSystem (f i).val j = τ (i.1.val j) :=
    (congrFun (hf i).1 j).trans (hτ i.1 j)
  refine ⟨f, ?_, he, fun i => (hf i).2.2⟩
  rintro ⟨a, i⟩ ⟨b, j⟩ heq
  have hab : a = b := by
    apply Subtype.ext
    funext l
    apply τ.injective
    change τ ((Sigma.mk a i : J).1.val l) = τ ((Sigma.mk b j : J).1.val l)
    rw [← he, ← he, heq]
  subst b
  have hij := (hf ⟨a, i⟩).2.1.symm.trans
    ((congrArg (fun x : compatibleIndices Δ => (x.val.1.val.2 : ℕ)) heq).trans (hf ⟨a, j⟩).2.1)
  obtain rfl : i = j := (copyDivisor (P a)).injective (Subtype.ext hij)
  rfl

theorem card_imaginaryTwistCopies_le (τ : K ≃+* ℂ)
    (hτ : ∀ (a : I) (j : GoodHeckeGen N ∅),
      primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form j = τ (a.val j)) :
    Nat.card (ImaginaryTwistCopies P) ≤ Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  obtain ⟨f, hi, _, hm⟩ := exists_classicalIndex_injection P τ hτ
  let g : ImaginaryTwistCopies P → compatibleCMIndices Δ :=
    fun i => ⟨(f i.val).val, (hm i.val).mp i.property⟩
  rw [← card_compatibleCMIndices_eq]
  apply Nat.card_le_card_of_injective g
  intro i j h
  exact Subtype.ext (hi (Subtype.ext (congrArg (fun x : compatibleCMIndices Δ => x.val) h)))

theorem imaginaryTwist_iff_classical (h : ExcludeRealTwists Δ) (a : I) :
    HasImaginaryTwist (P a).form ↔ HasQuadraticDirichletSelfTwist (P a).form := by
  constructor
  · rintro ⟨d, hd, hd₀, B, hB⟩
    have := hd.emod_four_eq_zero_or_one
    exact hasQuadraticDirichletSelfTwist_of_inert_vanishing hd (by omega) B hB
  · intro htw
    let Q := P a
    obtain ⟨d, hd, hsize, B, hvan⟩ := exists_inert_vanishing_of_dirichletSelfTwist htw
    refine ⟨d, hd, ?_, B, hvan⟩
    by_contra! hpos
    obtain ⟨q, hq, hqL, hqB, hs, hne⟩ := h Q.level Q.level_dvd _ _ Q.isPrimitive
      Q.trivialOnSubgroup d hd (by omega) B
    exact hne (hvan q hq hqL hqB hs)

theorem packetCMUpperBound_of_excludeRealTwists (h : ExcludeRealTwists Δ) :
    PacketCMUpperBound Δ := by
  intro p _ _
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)
  obtain ⟨P, hP⟩ := exists_packets_common_embedding Δ τ
  have e : ClassicalSelfTwistCopies P ≃ ImaginaryTwistCopies P :=
    Equiv.subtypeEquivRight fun i => (imaginaryTwist_iff_classical P h i.1).symm
  exact ⟨P, (Nat.card_congr e).le.trans (card_imaginaryTwistCopies_le P τ hP)⟩

#print axioms imaginaryTwist_iff_classical
#print axioms exists_classicalIndex_injection
#print axioms card_imaginaryTwistCopies_le
#print axioms packetCMUpperBound_of_excludeRealTwists

end
end Paper60.OggPort
