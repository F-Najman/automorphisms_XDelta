import CheckDeltaAdjusted
import RMSec7G4608Gen

/-! # SFCMBase: the CM figures of main.tex l. 533 from the existing unit correction (s2)

Manuscript `main.tex` at `fd7834f`, l. 533:
"The largest of these computations is the case $N=6912$ and $\Delta=(\mathbb Z/6912\mathbb Z)^\times$ in c), where
$g(X_0(6912))=1081$ and the upper bound for $g_\cm$ is $236$. At $N=4608$ the two subgroups $\Delta$ of index $2$
left over by \Cref{prop:perdelta} give curves of genus $1409$ with CM parts of dimension at most $392$ and $428$."

Here `g_cm(Δ) = finrank ℂ (SectionSeven.cmSubspaceDelta N Δ)`, the space used in the CM branch of Prop. 4.1
(`RMScanPositive.Prop41`, `Scan.passesFull`).

This module only uses the library's halving for `D ∈ {3,4}` (`Scan.finrank_le_unitScore`). It gives
* `cm_X0_6912_le_282`: `g_cm(X₀(6912)) ≤ 282` (WEAKER than 236);
* `cm_4608_index_two_le_468`: `g_cm(Δ) ≤ 468` for EVERY index-two `Δ ∋ -1` at 4608 (WEAKER than 392/428), hence
  (CM) `2 g_cm + 1 < 1409` for the two subgroups of l. 533;
* the residue-set description of the two subgroups (`mask4608a_iff`, `mask4608b_iff`): `Δ_a = ⟨-1,1787,2303⟩` is the
  kernel of the even quadratic character of conductor 12 (residues `≡ ±1 mod 12`), and `Δ_b = ⟨-1,5,2303⟩` is the
  kernel of the even quadratic character of conductor 24 (residues `≡ 1, 5, 19, 23 mod 24`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Paper60.SFCM
open Paper60.OggPort Paper60.OggPort.Scan Paper60.SectionSeven Paper60.RMSec7
open Paper60.CMBridgeWork.DimensionBridge Paper60.FullScanWork.Fac69 Paper60.FullScanWork.Check69
open Paper60.FullScanWork.Disc69 Paper60.IndependentWork.GenusEnumeration
open CongruenceSubgroup

/-- The CM part of `S₂(Γ_Δ(N))` has dimension at most the sum of the CM dimensions of the
`S₂(N, χ)`, `χ ∈ Δ^⊥` (public restatement of a private lemma of `SectionSeven.CM`). -/
theorem finrank_cmSubspaceDelta_le_sum (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    [Fintype (deltaCharacters Δ)] :
    Module.finrank ℂ (cmSubspaceDelta N Δ) ≤
      ∑ χ : deltaCharacters Δ, Module.finrank ℂ (cmSubspace N χ.val) := by
  let r := IndependentWork.HeckeInclusion.resH (gamma1_le_gammaDelta N Δ)
  have hinj : Function.Injective r :=
    IndependentWork.HeckeInclusion.resH_injective (gamma1_le_gammaDelta N Δ)
  have h1 : Module.finrank ℂ (cmSubspaceDelta N Δ) =
      Module.finrank ℂ ((cmSubspaceDelta N Δ).map r) :=
    ((Submodule.equivMapOfInjective r hinj (cmSubspaceDelta N Δ)).finrank_eq)
  have h2 : (cmSubspaceDelta N Δ).map r ≤ ⨆ χ : deltaCharacters Δ, cmSubspace N χ.val := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  rw [h1]
  refine (Submodule.finrank_mono h2).trans ?_
  rw [Submodule.iSup_eq_range_dfinsupp_lsum]
  exact (LinearMap.finrank_range_le _).trans
    (Module.finrank_directSum ℂ (fun χ : deltaCharacters Δ => ↥(cmSubspace N χ.val))).le

/-- Every even character has a type selection among the finitely many even selections. -/
theorem typesOf_mem {N : ℕ} [NeZero N] {fs : List (ℕ × ℕ)} (hF : facB N fs = true)
    (χ : (ZMod N)ˣ →* ℂˣ) (he : IsEvenChar χ) :
    typesOf fs χ ∈ allSels fs ∧ selEven fs (typesOf fs χ) = true := by
  have hf := facB_sound hF
  let c := Paper60.CMBridgeWork.EvenCharacterTypes.code N χ
  have hsel := (evenSel_iff hf c).mp
    (Paper60.CMBridgeWork.EvenCharacterTypes.evenSelection_code N χ he)
  have hmem := map_mem_allSels (fun pe => c pe.1) fs (by
    have := hsel.1
    unfold typesOK at this
    rw [zipWith_map_self] at this
    simpa using this)
  exact ⟨hmem, hsel.2⟩

private def fs6912 : List (ℕ × ℕ) := [(2, 8), (3, 3)]
private def fs4608 : List (ℕ × ℕ) := [(2, 9), (3, 2)]

private theorem facB6912 : facB 6912 fs6912 = true := by decide +kernel
private theorem facB4608 : facB 4608 fs4608 = true := by decide +kernel

/-- `g_cm(X₀(6912)) ≤ 282`, from the halving of the `D = 3, 4` terms of Prop. 6.3 (WEAKER than the
`236` of l. 533). -/
theorem cm_X0_6912_le_282 : Module.finrank ℂ (cmSubspaceDelta 6912 ⊤) ≤ 282 := by
  have h := finrank_le_unitScore (N := 6912) (fs := fs6912) 1 (MonoidHom.one_apply _)
    (by norm_num) (facB_sound facB6912) (by decide +kernel)
  rw [typesOf_one] at h
  have hv : unitScore 6912 fs6912 (fs6912.map fun _ => 0) = 282 := by decide +kernel
  rw [hv] at h
  rw [finrank_cmSubspaceDelta_top]
  omega

/-- For every even character modulo 4608 the halved score is at most 272, and it is 196 for the
trivial character. -/
private theorem unitScore4608_le :
    ∀ cs ∈ allSels fs4608, selEven fs4608 cs = true → unitScore 4608 fs4608 cs ≤ 272 := by
  decide +kernel

private theorem unitScore4608_one : unitScore 4608 fs4608 (fs4608.map fun _ => 0) = 196 := by
  decide +kernel

theorem cm_char_4608_le (χ : (ZMod 4608)ˣ →* ℂˣ) (he : IsEvenChar χ) :
    Module.finrank ℂ (cmSubspace 4608 χ) ≤ 272 := by
  have h := finrank_le_unitScore (N := 4608) (fs := fs4608) χ he (by norm_num)
    (facB_sound facB4608) (by decide +kernel)
  obtain ⟨hm, hs⟩ := typesOf_mem facB4608 χ he
  have := unitScore4608_le _ hm hs
  omega

theorem cm_trivial_4608_le_196 : Module.finrank ℂ (cmSubspace 4608 1) ≤ 196 := by
  have h := finrank_le_unitScore (N := 4608) (fs := fs4608) 1 (MonoidHom.one_apply _)
    (by norm_num) (facB_sound facB4608) (by decide +kernel)
  rw [typesOf_one, unitScore4608_one] at h
  omega

/-- A character trivial on a subgroup containing `-1` is even. -/
theorem even_of_delta {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (χ : deltaCharacters Δ) : IsEvenChar χ.val :=
  (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property _ hs

/-- Splitting off the trivial character of `Δ^⊥` for an index-two subgroup. -/
theorem sum_index_two {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} [Fintype (deltaCharacters Δ)]
    (hi : Δ.index = 2) (F : ((ZMod N)ˣ →* ℂˣ) → ℕ) (a b : ℕ) (h1 : F 1 ≤ a)
    (h2 : ∀ χ : deltaCharacters Δ, χ.val ≠ 1 → F χ.val ≤ b) :
    ∑ χ : deltaCharacters Δ, F χ.val ≤ a + b := by
  classical
  have hcard : Fintype.card (deltaCharacters Δ) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← hi, Subgroup.index]
    exact CommGroup.card_subgroupOrderIsoSubgroupMonoidHom ℂ Δ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : deltaCharacters Δ))]
  have hc : ((Finset.univ : Finset (deltaCharacters Δ)).erase 1).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hr : ∑ χ ∈ (Finset.univ : Finset (deltaCharacters Δ)).erase 1, F χ.val ≤ 1 * b := by
    rw [← hc]
    refine Finset.sum_le_card_nsmul _ _ _ fun χ hχ => h2 χ ?_
    intro he
    exact (Finset.mem_erase.mp hχ).1 (Subtype.ext he)
  have : F (1 : deltaCharacters Δ).val ≤ a := h1
  omega

/-- `g_cm(Δ) ≤ 468` for every index-two subgroup `Δ ∋ -1` modulo 4608 (WEAKER than the `392` and
`428` of l. 533, but enough for the CM condition at genus 1409). -/
theorem cm_4608_index_two_le_468 (Δ : Subgroup (ZMod 4608)ˣ) (hs : (-1 : (ZMod 4608)ˣ) ∈ Δ)
    (hi : Δ.index = 2) : Module.finrank ℂ (cmSubspaceDelta 4608 Δ) ≤ 468 := by
  classical
  let _ : Fintype (deltaCharacters Δ) := Fintype.ofFinite _
  refine (finrank_cmSubspaceDelta_le_sum 4608 Δ).trans ?_
  refine sum_index_two hi (fun χ => Module.finrank ℂ (cmSubspace 4608 χ)) 196 272
    cm_trivial_4608_le_196 fun χ _ => cm_char_4608_le χ.val (even_of_delta hs χ)

/-! ## The two subgroups of l. 533 as residue sets -/

private theorem maskA_all : (List.range 4608).all (fun n => mask4608a.testBit n ==
    (Nat.gcd n 4608 == 1 && (n % 12 == 1 || n % 12 == 11))) = true := by
  decide +kernel

theorem mask4608a_iff : ∀ n < 4608, mask4608a.testBit n =
    (Nat.gcd n 4608 == 1 && (n % 12 == 1 || n % 12 == 11)) := by
  intro n hn
  have h := List.all_eq_true.mp maskA_all n (List.mem_range.mpr hn)
  simpa using h

private theorem maskB_all : (List.range 4608).all (fun n => mask4608b.testBit n ==
    (Nat.gcd n 4608 == 1 && (n % 24 == 1 || n % 24 == 5 || n % 24 == 19 || n % 24 == 23))) = true := by
  decide +kernel

theorem mask4608b_iff : ∀ n < 4608, mask4608b.testBit n =
    (Nat.gcd n 4608 == 1 && (n % 24 == 1 || n % 24 == 5 || n % 24 == 19 || n % 24 == 23)) := by
  intro n hn
  have h := List.all_eq_true.mp maskB_all n (List.mem_range.mpr hn)
  simpa using h

/-- Codex's generators (`Checks/Failures.tsv`): `11, 13 ∈ Δ_a`, `5, 19 ∈ Δ_b`, and they separate the two
subgroups (`11 ∉ Δ_b`, `5 ∉ Δ_a`); the logged generators `1787, 2303 ∈ Δ_a`, `5, 2303 ∈ Δ_b`. -/
theorem generators_4608 :
    mask4608a.testBit 11 = true ∧ mask4608a.testBit 13 = true ∧
    mask4608b.testBit 5 = true ∧ mask4608b.testBit 19 = true ∧
    mask4608b.testBit 11 = false ∧ mask4608a.testBit 5 = false ∧
    mask4608a.testBit 1787 = true ∧ mask4608a.testBit 2303 = true ∧
    mask4608b.testBit 2303 = true := by
  decide +kernel

/-- (CM) for both subgroups of l. 533. -/
theorem cm_condition_4608 :
    2 * Module.finrank ℂ (cmSubspaceDelta 4608 (maskSub mask4608a valid4608a)) + 1 <
        Analytic.genus (gammaDelta 4608 (maskSub mask4608a valid4608a)) ∧
    2 * Module.finrank ℂ (cmSubspaceDelta 4608 (maskSub mask4608b valid4608b)) + 1 <
        Analytic.genus (gammaDelta 4608 (maskSub mask4608b valid4608b)) := by
  obtain ⟨ha1, ha2, ha3⟩ := genus_4608_a
  obtain ⟨hb1, hb2, hb3⟩ := genus_4608_b
  have ha := cm_4608_index_two_le_468 _ ha2 ha1
  have hb := cm_4608_index_two_le_468 _ hb2 hb1
  omega

#print axioms finrank_cmSubspaceDelta_le_sum
#print axioms cm_X0_6912_le_282
#print axioms cm_4608_index_two_le_468
#print axioms mask4608a_iff
#print axioms mask4608b_iff
#print axioms generators_4608
#print axioms cm_condition_4608

end Paper60.SFCM
