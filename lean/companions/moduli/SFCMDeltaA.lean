import SFCMEndpoints

/-! # SFCMDeltaA: `g_cm(Δ_a) ≤ 392` at `N = 4608` (s2)

Manuscript `main.tex` at `fd7834f`, l. 533: "At $N=4608$ the two subgroups $\Delta$ of index $2$ left over by
\Cref{prop:perdelta} give curves of genus $1409$ with CM parts of dimension at most $392$ and $428$."

`Δ_a = maskSub mask4608a valid4608a = ⟨-1,1787,2303⟩` (residues `≡ ±1 mod 12`). The nontrivial character
`χ ∈ Δ_a^⊥` takes the value `1` on `Δ_a` and `-1` off it; its component at `2` is `χ_{-4}` (`localChar_two_eq`),
so its local type at `2` is `1` (`code_two_eq_one`). Among the even type selections with type `1` at `2`
the refined score is at most `212` (type `[1,3]`, the exact CM dimension of `S₂(4608, χ₁₂)`), hence
`g_cm(Δ_a) ≤ 180 + 212 = 392` (`cm_4608_a_le_392`), the bound of l. 533.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Paper60.SFCM
open Paper60.OggPort Paper60.OggPort.Scan Paper60.SectionSeven Paper60.RMSec7
open Paper60.CMBridgeWork.DimensionBridge Paper60.FullScanWork.Fac69 Paper60.FullScanWork.Check69
open Paper60.FullScanWork.Disc69 Paper60.IndependentWork.GenusEnumeration
open Paper60.CMBridgeWork.EvenCharacterTypes Paper60.CharacterHeckeWork.EpsLocalId
open CongruenceSubgroup

/-- The nontrivial character of an index-two subgroup is `-1` off the subgroup. -/
theorem val_of_index_two {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} (hi : Δ.index = 2)
    (χ : deltaCharacters Δ) (hne : χ.val ≠ 1) (u : (ZMod N)ˣ) (hu : u ∉ Δ) :
    χ.val u = -1 := by
  have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  have h2 : χ.val u * χ.val u = 1 := by
    rw [← map_mul]; exact hχ _ (Subgroup.mul_self_mem_of_index_two hi u)
  have hne1 : χ.val u ≠ 1 := by
    intro h1
    apply hne
    apply MonoidHom.ext
    intro v
    rw [MonoidHom.one_apply]
    by_cases hv : v ∈ Δ
    · exact hχ v hv
    · have hvu : v * u ∈ Δ := (Subgroup.mul_mem_iff_of_index_two hi).mpr (iff_of_false hv hu)
      have h := hχ _ hvu
      rw [map_mul, h1, mul_one] at h
      exact h
  have hc : (χ.val u : ℂ) * χ.val u = 1 := by
    have := congrArg Units.val h2
    simpa using this
  rcases mul_self_eq_one_iff.mp hc with h | h
  · exact absurd (Units.ext h) hne1
  · exact Units.ext h

theorem val_of_mem {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} (χ : deltaCharacters Δ)
    (u : (ZMod N)ˣ) (hu : u ∈ Δ) : χ.val u = 1 :=
  (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property u hu

private theorem two_pf : 2 ∈ (4608 : ℕ).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by norm_num, by norm_num⟩

private theorem fact_two : (4608 : ℕ).factorization 2 = 9 := by
  have h := FacOK.factorization (facB_sound (show facB 4608 [(2, 9), (3, 2)] = true by decide +kernel))
  exact h (2, 9) (by simp)

/-- The component at `2` of the nontrivial character of `Δ_a^⊥` is `χ_{-4}`. -/
theorem localChar_two_eq (χ : deltaCharacters (maskSub mask4608a valid4608a)) (hne : χ.val ≠ 1) :
    localChar 4608 χ.val 2 = chiM4 2 ((4608 : ℕ).factorization 2) := by
  have hi := genus_4608_a.1
  have he : 2 ≤ (4608 : ℕ).factorization 2 := by rw [fact_two]; norm_num
  apply MulChar.ext
  intro a
  set w := ((localEmb 4608 ⟨2, two_pf⟩ a : ZMod 4608)).val with hwdef
  have hw2 : ((w : ℕ) : ZMod (2 ^ (4608 : ℕ).factorization 2)) = a := localEmb_val_cast two_pf a
  have h9 := localEmb_val_dvd (D := 9) (by norm_num) (by norm_num) two_pf a
  have h90 : (9 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [h90, pow_zero, Nat.div_one] at h9
  rw [← hwdef] at h9
  have hw3 : w % 3 = 1 := by omega
  have hwlt : w < 4608 := ZMod.val_lt _
  have hcop : Nat.Coprime w 4608 := ZMod.val_coe_unit_coprime _
  have hodd : w % 2 = 1 := by
    have h2 := Nat.Coprime.coprime_dvd_right (show 2 ∣ 4608 by norm_num) hcop
    rcases Nat.mod_two_eq_zero_or_one w with h0 | h0
    · exfalso
      have : 2 ∣ Nat.gcd w 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 2)
      rw [Nat.Coprime.gcd_eq_one h2] at this
      omega
    · exact h0
  rw [chiM4_apply he a hw2]
  simp only [localChar, dif_pos two_pf, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  have hbit := mask4608a_iff w hwlt
  rw [Nat.Coprime.gcd_eq_one hcop] at hbit
  rcases (by omega : w % 4 = 1 ∨ w % 4 = 3) with h4 | h4
  · have hb : mask4608a.testBit w = true := by
      have : w % 12 = 1 := by omega
      rw [hbit]; simp [this]
    have hmem : localEmb 4608 ⟨2, two_pf⟩ a ∈ maskSub mask4608a valid4608a := by
      rw [mem_maskSub, ← hwdef]; exact hb
    rw [val_of_mem χ _ hmem, ZMod.χ₄_nat_one_mod_four h4]
    simp
  · have hb : mask4608a.testBit w = false := by
      have : w % 12 = 7 := by omega
      rw [hbit]; simp [this]
    have hmem : localEmb 4608 ⟨2, two_pf⟩ a ∉ maskSub mask4608a valid4608a := by
      rw [mem_maskSub, ← hwdef, hb]; simp
    rw [val_of_index_two hi χ hne _ hmem, ZMod.χ₄_nat_three_mod_four h4]
    simp

/-- The local type at `2` of the nontrivial character of `Δ_a^⊥` is `1` (`χ_2 = χ_{-4}`). -/
theorem code_two_eq_one (χ : deltaCharacters (maskSub mask4608a valid4608a)) (hne : χ.val ≠ 1) :
    Paper60.CMBridgeWork.EvenCharacterTypes.code 4608 χ.val 2 = 1 := by
  have he : 2 ≤ (4608 : ℕ).factorization 2 := by rw [fact_two]; norm_num
  unfold Paper60.CMBridgeWork.EvenCharacterTypes.code localCode
  rw [localChar_two_eq χ hne, if_pos rfl, chiM4_neg_one he, if_pos rfl, pow_one, chiM4_mul_self]
  haveI : NeZero (2 ^ (4608 : ℕ).factorization 2) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [cexp_one]

private def hs4608 : List (ℕ × ℕ) := [(2, 9), (3, 2)]

private theorem hfac4608 : facB 4608 hs4608 = true := by decide +kernel

private theorem ref4608_le_a :
    ∀ cs ∈ allSels hs4608, selEven hs4608 cs = true → cs.head? = some 1 →
      refScore 4608 hs4608 cs ≤ 212 := by
  decide +kernel

theorem cm_char_a_le_212 (χ : deltaCharacters (maskSub mask4608a valid4608a)) (hne : χ.val ≠ 1) :
    Module.finrank ℂ (cmSubspace 4608 χ.val) ≤ 212 := by
  have hi := genus_4608_a.1
  have hs := genus_4608_a.2.1
  have he := even_of_delta hs χ
  have h := finrank_le_refScore (N := 4608) (fs := hs4608) χ.val he (inv_eq_of_index_two hi χ)
    (by norm_num) (facB_sound hfac4608) (by decide +kernel) (by decide) (by norm_num)
    (by decide +kernel)
  obtain ⟨hm, hsel⟩ := typesOf_mem hfac4608 χ.val he
  have hhead : (typesOf hs4608 χ.val).head? = some 1 := by
    simp only [typesOf, hs4608, List.map_cons, List.head?_cons]
    rw [code_two_eq_one χ hne]
  have := ref4608_le_a _ hm hsel hhead
  omega

/-- **main.tex l. 533, `Δ_a = ⟨-1,1787,2303⟩`: `g_cm ≤ 392`** (same as the paper). -/
theorem cm_4608_a_le_392 :
    Module.finrank ℂ (cmSubspaceDelta 4608 (maskSub mask4608a valid4608a)) ≤ 392 := by
  classical
  have hi := genus_4608_a.1
  let _ : Fintype (deltaCharacters (maskSub mask4608a valid4608a)) := Fintype.ofFinite _
  refine (finrank_cmSubspaceDelta_le_sum 4608 _).trans ?_
  have hsum := sum_index_two hi (fun χ => Module.finrank ℂ (cmSubspace 4608 χ)) 180 212
    cm_trivial_4608_le_180 fun χ hne => cm_char_a_le_212 χ hne
  omega

#print axioms val_of_index_two
#print axioms localChar_two_eq
#print axioms code_two_eq_one
#print axioms cm_char_a_le_212
#print axioms cm_4608_a_le_392

end Paper60.SFCM
