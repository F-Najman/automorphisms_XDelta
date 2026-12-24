import SFCMEval

/-! # SFCMEndpoints: the CM figures of main.tex l. 533 (s2)

Manuscript `main.tex` at `fd7834f`, l. 533:
"The largest of these computations is the case $N=6912$ and $\Delta=(\mathbb Z/6912\mathbb Z)^\times$ in c), where
$g(X_0(6912))=1081$ and the upper bound for $g_\cm$ is $236$. At $N=4608$ the two subgroups $\Delta$ of index $2$
left over by \Cref{prop:perdelta} give curves of genus $1409$ with CM parts of dimension at most $392$ and $428$."

`g_cm(Δ) = finrank ℂ (SectionSeven.cmSubspaceDelta N Δ)`. The two subgroups are `Δ_a = maskSub mask4608a` (`= ⟨-1,1787,2303⟩`,
residues `≡ ±1 mod 12`, the kernel of the even quadratic character of conductor 12; scan log: 392) and
`Δ_b = maskSub mask4608b` (`= ⟨-1,5,2303⟩`, residues `≡ 1,5,19,23 mod 24`, conductor 24; scan log: 428), see
`SFCMBase.mask4608a_iff`, `mask4608b_iff`, `generators_4608` and `RMSec7.subgroup_4608_a/b`.

Proved here (refined count of Prop. 6.3 with the unit condition at `D = -3`, `SFCMSplit.six_dim_three`):
* `cm_X0_6912_le_243`: `g_cm(X₀(6912)) ≤ 243` (WEAKER than 236 by 7; the exact value is 236);
* `cm_4608_index_two_le_428`: `g_cm(Δ) ≤ 428` for EVERY index-two `Δ ∋ -1` modulo 4608;
* `cm_4608_b_le_428`: `g_cm(Δ_b) ≤ 428` — SAME as the paper;
* `cm_4608_a_le_428`: `g_cm(Δ_a) ≤ 428` (WEAKER than the paper's 392).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Paper60.SFCM
open Paper60.OggPort Paper60.OggPort.Scan Paper60.SectionSeven Paper60.RMSec7
open Paper60.CMBridgeWork.DimensionBridge Paper60.FullScanWork.Fac69 Paper60.FullScanWork.Check69
open Paper60.FullScanWork.Disc69 Paper60.IndependentWork.GenusEnumeration
open CongruenceSubgroup

private def gs6912 : List (ℕ × ℕ) := [(2, 8), (3, 3)]
private def gs4608 : List (ℕ × ℕ) := [(2, 9), (3, 2)]

private theorem gfac6912 : facB 6912 gs6912 = true := by decide +kernel
private theorem gfac4608 : facB 4608 gs4608 = true := by decide +kernel

private theorem ref6912 : refScore 6912 gs6912 (gs6912.map fun _ => 0) = 243 := by decide +kernel

/-- **`g_cm(X₀(6912)) ≤ 243`** (main.tex l. 533 states the scan bound 236, which is the exact value;
this is 7 more). -/
theorem cm_X0_6912_le_243 : Module.finrank ℂ (cmSubspaceDelta 6912 ⊤) ≤ 243 := by
  have h := finrank_le_refScore (N := 6912) (fs := gs6912) 1 (MonoidHom.one_apply _) (MonoidHom.ext fun _ => by simp)
    (by norm_num) (facB_sound gfac6912) (by decide +kernel) (by decide) (by norm_num)
    (by decide +kernel)
  rw [typesOf_one, ref6912] at h
  rw [finrank_cmSubspaceDelta_top]
  omega

private theorem ref4608_le :
    ∀ cs ∈ allSels gs4608, selEven gs4608 cs = true → refScore 4608 gs4608 cs ≤ 248 := by
  decide +kernel

private theorem ref4608_one : refScore 4608 gs4608 (gs4608.map fun _ => 0) = 180 := by
  decide +kernel

theorem cm_char_4608_le_248 (χ : (ZMod 4608)ˣ →* ℂˣ) (he : IsEvenChar χ) (hχ : χ⁻¹ = χ) :
    Module.finrank ℂ (cmSubspace 4608 χ) ≤ 248 := by
  have h := finrank_le_refScore (N := 4608) (fs := gs4608) χ he hχ (by norm_num)
    (facB_sound gfac4608) (by decide +kernel) (by decide) (by norm_num) (by decide +kernel)
  obtain ⟨hm, hs⟩ := typesOf_mem gfac4608 χ he
  have := ref4608_le _ hm hs
  omega

/-- `g_cm(X₀(4608)) ≤ 180` (exact value 180, scan log `ORBIT … order=1 … cmproxy=180`). -/
theorem cm_trivial_4608_le_180 : Module.finrank ℂ (cmSubspace 4608 1) ≤ 180 := by
  have h := finrank_le_refScore (N := 4608) (fs := gs4608) 1 (MonoidHom.one_apply _) (MonoidHom.ext fun _ => by simp)
    (by norm_num) (facB_sound gfac4608) (by decide +kernel) (by decide) (by norm_num)
    (by decide +kernel)
  rw [typesOf_one, ref4608_one] at h
  omega

/-- A character of `Δ^⊥` for an index-two `Δ` is real. -/
theorem inv_eq_of_index_two {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ} (hi : Δ.index = 2)
    (χ : deltaCharacters Δ) : χ.val⁻¹ = χ.val := by
  have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  apply MonoidHom.ext
  intro u
  have h2 : χ.val (u * u) = 1 := hχ _ (Subgroup.mul_self_mem_of_index_two hi u)
  rw [map_mul] at h2
  rw [MonoidHom.inv_apply]
  exact inv_eq_of_mul_eq_one_right h2

/-- **`g_cm(Δ) ≤ 428` for every index-two `Δ ∋ -1` modulo 4608.** -/
theorem cm_4608_index_two_le_428 (Δ : Subgroup (ZMod 4608)ˣ) (hs : (-1 : (ZMod 4608)ˣ) ∈ Δ)
    (hi : Δ.index = 2) : Module.finrank ℂ (cmSubspaceDelta 4608 Δ) ≤ 428 := by
  classical
  let _ : Fintype (deltaCharacters Δ) := Fintype.ofFinite _
  refine (finrank_cmSubspaceDelta_le_sum 4608 Δ).trans ?_
  have hsum : ∑ χ : deltaCharacters Δ, Module.finrank ℂ (cmSubspace 4608 χ.val) ≤ 180 + 248 := by
    refine sum_index_two hi (fun χ => Module.finrank ℂ (cmSubspace 4608 χ)) 180 248
      cm_trivial_4608_le_180 fun χ _ => ?_
    exact cm_char_4608_le_248 χ.val (even_of_delta hs χ) (inv_eq_of_index_two hi χ)
  omega

/-- **main.tex l. 533, `Δ_b = ⟨-1,5,2303⟩`: `g_cm ≤ 428`** (same as the paper). -/
theorem cm_4608_b_le_428 :
    Module.finrank ℂ (cmSubspaceDelta 4608 (maskSub mask4608b valid4608b)) ≤ 428 := by
  obtain ⟨h1, h2, _⟩ := genus_4608_b
  exact cm_4608_index_two_le_428 _ h2 h1

/-- `Δ_a = ⟨-1,1787,2303⟩`: `g_cm ≤ 428` (WEAKER than the paper's 392). -/
theorem cm_4608_a_le_428 :
    Module.finrank ℂ (cmSubspaceDelta 4608 (maskSub mask4608a valid4608a)) ≤ 428 := by
  obtain ⟨h1, h2, _⟩ := genus_4608_a
  exact cm_4608_index_two_le_428 _ h2 h1

#print axioms cm_X0_6912_le_243
#print axioms cm_trivial_4608_le_180
#print axioms cm_char_4608_le_248
#print axioms cm_4608_index_two_le_428
#print axioms cm_4608_b_le_428
#print axioms cm_4608_a_le_428

end Paper60.SFCM
