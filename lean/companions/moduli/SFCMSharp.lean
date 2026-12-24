import SFCMSixAssembly
import SFCMDeltaA

/-! # SFCMSharp: the CM bounds of main.tex l. 533, as stated (s2; import sink)

Manuscript `main.tex` at `fd7834f`, l. 533:
"The largest of these computations is the case $N=6912$ and $\Delta=(\mathbb Z/6912\mathbb Z)^\times$ in c), where
$g(X_0(6912))=1081$ and the upper bound for $g_\cm$ is $236$. At $N=4608$ the two subgroups $\Delta$ of index $2$
left over by \Cref{prop:perdelta} give curves of genus $1409$ with CM parts of dimension at most $392$ and $428$."

`g_cm(Δ) = finrank ℂ (SectionSeven.cmSubspaceDelta N Δ)`, the space in the CM branch of Prop. 4.1
(`RMScanPositive.Prop41`, `Scan.passesFull`).

* `cm_X0_6912_le_236`: `g_cm(X₀(6912)) ≤ 236`, with `g(X₀(6912)) = 1081` (`RMSec7.genus_X0_6912`);
* `cm_4608_a_le_392`: `g_cm(Δ_a) ≤ 392`, `Δ_a = maskSub mask4608a = ⟨-1,1787,2303⟩` (residues `≡ ±1 mod 12`,
  kernel of the even quadratic character of conductor 12), genus 1409;
* `cm_4608_b_le_428`: `g_cm(Δ_b) ≤ 428`, `Δ_b = maskSub mask4608b = ⟨-1,5,2303⟩` (residues `≡ 1,5,19,23 mod 24`,
  kernel of the even quadratic character of conductor 24), genus 1409.
The assignment 392 ↔ Δ_a, 428 ↔ Δ_b is the one of the scan log (`logs/xdelta/small4_N4608.log`: gens
`[1787, 2303]` cmproxy 392, gens `[5, 2303]` cmproxy 428). All three bounds are the exact CM dimensions
(Sage count of Hecke characters, s2/explore).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Paper60.SFCM
open Paper60.OggPort Paper60.OggPort.Scan Paper60.SectionSeven Paper60.RMSec7
open Paper60.CMBridgeWork.DimensionBridge Paper60.FullScanWork.Fac69 Paper60.FullScanWork.Check69
open Paper60.FullScanWork.Disc69 Paper60.IndependentWork.GenusEnumeration
open CongruenceSubgroup

private def ks6912 : List (ℕ × ℕ) := [(2, 8), (3, 3)]

private theorem kfac6912 : facB 6912 ks6912 = true := by decide +kernel

private theorem kref6912 : refScore6 6912 ks6912 (ks6912.map fun _ => 0) = 236 := by decide +kernel

/-- **main.tex l. 533: "the upper bound for $g_\cm$ is $236$"** for `X₀(6912)`, together with
`g(X₀(6912)) = 1081` and the CM condition `2 g_cm + 1 < g`. -/
theorem cm_X0_6912_le_236 :
    Module.finrank ℂ (cmSubspaceDelta 6912 ⊤) ≤ 236 ∧ Analytic.genus (Gamma0 6912) = 1081 ∧
      2 * Module.finrank ℂ (cmSubspaceDelta 6912 ⊤) + 1 < Analytic.genus (Gamma0 6912) := by
  have h := finrank_le_refScore6 (N := 6912) (fs := ks6912) 1 (MonoidHom.one_apply _)
    (MonoidHom.ext fun _ => by simp) (by norm_num) (facB_sound kfac6912) (by decide +kernel)
    (by decide) (by norm_num) (by decide +kernel) (by norm_num)
  rw [typesOf_one, kref6912] at h
  rw [finrank_cmSubspaceDelta_top, genus_X0_6912]
  omega

/-- **main.tex l. 533 at `N = 4608`**: the two index-two subgroups (genus 1409) have CM parts of
dimension at most `392` (`Δ_a = ⟨-1,1787,2303⟩`) and `428` (`Δ_b = ⟨-1,5,2303⟩`). -/
theorem cm_4608_l533 :
    (maskSub mask4608a valid4608a).index = 2 ∧
      Analytic.genus (gammaDelta 4608 (maskSub mask4608a valid4608a)) = 1409 ∧
      Module.finrank ℂ (cmSubspaceDelta 4608 (maskSub mask4608a valid4608a)) ≤ 392 ∧
    (maskSub mask4608b valid4608b).index = 2 ∧
      Analytic.genus (gammaDelta 4608 (maskSub mask4608b valid4608b)) = 1409 ∧
      Module.finrank ℂ (cmSubspaceDelta 4608 (maskSub mask4608b valid4608b)) ≤ 428 :=
  ⟨genus_4608_a.1, genus_4608_a.2.2, cm_4608_a_le_392,
    genus_4608_b.1, genus_4608_b.2.2, cm_4608_b_le_428⟩

#print axioms cm_X0_6912_le_236
#print axioms cm_4608_a_le_392
#print axioms cm_4608_b_le_428
#print axioms cm_4608_l533
#print axioms cm_4608_index_two_le_428
#print axioms mask4608a_iff
#print axioms mask4608b_iff
#print axioms generators_4608

end Paper60.SFCM
