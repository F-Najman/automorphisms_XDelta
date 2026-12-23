import SFScanX1L13
import SFScanX1L16
import SFScanX1L18
import SFScanX1L20
import SFScanX1L21
import SFScanT21i3
import SFScanX1L22
import SFScanX0L22
import SFScanX0L23
import SFScanX1L24
import SFScanT24i2a
import SFScanT24i2b
import SFScanT25i5
import SFScanT26i3
import SFScanT26i2
import SFScanX0L26
import SFScanT28i3
import SFScanT28i2
import SFScanX0L28
import SFScanX0L29
import SFScanX1L30
import SFScanT30i2
import SFScanX0L30
import SFScanT31i5
import SFScanX0L31
import SFScanT32i4
import SFScanT33i2
import SFScanX0L33
import SFScanX0L34
import SFScanX0L35
import SFScanT36i3
import SFScanT36i2
import SFScanX0L38
import SFScanX0L39
import SFScanT40i4
import SFScanT40i2a
import SFScanT40i2b
import SFScanX0L40
import SFScanT42i2
import SFScanX0L42
import SFScanT44i2
import SFScanX0L44
import SFScanX0L45
import SFScanT48i4
import SFScanT48i2a
import SFScanT48i2b
import SFScanT48i2c
import SFScanX0L48
import SFScanT49i3
import SFScanT50i2
import SFScanX0L50
import SFScanT54i3
import SFScanX0L54
import SFScanT56i2
import SFScanX0L56
import SFScanX0L60
import SFScanX0L63
import SFScanT64i2
import SFScanX0L64
import SFScanT72i2a
import SFScanX0L72
import SFScanX0L80
import SFScanX0L81
import SFScanX0L96
import SFScanX0L98

/-! # SFScanCertified: the curves among the 87 printed ones on which the bounded failure of the scan
of §§7–8 is certified (s1)

Manuscript `main.tex` at `fd7834f`, l. 574–585 ("The remaining 87 curves are the following"). For each
pair `(N, mask)` in `certifiedList` we prove `¬ ScanOK N (maskSub mask _)`: the scan of `xdelta.m`
(good primes `ℓ ≤ 37`, `W_χ` from inert `q ≤ 60`, branches a), b), c)) finds no witness. This is a
BOUNDED FAILURE, not `¬ Prop41` (no claim about primes `ℓ > 37` or other CM bounds). Each case is
`S_ℓ ≤ (ℓ+1)²` at every good `ℓ ≤ 37` (exact traces from a quadratic Eisenstein basis of
`S₂(Γ_Δ(N))`, `SFScanTrace.eisen_fullTrace`) plus `SFScanDef.not_scanOK_of_trace_le`. -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Paper60.SFScan
open Paper60.IndependentWork.GenusEnumeration Paper60.RMScan

/-- The certified pairs `(N, residue mask of Δ)`. -/
def certifiedList : List (ℕ × ℕ) :=
  [(13, 0x1002),
  (16, 0x8002),
  (18, 0x20002),
  (20, 0x80002),
  (21, 0x100002),
  (21, 0x102102),
  (22, 0x200002),
  (22, 0x2aa2aa),
  (23, 0x7ffffe),
  (24, 0x800002),
  (24, 0x820082),
  (24, 0x880022),
  (25, 0x1040082),
  (26, 0x2200022),
  (26, 0x282020a),
  (26, 0x2aa8aaa),
  (28, 0x800a002),
  (28, 0xa08020a),
  (28, 0xa8aaa2a),
  (29, 0x1ffffffe),
  (30, 0x20000002),
  (30, 0x20080802),
  (30, 0x208a2882),
  (31, 0x46000062),
  (31, 0x7ffffffe),
  (32, 0x80028002),
  (33, 0x1a2030116),
  (33, 0x1b69b65b6),
  (34, 0x2aaa8aaaa),
  (35, 0x7adcf3b5e),
  (36, 0x8000a0002),
  (36, 0x802802802),
  (38, 0x2aaaa2aaaa),
  (39, 0x6db2db4db6),
  (40, 0x8000280002),
  (40, 0x80a0280a02),
  (40, 0xa08800220a),
  (40, 0xa2a8aa2a8a),
  (42, 0x22002020022),
  (42, 0x220a28a2822),
  (44, 0x8a8020802a2),
  (44, 0xaa8aaaaa2aa),
  (45, 0x1a65b4cb6996),
  (48, 0x800002800002),
  (48, 0x802802802802),
  (48, 0x820082820082),
  (48, 0x880022880022),
  (48, 0x8a28a28a28a2),
  (49, 0x10a142850a142),
  (50, 0x20280a0280a02),
  (50, 0x28aa2a8aa2a8a),
  (54, 0x200028000a0002),
  (54, 0x228a28a28a28a2),
  (56, 0xa08020aa08020a),
  (56, 0xa8aaa2aa8aaa2a),
  (60, 0x8228a20a08a2882),
  (63, 0x6cb4db65a6db2d36),
  (64, 0x8282828282828282),
  (64, 0xaaaaaaaaaaaaaaaa),
  (72, 0x802802802802802802),
  (72, 0x8a28a28a28a28a28a2),
  (80, 0xa2a8aa2a8aa2a8aa2a8a),
  (81, 0x1b6db6db6db6db6db6db6),
  (96, 0x8a28a28a28a28a28a28a28a2),
  (98, 0x2a2aa8aaa2aa8aaa2aa8aaa2a)]

theorem certifiedList_shape : certifiedList.length = 65 ∧ certifiedList.Nodup := by
  decide +kernel

/-- `certifiedList ⊆ printed` (the 87 curves of main.tex l. 576–585). -/
theorem certified_sub_printed : ∀ x ∈ certifiedList, x ∈ printed := by
  have h : certifiedList.all (fun x => decide (x ∈ printed)) = true := by decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- **Bounded failure of the scan on the certified curves** (not `¬ Prop41`). -/
theorem scan_fails_certified : ∀ N m, (N, m) ∈ certifiedList →
    ∀ [NeZero N] (hv : validB N m = true), ¬ ScanOK N (maskSub m hv) := by
  intro N m hx _ hv
  simp only [certifiedList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Paper60.SFScan.X1L13.scan_fails
  · exact Paper60.SFScan.X1L16.scan_fails
  · exact Paper60.SFScan.X1L18.scan_fails
  · exact Paper60.SFScan.X1L20.scan_fails
  · exact Paper60.SFScan.X1L21.scan_fails
  · exact Paper60.SFScan.T21i3.scan_fails
  · exact Paper60.SFScan.X1L22.scan_fails
  · exact Paper60.SFScan.X0L22.scan_fails
  · exact Paper60.SFScan.X0L23.scan_fails
  · exact Paper60.SFScan.X1L24.scan_fails
  · exact Paper60.SFScan.T24i2a.scan_fails
  · exact Paper60.SFScan.T24i2b.scan_fails
  · exact Paper60.SFScan.T25i5.scan_fails
  · exact Paper60.SFScan.T26i3.scan_fails
  · exact Paper60.SFScan.T26i2.scan_fails
  · exact Paper60.SFScan.X0L26.scan_fails
  · exact Paper60.SFScan.T28i3.scan_fails
  · exact Paper60.SFScan.T28i2.scan_fails
  · exact Paper60.SFScan.X0L28.scan_fails
  · exact Paper60.SFScan.X0L29.scan_fails
  · exact Paper60.SFScan.X1L30.scan_fails
  · exact Paper60.SFScan.T30i2.scan_fails
  · exact Paper60.SFScan.X0L30.scan_fails
  · exact Paper60.SFScan.T31i5.scan_fails
  · exact Paper60.SFScan.X0L31.scan_fails
  · exact Paper60.SFScan.T32i4.scan_fails
  · exact Paper60.SFScan.T33i2.scan_fails
  · exact Paper60.SFScan.X0L33.scan_fails
  · exact Paper60.SFScan.X0L34.scan_fails
  · exact Paper60.SFScan.X0L35.scan_fails
  · exact Paper60.SFScan.T36i3.scan_fails
  · exact Paper60.SFScan.T36i2.scan_fails
  · exact Paper60.SFScan.X0L38.scan_fails
  · exact Paper60.SFScan.X0L39.scan_fails
  · exact Paper60.SFScan.T40i4.scan_fails
  · exact Paper60.SFScan.T40i2a.scan_fails
  · exact Paper60.SFScan.T40i2b.scan_fails
  · exact Paper60.SFScan.X0L40.scan_fails
  · exact Paper60.SFScan.T42i2.scan_fails
  · exact Paper60.SFScan.X0L42.scan_fails
  · exact Paper60.SFScan.T44i2.scan_fails
  · exact Paper60.SFScan.X0L44.scan_fails
  · exact Paper60.SFScan.X0L45.scan_fails
  · exact Paper60.SFScan.T48i4.scan_fails
  · exact Paper60.SFScan.T48i2a.scan_fails
  · exact Paper60.SFScan.T48i2b.scan_fails
  · exact Paper60.SFScan.T48i2c.scan_fails
  · exact Paper60.SFScan.X0L48.scan_fails
  · exact Paper60.SFScan.T49i3.scan_fails
  · exact Paper60.SFScan.T50i2.scan_fails
  · exact Paper60.SFScan.X0L50.scan_fails
  · exact Paper60.SFScan.T54i3.scan_fails
  · exact Paper60.SFScan.X0L54.scan_fails
  · exact Paper60.SFScan.T56i2.scan_fails
  · exact Paper60.SFScan.X0L56.scan_fails
  · exact Paper60.SFScan.X0L60.scan_fails
  · exact Paper60.SFScan.X0L63.scan_fails
  · exact Paper60.SFScan.T64i2.scan_fails
  · exact Paper60.SFScan.X0L64.scan_fails
  · exact Paper60.SFScan.T72i2a.scan_fails
  · exact Paper60.SFScan.X0L72.scan_fails
  · exact Paper60.SFScan.X0L80.scan_fails
  · exact Paper60.SFScan.X0L81.scan_fails
  · exact Paper60.SFScan.X0L96.scan_fails
  · exact Paper60.SFScan.X0L98.scan_fails

end Paper60.SFScan

#print axioms Paper60.SFScan.certified_sub_printed
#print axioms Paper60.SFScan.scan_fails_certified
