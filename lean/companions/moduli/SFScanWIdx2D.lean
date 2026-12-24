import SFScanDef
import SectionEightEta
import CheckScanPerDelta

/-! # SFScanWIdx2D · as `SFScanWIdx2M`, with the diamond term of the Hecke recurrence (s3)

The kill certificate is `a_{p n}(F i) + [p ∣ n] p χ(p) a_{n/p}(F i) = 0` at the pivot degrees `n`
(`χ(p) = ±1` read off the mask), so pivots divisible by inert primes are allowed.

----

Description of `SFScanWIdx2M`:

`W_χ` may be a sum of joint kernels for several fields (60/2: `ℚ(√−15)` and `ℚ(√−5)`): each basis
form `F i` comes with its own `D i ∈ discSet N` and list `Q i` of inert primes, and is killed by
`T_p` for `p ∈ Q i`; then `span F = S₂(N, χ) ≤ W_χ`. Otherwise identical to `SFScanWIdx2`.

----

Original description of `SFScanWIdx2`:

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Generic form of `SFScanW45`.

Setting (`Setup N k`): `Δ = maskSub m` of index 2 in `(ℤ/N)ˣ`, so `Δ^⊥ = {1, χ}` with `χ = −1`
off `Δ`; `g = g(X_Δ(N)) = g₁ + k` with `g₁ = g(X₀(N))` (full mask `mF`); `k` forms `F i` in
`S₂(Γ_Δ(N))` on which every diamond `⟨d⟩` acts by `χ(d)`; a pivot certificate (degrees `deg`,
integer matrix `Wm`, `Σ_l q_i(deg l) Wm_{l j} = c δ_{ij}`); a discriminant `D ∈ discSet N` whose
inert good primes `≤ 60` lie in the list `Q`, with `a_{p · deg l}(F i) = 0` and `p ∤ deg l` for
`p ∈ Q`.

Then (`Scan.genus_sum`) `dim S₂(N, χ) ≤ g − g₁ = k`, so `S₂(N, χ) = span F`; `T_p` kills it for
`p ∈ Q`, hence `W_χ = S₂(N, χ)` (`actual_le_scan`); `¬ C1` if `g ≤ 2k + 1` (`not_C1`); and
`S_ℓ − 2 SW_ℓ ≤ S_ℓ(X₀(N))` at every good `ℓ` (`b_bound`). `scan_fails_of_X0`: if moreover
`S_ℓ(X₀(N)) ≤ (ℓ+1)²` at every good `ℓ ≤ 37` and the curve is printed, the scan of `xdelta.m` does
not report OK (bounded failure; NOT `¬ Prop41`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Paper60.SFScan.WIdx2D

open Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta Paper60.IndependentWork.GenusEnumeration
open Paper60.IndependentWork.HeckeInclusion Paper60.CMBridgeWork.DimensionBridge Paper60.RMScan
open CongruenceSubgroup TauCeti HeckeRing.GL2 Paper60.SectionSeven
open scoped Classical

noncomputable section

/-- The data of an index-two curve with full `W_χ` (see the module docstring). -/
structure Setup (N k : ℕ) [NeZero N] where
  m : ℕ
  mF : ℕ
  hv : validB N m = true
  hvF : validB N mF = true
  index : (maskSub m hv).index = 2
  allF : ∀ u : (ZMod N)ˣ, u ∈ maskSub mF hvF
  g : ℕ
  g1 : ℕ
  genus : Analytic.genus (gammaDelta N (maskSub m hv)) = g
  genusF : Analytic.genus (gammaDelta N (maskSub mF hvF)) = g1
  hk : g = g1 + k
  hC : g ≤ 2 * k + 1
  F : Fin k → Space (maskSub m hv)
  sign : ∀ (i : Fin k) (d : (ZMod N)ˣ), diamond (maskSub m hv) d (F i) =
    (((if m.testBit (d : ZMod N).val then 1 else -1 : ℤ)) : ℂ) • F i
  B : ℕ
  q : Fin k → ℕ → ℤ
  hq : ∀ i n, n < B → coeff (maskSub m hv) n (F i) = (q i n : ℂ)
  deg : Fin k → ℕ
  Wm : Fin k → Fin k → ℤ
  c : ℤ
  hc : c ≠ 0
  hdegB : ∀ l, deg l < B
  hW : ∀ i j, ∑ l, q i (deg l) * Wm l j = if i = j then c else 0
  D : Fin k → ℕ
  hD : ∀ i, D i ∈ discSet N
  Q : Fin k → List ℕ
  hQ : ∀ i, ∀ p ∈ inertPrimes N (D i), p.val ∈ Q i
  hQp : ∀ i, ∀ p ∈ Q i, p.Prime ∧ p.Coprime N
  hkill : ∀ i, ∀ p ∈ Q i, ∀ l, p * deg l < B ∧
    q i (p * deg l) + (if p ∣ deg l then
      (p : ℤ) * ((if m.testBit (p % N) then 1 else -1) * q i (deg l / p)) else 0) = 0

variable {N k : ℕ} [NeZero N] (S : Setup N k)

instance : FiniteDimensional ℂ (S1 N) := finiteDimensional_SH

namespace Setup

abbrev Δ : Subgroup (ZMod N)ˣ := maskSub S.m S.hv
abbrev ΔF : Subgroup (ZMod N)ˣ := maskSub S.mF S.hvF
abbrev h1 : Gamma1 N ≤ gammaDelta N S.Δ := gamma1_le_gammaDelta N S.Δ
abbrev h0 : gammaDelta N S.Δ ≤ Gamma0 N := gammaDelta_le_gamma0 N S.Δ

/-- The forms on `Γ₁(N)`. -/
def R (i : Fin k) : S1 N := resH S.h1 (S.F i)

end Setup

open Setup

/-! ### Characters trivial on `Δ` -/

theorem trivial_on {Δ : Subgroup (ZMod N)ˣ} {χ : deltaCharacters Δ} {u : (ZMod N)ˣ}
    (hu : u ∈ Δ) : χ.val u = 1 :=
  (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property u hu

theorem off_Δ {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) {u : (ZMod N)ˣ} (hu : u ∉ S.Δ) :
    ((χ.val u : ℂˣ) : ℂ) = -1 := by
  have hsq : ((χ.val u : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow,
      trivial_on (Subgroup.sq_mem_of_index_two S.index u), Units.val_one]
  have hne : ((χ.val u : ℂˣ) : ℂ) ≠ 1 := by
    intro h1
    apply hχ
    ext e
    by_cases he : e ∈ S.Δ
    · rw [trivial_on he]; rfl
    · have hm : u⁻¹ * e ∈ S.Δ :=
        (Subgroup.mul_mem_iff_of_index_two S.index).mpr
          ⟨fun h ↦ absurd (inv_inv u ▸ S.Δ.inv_mem h) hu, fun h ↦ absurd h he⟩
      have h2 : χ.val e = χ.val u := by
        conv_lhs => rw [show e = u * (u⁻¹ * e) by group]
        rw [map_mul, trivial_on hm, mul_one]
      rw [h2, MonoidHom.one_apply, Units.val_one]
      exact h1
  have hmul : ((χ.val u : ℂˣ) : ℂ) * ((χ.val u : ℂˣ) : ℂ) = 1 := by rw [← sq]; exact hsq
  rcases mul_self_eq_one_iff.mp hmul with h | h
  · exact absurd h hne
  · exact h

theorem char_eq {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) (d : (ZMod N)ˣ) :
    ((if S.m.testBit (d : ZMod N).val then 1 else -1 : ℤ) : ℂ) = ((χ.val d : ℂˣ) : ℂ) := by
  by_cases hd : d ∈ S.Δ
  · rw [if_pos (mem_maskSub.mp hd), trivial_on hd]; simp
  · rw [if_neg (fun h ↦ hd (mem_maskSub.mpr h)), off_Δ S hχ hd]; simp

theorem R_mem {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) (i : Fin k) :
    S.R i ∈ actualSpace N χ.val :=
  (mem_cuspFormCharSpace_iff 2 _ _).mpr fun d ↦ by
    rw [diamondOpCuspHom_apply, Setup.R, ← resH_diamondH S.h1 S.h0,
      show diamondH S.h1 S.h0 d (S.F i) = diamond S.Δ d (S.F i) from rfl, S.sign, map_smul,
      char_eq S hχ d]

/-! ### Pivots -/

/-- The pivot coefficients of `Σ a_i F_i` recover `c · a`. -/
theorem recover (a : Fin k → ℂ) (j : Fin k) :
    ∑ l, coeff S.Δ (S.deg l) (∑ i, a i • S.F i) * (S.Wm l j : ℂ) = (S.c : ℂ) * a j := by
  have hc : ∀ l, coeff S.Δ (S.deg l) (∑ i, a i • S.F i) = ∑ i, a i * (S.q i (S.deg l) : ℂ) := by
    intro l
    simp only [map_sum, map_smul, smul_eq_mul, S.hq _ _ (S.hdegB l)]
  simp only [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hi : ∀ i, ∑ l, a i * (S.q i (S.deg l) : ℂ) * (S.Wm l j : ℂ) =
      a i * (if i = j then (S.c : ℂ) else 0) := by
    intro i
    have h := congrArg (Int.cast : ℤ → ℂ) (S.hW i j)
    push_cast at h
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [hi, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem eq_zero_of_pivots (a : Fin k → ℂ)
    (h : ∀ l, coeff S.Δ (S.deg l) (∑ i, a i • S.F i) = 0) : a = 0 := by
  funext j
  have e := recover S a j
  simp only [h, zero_mul, Finset.sum_const_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast S.hc)

theorem R_independent : LinearIndependent ℂ S.R := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h' : resH S.h1 (∑ i, a i • S.F i) = resH S.h1 0 := by
    rw [map_sum, map_zero]
    simp only [map_smul]
    exact ha
  have hz := resH_injective S.h1 h'
  have := eq_zero_of_pivots S a (fun l ↦ by rw [hz, map_zero])
  exact fun i ↦ congrFun this i

/-! ### Dimensions -/

theorem finrank_one : Module.finrank ℂ (actualSpace N (1 : (ZMod N)ˣ →* ℂˣ)) = S.g1 := by
  have h := genus_sum S.ΔF
  rw [S.genusF] at h
  rw [Fintype.sum_eq_single ⟨1, one_mem _⟩] at h
  · exact h.symm
  · intro χ hχ
    exfalso
    apply hχ
    apply Subtype.ext
    ext u
    rw [(CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ S.ΔF χ.val).mp χ.property u
      (S.allF u)]
    rfl

theorem finrank_le {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) :
    Module.finrank ℂ (actualSpace N χ.val) ≤ k := by
  have h := genus_sum S.Δ
  rw [S.genus] at h
  have hne : (⟨1, one_mem _⟩ : deltaCharacters S.Δ) ≠ χ :=
    fun h ↦ hχ (congrArg Subtype.val h).symm
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({⟨1, one_mem _⟩, χ} : Finset (deltaCharacters S.Δ)))
    (f := fun χ : deltaCharacters S.Δ ↦ Module.finrank ℂ (actualSpace N χ.val))
    (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hne, ← h] at hle
  simp only at hle
  rw [finrank_one S] at hle
  have := S.hk
  omega

theorem actual_eq_span {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) :
    actualSpace N χ.val = Submodule.span ℂ (Set.range S.R) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact R_mem S hχ i
  · rw [finrank_span_eq_card (R_independent S), Fintype.card_fin]
    exact finrank_le S hχ

theorem mem_span {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) {f : S1 N}
    (hf : f ∈ actualSpace N χ.val) : ∃ a : Fin k → ℂ, f = resH S.h1 (∑ i, a i • S.F i) := by
  rw [actual_eq_span S hχ] at hf
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  refine ⟨a, ?_⟩
  rw [← ha, map_sum]
  simp only [map_smul]
  rfl

/-! ### The inert Hecke operators kill each basis form -/

theorem hecke_kill_F {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) (i : Fin k) (p : ℕ)
    (hp : p ∈ S.Q i) [NeZero p] : hecke S.Δ p (S.F i) = 0 := by
  obtain ⟨hpp, hcop⟩ := S.hQp i p hp
  have hm : resH S.h1 (hecke S.Δ p (S.F i)) ∈ actualSpace N χ.val := by
    rw [show hecke S.Δ p (S.F i) = heckeH S.h1 S.h0 p (S.F i) from rfl, resH_heckeH]
    exact heckeTCuspNat_mem_cuspFormCharSpace 2 _ hpp (R_mem S hχ i)
  obtain ⟨a, ha⟩ := mem_span S hχ hm
  have he := resH_injective S.h1 ha
  have ha0 : a = 0 := by
    apply eq_zero_of_pivots S a
    intro l
    rw [← he, coeff_hecke hpp hcop, S.sign, map_smul, smul_eq_mul,
      S.hq _ _ (S.hkill i p hp l).1]
    have hk := (S.hkill i p hp l).2
    have hv : ((ZMod.unitOfCoprime p hcop : (ZMod N)ˣ) : ZMod N).val = p % N := by
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    rw [hv]
    by_cases hd : p ∣ S.deg l
    · rw [if_pos hd] at hk ⊢
      have hlt : S.deg l / p < S.B :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (S.hdegB l)
      rw [S.hq _ _ hlt]
      have hc := congrArg (Int.cast : ℤ → ℂ) hk
      push_cast at hc ⊢
      linear_combination hc
    · rw [if_neg hd] at hk ⊢
      rw [add_zero] at hk ⊢
      rw [hk]
      simp
  rw [he, ha0]
  simp

theorem R_mem_scan {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) (i : Fin k) :
    S.R i ∈ scanSpace N χ.val := by
  apply Submodule.mem_iSup_of_mem (S.D i)
  apply Submodule.mem_iSup_of_mem (S.hD i)
  refine Submodule.mem_inf.mpr ⟨R_mem S hχ i, ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro p hp
  have : NeZero p.val := ⟨p.property.1.ne_zero⟩
  change heckeTCuspNat 2 p.val (resH S.h1 (S.F i)) = 0
  rw [← resH_heckeH S.h1 S.h0, show heckeH S.h1 S.h0 p.val (S.F i) = hecke S.Δ p.val (S.F i)
    from rfl, hecke_kill_F S hχ i p.val (S.hQ i p hp), map_zero]

/-- **`W_χ = S₂(N, χ)`** for the nontrivial `χ ∈ Δ^⊥`. -/
theorem actual_le_scan {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) :
    actualSpace N χ.val ≤ scanSpace N χ.val := by
  rw [actual_eq_span S hχ, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact R_mem_scan S hχ i

/-! ### `¬ C1` -/

theorem exists_nontrivial (hk0 : 0 < k) : ∃ χ : deltaCharacters S.Δ, χ.val ≠ 1 := by
  by_contra h
  push Not at h
  have hs := genus_sum S.Δ
  rw [S.genus, Fintype.sum_eq_single ⟨1, one_mem _⟩
    (fun χ hχ ↦ absurd (Subtype.ext (h χ)) hχ)] at hs
  simp only at hs
  rw [finrank_one S] at hs
  have := S.hk
  omega

theorem finrank_scan {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) :
    k ≤ Module.finrank ℂ (scanSpace N χ.val) := by
  have h := Submodule.finrank_mono (actual_le_scan S hχ)
  have h2 : Module.finrank ℂ (actualSpace N χ.val) = k := by
    rw [actual_eq_span S hχ, finrank_span_eq_card (R_independent S), Fintype.card_fin]
  omega

/-- **`C1` fails**: `2·gW ≥ 2k ≥ g − 1`. -/
theorem not_C1 (hk0 : 0 < k) : ¬ C1 S.Δ := by
  obtain ⟨χ, hχ⟩ := exists_nontrivial S hk0
  have h2 := finrank_scan S hχ
  have hd : Module.finrank ℂ (scanSpace N χ.val) ≤ dimensionBound S.Δ :=
    Finset.single_le_sum
      (f := fun χ : deltaCharacters S.Δ ↦ Module.finrank ℂ (scanSpace N χ.val))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ χ)
  unfold C1
  rw [S.genus]
  have := S.hC
  omega

/-! ### `S_ℓ − 2 SW_ℓ ≤ S_ℓ(X₀(N))` -/

theorem trace_nonneg (χ : (ZMod N)ˣ →* ℂˣ) (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
    (W : Submodule ℂ (S1 N)) (hcm : cmSubspace N χ ≤ W)
    (hW : ∀ x ∈ W, normOp N ℓ hg x ∈ W) :
    0 ≤ (LinearMap.trace ℂ W ((normOp N ℓ hg).restrict hW)).re :=
  le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (cm_trace_le N χ ℓ hg W hcm hW)

theorem trace_congr {W W' : Submodule ℂ (S1 N)} (h : W = W') (f : Module.End ℂ (S1 N))
    (hW : ∀ x ∈ W, f x ∈ W) (hW' : ∀ x ∈ W', f x ∈ W') :
    LinearMap.trace ℂ W (f.restrict hW) = LinearMap.trace ℂ W' (f.restrict hW') := by
  subst h
  rfl

/-- `Re tr(⟨ℓ⟩⁻¹T_ℓ² | S₂(N, χ))`. -/
abbrev tr (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) : ℝ :=
  (LinearMap.trace ℂ (actualSpace N χ) ((normOp N ℓ hg).restrict
    (normOp_preserves_actual N χ ℓ hg))).re

/-- `Re tr(⟨ℓ⟩⁻¹T_ℓ² | W_χ)`. -/
abbrev trW (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) : ℝ :=
  (LinearMap.trace ℂ (scanSpace N χ) ((normOp N ℓ hg).restrict
    (normOp_preserves_scan N χ ℓ hg))).re

theorem trW_nonneg (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) :
    0 ≤ trW ℓ hg χ :=
  trace_nonneg χ ℓ hg (scanSpace N χ) (cmSubspace_le_scanSpace N χ)
    (normOp_preserves_scan N χ ℓ hg)

theorem tr_nonneg (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) :
    0 ≤ tr ℓ hg χ :=
  trace_nonneg χ ℓ hg (actualSpace N χ)
    ((cmSubspace_le_scanSpace N χ).trans (scanSpace_le_actualSpace N χ))
    (normOp_preserves_actual N χ ℓ hg)

theorem trW_eq {χ : deltaCharacters S.Δ} (hχ : χ.val ≠ 1) (ℓ : ℕ) [Fact ℓ.Prime]
    (hg : ¬ ℓ ∣ N) : trW ℓ hg χ.val = tr ℓ hg χ.val := by
  unfold trW tr
  rw [trace_congr (le_antisymm (scanSpace_le_actualSpace N χ.val) (actual_le_scan S hχ))
    (normOp N ℓ hg) (normOp_preserves_scan N χ.val ℓ hg)
    (normOp_preserves_actual N χ.val ℓ hg)]

theorem fullTrace_F (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) :
    fullTrace S.ΔF ℓ hg = tr ℓ hg 1 := by
  unfold fullTrace
  rw [Fintype.sum_eq_single ⟨1, one_mem _⟩]
  intro χ hχ
  exfalso
  apply hχ
  apply Subtype.ext
  ext u
  rw [(CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ S.ΔF χ.val).mp χ.property u
    (S.allF u)]
  rfl

/-- **`S_ℓ − 2 SW_ℓ ≤ S_ℓ(X₀(N))`** at every good prime `ℓ`. -/
theorem b_bound (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) :
    fullTrace S.Δ ℓ hg - 2 * cmTraceBound S.Δ ℓ hg ≤ fullTrace S.ΔF ℓ hg := by
  rw [fullTrace_F S]
  have e1 : fullTrace S.Δ ℓ hg = ∑ χ : deltaCharacters S.Δ, tr ℓ hg χ.val := rfl
  have e2 : cmTraceBound S.Δ ℓ hg = ∑ χ : deltaCharacters S.Δ, trW ℓ hg χ.val := rfl
  rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add_sum_compl ⟨1, one_mem _⟩]
  have hrest : ∑ χ ∈ ({⟨1, one_mem _⟩}ᶜ : Finset (deltaCharacters S.Δ)),
      (tr ℓ hg χ.val - 2 * trW ℓ hg χ.val) ≤ 0 := by
    apply Finset.sum_nonpos
    intro χ hχ
    have hne : χ.val ≠ 1 := fun h ↦ (Finset.mem_compl.mp hχ) (Finset.mem_singleton.mpr
      (Subtype.ext h))
    rw [trW_eq S hne]
    linarith [tr_nonneg ℓ hg χ.val]
  have h1 := trW_nonneg ℓ hg 1
  simp only at hrest h1 ⊢
  linarith

/-- **`S_ℓ − 2 SW_ℓ ≤ 2 S_ℓ(X₀(N)) − S_ℓ`** at every good prime `ℓ` (for `ℓ` where
`S_ℓ(X₀(N)) > (ℓ+1)²`, with the exact `S_ℓ`). -/
theorem b_bound2 (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) :
    fullTrace S.Δ ℓ hg - 2 * cmTraceBound S.Δ ℓ hg ≤
      2 * fullTrace S.ΔF ℓ hg - fullTrace S.Δ ℓ hg := by
  rw [fullTrace_F S]
  have e1 : fullTrace S.Δ ℓ hg = ∑ χ : deltaCharacters S.Δ, tr ℓ hg χ.val := rfl
  have e2 : cmTraceBound S.Δ ℓ hg = ∑ χ : deltaCharacters S.Δ, trW ℓ hg χ.val := rfl
  have s1 := Fintype.sum_eq_add_sum_compl (⟨1, one_mem _⟩ : deltaCharacters S.Δ)
    (fun χ : deltaCharacters S.Δ ↦ tr ℓ hg χ.val)
  have s2 := Fintype.sum_eq_add_sum_compl (⟨1, one_mem _⟩ : deltaCharacters S.Δ)
    (fun χ : deltaCharacters S.Δ ↦ trW ℓ hg χ.val)
  have hrest : ∑ χ ∈ ({⟨1, one_mem _⟩}ᶜ : Finset (deltaCharacters S.Δ)), trW ℓ hg χ.val =
      ∑ χ ∈ ({⟨1, one_mem _⟩}ᶜ : Finset (deltaCharacters S.Δ)), tr ℓ hg χ.val := by
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hne : χ.val ≠ 1 := fun h ↦ (Finset.mem_compl.mp hχ) (Finset.mem_singleton.mpr
      (Subtype.ext h))
    exact trW_eq S hne ℓ hg
  have h1 := trW_nonneg ℓ hg 1
  simp only at s1 s2 h1
  rw [e1, e2, s1, s2, hrest]
  linarith

/-- **The bounded failure.** For a printed index-two curve with `Setup` data (in particular
`W_χ = S₂(N, χ)` for `χ ≠ 1`, `g ≤ 2k + 1`), `S_ℓ(X₀(N)) ≤ (ℓ+1)²` at the good `ℓ ≤ 37` implies
that the scan of `xdelta.m` does not report OK (NOT `¬ Prop41`). -/
theorem scan_fails_of_X0 (hk0 : 0 < k) (hx : (N, S.m) ∈ printed)
    (hX0 : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N), ℓ ≤ 37 →
      fullTrace S.ΔF ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2) :
    ¬ ScanOK N S.Δ :=
  not_scanOK_of_failsAt hx S.hv fun ℓ _ hg hl ↦
    failsAt_of_not_C1 S.Δ ℓ hg (not_C1 S hk0) ((b_bound S ℓ hg).trans (hX0 ℓ hg hl))

end

end Paper60.SFScan.WIdx2D

#print axioms Paper60.SFScan.WIdx2D.actual_le_scan
#print axioms Paper60.SFScan.WIdx2D.not_C1
#print axioms Paper60.SFScan.WIdx2D.b_bound
#print axioms Paper60.SFScan.WIdx2D.scan_fails_of_X0
#print axioms Paper60.SFScan.WIdx2D.b_bound2
