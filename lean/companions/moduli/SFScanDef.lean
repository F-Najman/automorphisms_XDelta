import CheckScanCriterion
import RMScanList

/-! # SFScanDef: the bounded scan of §§7–8 (`code/xdelta.m`), as a Lean predicate (s1)

Manuscript `main.tex` at `fd7834f`, l. 517 (§7): "For each Galois orbit of even characters `χ` modulo
`N` we compute `S₂(N,χ)` using modular symbols and the subspace `W_χ ⊆ S₂(N,χ)` obtained as the sum,
over the imaginary quadratic fields `F` whose discriminant divides `N`, of the joint kernels of the
Hecke operators `T_q` for the primes `q ≤ 60` with `q ∤ N` that are inert in `F`. [...] We also
compute the traces of `⟨ℓ⟩⁻¹T_ℓ²` on `S₂(N,χ)` and on `W_χ` for the primes `ℓ ≤ 37` with `ℓ ∤ N`.
[...] Summing over the orbits in `Δ^⊥`, this gives an upper bound for `g_cm(Δ)`, the exact value of
`S_ℓ` and an upper bound for `S_ℓ^cm`, so we can check the conditions a), b) and c) of
Proposition 4.1 for every `Δ` (using (4.1) for c)). We call this computation the *scan*."
and l. 574: "We compute the scan of §7 for all `13 ≤ N ≤ 200`. [...] The remaining 87 curves are".

`code/xdelta.m` (run as `xdelta.m N:=N L:=37 B:=60` by `run_scans.sh`), literally:
* `ls := [l : l in PrimesUpTo(37) | N mod l ne 0]`;
* `discs := [D : D in Divisors(N) | D ge 3 and IsFundamentalDiscriminant(-D)]`;
* `W := Σ_{D ∈ discs} ⋂ ker T_p`, `p ≤ 60`, `N mod p ne 0`, `KroneckerSymbol(-D, p) eq -1`;
* per orbit: `s_ℓ = AbsTr(Trace(T_ℓ^2)/χ(ℓ))` on `S₂(N,χ)`, `sW_ℓ` the same on `W`;
* per `Δ ∋ -1`: `g = Σ deg·dim`, `gW = Σ deg·dim W`, `S_ℓ = Σ s_ℓ`, `SW_ℓ = Σ sW_ℓ` over `Δ^⊥`;
* `C1 := 2*gW lt g - 1`; a) `C1 and S_ℓ gt (ℓ+1)^2`; b) `S_ℓ - 2*SW_ℓ gt (ℓ+1)^2`;
  c) `C2 := C1 and (7/800)*psiN*idx gt 2*(lmin+1)`, `psiN = N ∏_{p | N}(1+1/p)`, `idx = #U/#Δ`,
  `lmin` the smallest prime not dividing `N`;
* `ok := (a) at some ℓ in ls) or (b) at some ℓ in ls) or C2`.

Lean counterparts (library, `CheckScanKernels`/`CheckScanCriterion`, all on actual cusp spaces):
* `Scan.discSet N` = `{D ∣ N | -D fundamental}` (`-1`, `-2` are not fundamental, so `D ≥ 3`);
* `Scan.inertPrimes N D` = primes `q ≤ 60`, `q ∤ N`, `kroneckerSym (-D) q = -1`;
* `Scan.scanSpace N χ` = `⨆ D ∈ discSet N, actualSpace N χ ⊓ ⨅ q ∈ inertPrimes N D, ker T_q` (= `W_χ`);
* `Scan.dimensionBound Δ` = `Σ_{χ ∈ Δ^⊥} dim W_χ` (= `gW`);
* `Scan.fullTrace Δ ℓ hg` = `Σ_{χ ∈ Δ^⊥} Re tr(⟨ℓ⟩⁻¹T_ℓ² | S₂(N,χ))` (= `S_ℓ`; equal to
  `Re tr(sumSqOp ℓ | S₂(Γ_Δ(N)))` by the library's `trace_comparison`);
* `Scan.cmTraceBound Δ ℓ hg` = `Σ_{χ ∈ Δ^⊥} Re tr(⟨ℓ⟩⁻¹T_ℓ² | W_χ)` (= `SW_ℓ`).
Magma sums the absolute traces over Galois orbits; the Lean sums run over the individual characters
of `Δ^⊥` (the same numbers). The genus `g` is `Analytic.genus (gammaDelta N Δ)` (= `Σ_χ dim S₂(N,χ)`),
as in the library's own `Scan.passes`. Unlike `Scan.passes`, branch c) here is the NUMERICAL test of
`xdelta.m`, not the gonality itself.

`ScanOK N Δ` is the statement "the scan reports OK for `X_Δ(N)`". Its negation is a BOUNDED FAILURE
("the stated search finds no witness"), NOT `¬ Prop41` (no good prime at all), which is proved only for
the five exceptional curves (`RMScanExceptional.not_prop41_of_exceptional`).

Main results of this module:
* `not_condC_of_printed`: branch c) fails on all 87 printed curves;
* `cmTraceBound_nonneg`: `SW_ℓ ≥ 0` (via `classicalCMNorm ≤ cmTraceBound`);
* `failsAt_of_trace_le`: `S_ℓ ≤ (ℓ+1)²` refutes both a) and b) at `ℓ`;
* `not_scanOK_of_failsAt`, `not_scanOK_of_trace_le`: reduction of the bounded failure to the
  finitely many good primes `ℓ ≤ 37`.
-/

set_option autoImplicit false

namespace Paper60.SFScan

open Paper60.OggPort.Scan Paper60.IndependentWork.GenusEnumeration Paper60.RMScan
open CongruenceSubgroup

noncomputable section

/-- `ψ(N) = N ∏_{p ∣ N} (1 + 1/p)` (`psiN` in `xdelta.m`). -/
def psiQ (N : ℕ) : ℚ := N * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ))

theorem exists_prime_not_dvd (N : ℕ) [NeZero N] : ∃ ℓ, ℓ.Prime ∧ ¬ ℓ ∣ N := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (N + 1)
  exact ⟨p, hp2, fun h => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h; omega⟩

/-- The smallest prime not dividing `N` (`lmin` in `xdelta.m`). -/
def lmin (N : ℕ) [NeZero N] : ℕ := Nat.find (exists_prime_not_dvd N)

theorem lmin_prime (N : ℕ) [NeZero N] : (lmin N).Prime := (Nat.find_spec (exists_prime_not_dvd N)).1

theorem lmin_not_dvd (N : ℕ) [NeZero N] : ¬ lmin N ∣ N := (Nat.find_spec (exists_prime_not_dvd N)).2

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

/-- `C1 := 2*gW lt g - 1` (integers). -/
def C1 : Prop := (2 * dimensionBound Δ : ℤ) < (Analytic.genus (gammaDelta N Δ) : ℤ) - 1

/-- Branch a) at `ℓ`: `C1 and S_ℓ gt (ℓ+1)^2`. -/
def condA (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) : Prop :=
  C1 Δ ∧ ((ℓ : ℝ) + 1) ^ 2 < fullTrace Δ ℓ hg

/-- Branch b) at `ℓ`: `S_ℓ - 2*SW_ℓ gt (ℓ+1)^2`. -/
def condB (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) : Prop :=
  ((ℓ : ℝ) + 1) ^ 2 < fullTrace Δ ℓ hg - 2 * cmTraceBound Δ ℓ hg

/-- Branch c): `C2 := C1 and (7/800)*psiN*idx gt 2*(lmin+1)`. -/
def condC : Prop :=
  C1 Δ ∧ 2 * ((lmin N : ℚ) + 1) < 7 / 800 * psiQ N * (Δ.index : ℚ)

/-- **The scan of `xdelta.m` (L = 37, B = 60) reports OK for `X_Δ(N)`**: a) or b) at some prime
`ℓ ≤ 37` with `ℓ ∤ N`, or c). -/
def ScanOK (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) : Prop :=
  (∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), ℓ ≤ 37 ∧ ∃ hg : ¬ ℓ ∣ N, condA Δ ℓ hg ∨ condB Δ ℓ hg) ∨ condC Δ

/-- Neither a) nor b) holds at the good prime `ℓ`. -/
def FailsAt (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) : Prop := ¬ condA Δ ℓ hg ∧ ¬ condB Δ ℓ hg

/-! ### General facts -/

theorem psiQ_eq_index (N : ℕ) [NeZero N] : psiQ N = ((Gamma0 N).index : ℚ) := by
  have h := Gamma0_index_mul_prod_primeFactors (N := N)
  have hpos : (∏ p ∈ N.primeFactors, (p : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have h' : ((Gamma0 N).index : ℚ) * ∏ p ∈ N.primeFactors, (p : ℚ) =
      (N : ℚ) * ∏ p ∈ N.primeFactors, ((p : ℚ) + 1) := by
    have := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast at this
    exact this
  unfold psiQ
  rw [eq_div_of_mul_eq hpos h', mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp

/-- `SW_ℓ ≥ 0`: the classical CM norm is a sum of squares and is bounded by `SW_ℓ`. -/
theorem cmTraceBound_nonneg (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) :
    0 ≤ cmTraceBound Δ ℓ hg := by
  refine le_trans ?_ (cm_trace_bound Δ ℓ hg)
  unfold Paper60.OggPort.classicalCMNorm
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `S_ℓ ≤ (ℓ+1)²` refutes a) and b) at `ℓ` (b) because `SW_ℓ ≥ 0`). -/
theorem failsAt_of_trace_le (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
    (h : fullTrace Δ ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2) : FailsAt Δ ℓ hg := by
  have h0 := cmTraceBound_nonneg Δ ℓ hg
  refine ⟨fun ⟨_, ha⟩ => absurd h (not_le.mpr ha), fun hb => ?_⟩
  unfold condB at hb
  linarith

/-- Without `C1`, a) fails; b) fails if `S_ℓ - 2 SW_ℓ ≤ (ℓ+1)²`. -/
theorem failsAt_of_not_C1 (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (hc : ¬ C1 Δ)
    (h : fullTrace Δ ℓ hg - 2 * cmTraceBound Δ ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2) : FailsAt Δ ℓ hg :=
  ⟨fun ha => hc ha.1, fun hb => absurd h (not_le.mpr hb)⟩

/-- Branch c) of the scan fails on every one of the 87 printed curves. -/
theorem not_condC_of_printed {m : ℕ} (hx : (N, m) ∈ printed) (hv : validB N m = true) :
    ¬ condC (maskSub m hv) := by
  rintro ⟨-, hc⟩
  have hb := printed_no_gonality hx hv (lmin_prime N) (lmin_not_dvd N)
  have hb' : (7 : ℚ) * ((Gamma0 N).index : ℚ) * ((maskSub m hv).index : ℚ) ≤
      1600 * ((lmin N : ℚ) + 1) := by exact_mod_cast hb
  rw [psiQ_eq_index] at hc
  linarith

/-- **Reduction.** For a printed curve, if a) and b) fail at every good prime `ℓ ≤ 37`, the scan
does not report OK (bounded failure; NOT `¬ Prop41`). -/
theorem not_scanOK_of_failsAt {m : ℕ} (hx : (N, m) ∈ printed) (hv : validB N m = true)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N), ℓ ≤ 37 → FailsAt (maskSub m hv) ℓ hg) :
    ¬ ScanOK N (maskSub m hv) := by
  rintro (⟨ℓ, hp, hl, hg, hab⟩ | hc)
  · obtain ⟨ha, hb⟩ := h ℓ hg hl
    rcases hab with h1 | h1
    · exact ha h1
    · exact hb h1
  · exact not_condC_of_printed hx hv hc

/-- **Reduction to upper bounds on `S_ℓ`.** For a printed curve, `S_ℓ ≤ (ℓ+1)²` at every good prime
`ℓ ≤ 37` implies that the scan does not report OK (bounded failure; NOT `¬ Prop41`). No information
on `W_χ` or on `C1` is needed. -/
theorem not_scanOK_of_trace_le {m : ℕ} (hx : (N, m) ∈ printed) (hv : validB N m = true)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N), ℓ ≤ 37 →
      fullTrace (maskSub m hv) ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2) :
    ¬ ScanOK N (maskSub m hv) :=
  not_scanOK_of_failsAt hx hv fun ℓ _ hg hl => failsAt_of_trace_le _ ℓ hg (h ℓ hg hl)

end

#print axioms psiQ_eq_index
#print axioms cmTraceBound_nonneg
#print axioms failsAt_of_trace_le
#print axioms failsAt_of_not_C1
#print axioms not_condC_of_printed
#print axioms not_scanOK_of_failsAt
#print axioms not_scanOK_of_trace_le

end Paper60.SFScan
