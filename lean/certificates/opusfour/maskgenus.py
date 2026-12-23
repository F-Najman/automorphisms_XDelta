"""Generate Paper60/OpusFour/Table{1,2}Mask.lean: genus, degree, ramification degree and candidate
orders for rows of Tables 1 and 2 whose covers of X₀(N) have elliptic points or ramified cusps.

Run from lean/ with `python3 -B certificates/opusfour/maskgenus.py`. For each row, the subgroup
`Δ = (entries i).subgroup` is identified with the residue mask `maskSub m` of
`Paper60.IndependentWork.GenusEnumeration` (generators lie in the mask, and the cardinalities
agree by the published diamond index). The genus then comes from `twelve_mul_genus_maskSub`, the
genus of X₀(N) from `X0Batch.genus_of_checks`, the ramification degree from Riemann–Hurwitz, and
the candidate orders from `Tgap.card_aut_mem_candidates`. The numbers below are recomputed here and
every one of them is checked again by the Lean kernel.
"""
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
exec(Path(__file__).with_name("tgap.py").read_text().split("X0 = [")[0])  # candidates(g, m)

# (table, zero-based row, level, generators, diamond index, modular count)
ROWS = [
    (1, 3, 25, [7], 5, 10),
    (1, 5, 26, [21], 3, 12),
    (1, 9, 31, [26], 5, 10),
    (1, 12, 36, [17, 19], 3, 36),
    (1, 14, 37, [8], 3, 6),
    (1, 30, 63, [59, 37], 2, 48),
    (2, 7, 100, [19], 4, 240),
    (2, 10, 125, [24], 10, 500),
    (2, 11, 147, [8], 3, 336),
    (2, 12, 147, [20], 6, 672),
    (2, 22, 196, [27], 6, 672),
    (2, 23, 200, [9], 4, 240),
    (2, 25, 200, [11], 4, 240),
    (2, 27, 200, [39], 8, 480),
]
EXPECTED = {(1, 3): 4, (1, 5): 4, (1, 9): 6, (1, 12): 7, (1, 14): 4, (1, 30): 9, (2, 7): 31, (2, 10): 76, (2, 11): 33,
            (2, 12): 65, (2, 22): 109, (2, 23): 85, (2, 25): 85, (2, 27): 169}
WORDS = {2: "two", 3: "three", 4: "four", 5: "five", 6: "six", 8: "eight", 10: "ten", 12: "twelve"}


def phi(n):
    return sum(1 for k in range(n) if gcd(k, n) == 1)


def psi(N):
    r = N
    for p in range(2, N + 1):
        if N % p == 0 and all(p % q for q in range(2, p)):
            r = r * (p + 1) // p
    return r


def data(N, gens):
    S = {1 % N, N - 1}
    while True:
        T = S | {a * b % N for a in S for b in S} | {a * g % N for a in S for g in gens}
        if T == S:
            break
        S = T
    S = sorted(S)
    m = sum(1 << n for n in S)
    s = len(S)
    e2 = sum(1 for n in S if (n * n + 1) % N == 0)
    e3 = sum(1 for n in S if (n * n - n + 1) % N == 0)
    divs = [g for g in range(1, N + 1) if N % g == 0]

    def ker(g):
        return sum(1 for n in S if n % (N // g) == 1 % (N // g) and n % g == 1 % g)

    cusps = sum(phi(N // g) * phi(g) // (s // ker(g)) for g in divs)
    idx = phi(N) // s
    lhs = 12 + psi(N) * idx - 3 * e2 * idx - 4 * e3 * idx - 6 * cusps
    assert lhs % 12 == 0
    g = lhs // 12
    # the base X₀(N)
    E2 = sum(1 for x in range(N) if (x * x + 1) % N == 0)
    E3 = sum(1 for x in range(N) if (x * x - x + 1) % N == 0)
    C = sum(phi(gcd(d, N // d)) for d in divs)
    g0 = (12 + psi(N) - 3 * E2 - 4 * E3 - 6 * C) // 12
    assert 12 * g0 + 3 * E2 + 4 * E3 + 6 * C == 12 + psi(N)
    R = 2 * g - 2 - idx * (2 * g0 - 2)
    return dict(S=S, m=m, s=s, e2=e2, e3=e3, cusps=cusps, idx=idx, g=g, psi=psi(N), phi=phi(N),
                E2=E2, E3=E3, C=C, g0=g0, R=R)


def row_block(T, I, N, gens, dIndex, mod):
    D = data(N, gens)
    assert D["idx"] == dIndex and D["g"] == EXPECTED[(T, I)], (T, I, D)
    lst = candidates(D["g"], mod)
    nsup = 3 if T == 1 else 2  # number of `⊔` in `delta`
    sups = "sup_le (" * (nsup - 1) + "sup_le ?_ ?_" + ") ?_" * (nsup - 1)
    modthm = (f"Paper60.table1_modularAutomorphisms ({I} : Fin 42)" if T == 1
              else f"table2_modularAutomorphisms ({I} : Fin 28)")
    full = len(lst) == 1
    out = f"""
/-! ### Table {T}, row {I}: `Δ = ⟨−1, {', '.join(map(str, gens))}⟩ ≤ (ℤ/{N})ˣ`

`Δ` has {D['s']} elements and index {D['idx']}. `Γ_Δ({N})` has {D['e2'] * D['idx']} elliptic points of order two,
{D['e3'] * D['idx']} of order three and {D['cusps']} cusps, so `X_Δ({N})` has genus {D['g']}. `X₀({N})` has genus
{D['g0']}, and the forgetful map has degree {WORDS[D['idx']]} and ramification degree
`2 · {D['g']} − 2 − {D['idx']} (2 · {D['g0']} − 2) = {D['R']}`. With {mod} modular automorphisms the possible orders are
{', '.join(map(str, lst))}.{' This is the full order.' if full else ''} -/

namespace T{T}Row{I}

/-- The subgroup of Table {T}, row {I}. -/
abbrev Da : Subgroup (ZMod {N})ˣ := (NormalizerLean.Table{T}.entries {I}).subgroup

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta {N} Da

theorem Da_index : Da.index = {D['idx']} := (NormalizerLean.Table{T}.indices {I}).1

/-- `Δ` as a residue mask: bit `n` is set exactly for `n ∈ {{{', '.join(map(str, D['S']))}}}`. -/
def m : ℕ := {D['m']}

theorem valid : validB {N} m = true := by decide +kernel

theorem Da_eq : Da = maskSub m valid := by
  apply Subgroup.eq_of_le_of_card_ge
  · refine {sups} <;>
      exact Subgroup.zpowers_le.mpr (mem_maskSub.mpr (by decide +kernel))
  · have h := Da.card_mul_index
    rw [Da_index, card_units, show Nat.totient {N} = {D['phi']} by decide +kernel] at h
    rw [card_maskSub, show sizeB {N} m = {D['s']} by decide +kernel]
    omega

theorem neg_one_mem_Da : (-1 : (ZMod {N})ˣ) ∈ Da := by
  rw [Da_eq]
  exact neg_one_mem_maskSub valid

/-- **`X_Δ({N})` has genus {D['g']}.** -/
theorem genus_H : Analytic.genus H = {D['g']} := by
  have h := twelve_mul_genus_maskSub (N := {N}) m valid
  rw [← Da_eq, show sizeB {N} m = {D['s']} by decide +kernel] at h
  rw [show e2B {N} m = {D['e2']} by decide +kernel, show e3B {N} m = {D['e3']} by decide +kernel,
    show cuspB {N} m {D['s']} = {D['cusps']} by decide +kernel, show psiB {N} = {D['psi']} by decide +kernel,
    show Nat.totient {N} = {D['phi']} by decide +kernel] at h
  show Analytic.genus (gammaDelta {N} Da) = _
  generalize Analytic.genus (gammaDelta {N} Da) = x at h ⊢
  omega

theorem gamma0_index : (Gamma0 {N}).index = {D['psi']} :=
  (index_Gamma0_eq_psiB {N}).trans (by decide +kernel)

/-- **`X₀({N})` has genus {D['g0']}.** -/
theorem base_genus : Analytic.genus (gammaDelta {N} ⊤) = {D['g0']} := by
  apply Paper60.X0Batch.genus_of_checks {N} {D['g0']} {D['psi']} {D['E2']} {D['E3']} {D['C']} gamma0_index
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · decide +kernel
  · decide

theorem Da_le_top : Da ≤ ⊤ := le_top

/-- **The forgetful map `X_Δ({N}) → X₀({N})` has degree {WORDS[D['idx']]} and ramification degree {D['R']}.** -/
theorem cover : degree (forget Da_le_top) = {D['idx']} ∧
    ramificationDegree (forget Da_le_top) = {D['R']} := by
  let := isFiniteRelIndex Da_le_top
  have hr : (projectiveGroup (gammaDelta {N} Da)).relIndex
      (projectiveGroup (gammaDelta {N} ⊤)) = {D['idx']} := by
    have hm := Subgroup.relIndex_mul_relIndex (projectiveGroup (gammaDelta {N} Da))
      (projectiveGroup (gammaDelta {N} ⊤)) psl2zToPSL2R.range
      (projectiveGroup_mono Da_le_top)
      (gammaDelta {N} ⊤).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    rw [SectionEight.DiamondCovers.projective_index {N} ⊤ (Subgroup.mem_top _),
      SectionEight.DiamondCovers.projective_index {N} Da neg_one_mem_Da, Da_index,
      Subgroup.index_top, one_mul] at hm
    exact Nat.eq_of_mul_eq_mul_right Subgroup.index_pos hm
  have hdeg : degree (forget Da_le_top) = {D['idx']} := by
    rw [show ⇑(forget Da_le_top) =
      Subgroup.compactifiedQuotientMap (projectiveGroup_mono Da_le_top) from rfl,
      Subgroup.degree_compactifiedQuotientMap]
    exact hr
  refine ⟨hdeg, ?_⟩
  have hRH := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
    (projectiveGroup_mono Da_le_top) (gammaDelta {N} ⊤).isCofinite_map_sl2zToPSL2R
  change 2 * (Analytic.genus (gammaDelta {N} Da) : ℤ) - 2 =
    ((projectiveGroup (gammaDelta {N} Da)).relIndex
      (projectiveGroup (gammaDelta {N} ⊤)) : ℤ) *
      (2 * (Analytic.genus (gammaDelta {N} ⊤) : ℤ) - 2) +
        ramificationDegree (forget Da_le_top) at hRH
  rw [hr, genus_H, base_genus] at hRH
  omega

set_option maxHeartbeats 2000000 in
/-- **Table {T}, row {I}: `#Aut ∈ {lst}`.** -/
theorem candidates : Nat.card (Aut H) ∈ ({lst} : List ℕ) := by
  have hm : Nat.card {{u : Aut H // IsModular u}} = {mod} := by
    have h := {modthm}
    exact h
  have h := Tgap.card_aut_mem_candidates H genus_H (by norm_num) hm
  rwa [show Tgap.candidates {D['g']} {mod} = {lst} by decide +kernel] at h

set_option maxHeartbeats 2000000 in
/-- The candidate list is strictly shorter than the one from divisibility and Hurwitz's bound. -/
theorem strict : (Tgap.candidates {D['g']} {mod}).length < (Tgap.naive {D['g']} {mod}).length := by
  decide +kernel
"""
    if full:
        out += f"""
/-- **Table {T}, row {I}: `#Aut(X_Δ({N})) = {mod}`, and every automorphism is modular.** -/
theorem full : Nat.card (Aut H) = {mod} ∧ ∀ u : Aut H, IsModular u := by
  have hc : Nat.card (Aut H) = {mod} := by simpa using candidates
  have hm : Nat.card {{u : Aut H // IsModular u}} = {mod} := by
    have h := {modthm}
    exact h
  exact ⟨hc, all_modular_of_card_eq (hm.trans hc.symm) (by rw [hc]; norm_num)⟩
"""
    out += f"\nend T{T}Row{I}\n"
    print(f"T{T} row {I}: N={N} g={D['g']} g0={D['g0']} d={D['idx']} R={D['R']} e2={D['e2']} "
          f"e3={D['e3']} cusps={D['cusps']} candidates={lst}")
    return out, full


for T in (1, 2):
    body, axioms = "", []
    for (t, I, N, gens, dIndex, mod) in ROWS:
        if t != T:
            continue
        b, full = row_block(t, I, N, gens, dIndex, mod)
        body += b
        for name in ["Da_eq", "genus_H", "base_genus", "cover", "candidates", "strict"] + (["full"] if full else []):
            axioms.append(f"#print axioms Paper60.OpusFour.Table{T}Mask.T{T}Row{I}.{name}")
    rows = [str(I) for (t, I, *_) in ROWS if t == T]
    imports = ["Paper60.IndependentWork.GenusEnumeration.Result", "Paper60.X0Batch.Starter",
               "Paper60.SectionEight.DiamondCovers", f"NormalizerDelta.Table{T}",
               "Paper60.AutomorphismTables", "Paper60.OpusFour.Table2Degree"]
    head = "".join(f"import {i}\n" for i in imports)
    text = f"""{head}
/-! # Table {T}, rows {', '.join(rows)}: genus, degree, ramification degree and candidate orders

Generated by `certificates/opusfour/maskgenus.py`. These covers `X_Δ(N) → X₀(N)` have elliptic
points or ramified cusps. Each subgroup is identified with a residue mask of
`IndependentWork.GenusEnumeration` (`Da_eq`), whose genus formula `twelve_mul_genus_maskSub` gives
`genus_H`. The base genus (`base_genus`) and Riemann–Hurwitz give the degree and ramification
degree (`cover`), and `Tgap.card_aut_mem_candidates` the possible orders (`candidates`). These
are lists of possible orders, not full orders, except where a theorem `full` is stated. -/

namespace Paper60.OpusFour.Table{T}Mask

open Paper60.IndependentWork.GenusEnumeration Analytic CongruenceSubgroup
open TauCeti TauCeti.RiemannSurface Paper60.ClaudeWork.DescentModular
open scoped MatrixGroups
{body}
end Paper60.OpusFour.Table{T}Mask

""" + "\n".join(axioms) + "\n"
    Path(f"Paper60/OpusFour/Table{T}Mask.lean").write_text(text, encoding="utf-8")
