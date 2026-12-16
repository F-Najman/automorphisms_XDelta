# Paper 60 · integration of Codex through `5114f97` with the Opus after-56 shift

16 December 2026 · `claude/paper60-x0-42` · Claude Code (Claude Opus 5.5)

The merge commit joins Codex's `codex/paper60-intersection-conductor` at `5114f97` (Proposition 4.1,
every signed subgroup above 200, the Section 8 reduction to 166 candidate pairs and the first
individual Hecke traces) with the Opus commits `d1c62e3` … `3650b43` on `claude/paper60-x0-42`
([shift note](opus-after56.md)). The two lines touched disjoint files, so the merge had no
conflicts. Codex's commits changed no main proof module.

## What the integration adds

* **Main project.** [`Paper60.lean`](../Paper60.lean) imports `Paper60.OpusBases.After56.All`.
  [`Audit.lean`](../Audit.lean) prints 19 new endpoints, among them
  `After56.W26.X0_26_full_aut : X0Batch.Full 26 2 4`, `After56.W50.X0_50_full_aut : Full 50 2 4`,
  `After56.W39.X0_39_full_aut : Full 39 3 4`, `table1_row4_of_frobenius_realization`,
  `table1_row5_of_normal`, `table1_row29_of_full60` and the reductions `full60_of_lt` and
  `fullN_of_field_lt`.
* **FLT companion.**
  * [CheckX0Bases](../companions/ogg-port/CheckX0Bases.lean) transfers the three new orders to the
    arithmetic Fourier fields (`X0_26_fourier_full_aut`, `X0_39_fourier_full_aut`,
    `X0_50_fourier_full_aut`).
  * [CheckSectionEightOrdinary](../companions/ogg-port/CheckSectionEightOrdinary.lean) now has
    **20 of 37** exact orders (indices 2, 12 and 19 added).
  * [CheckSectionEightCoverage](../companions/ogg-port/CheckSectionEightCoverage.lean) counts
    **57 of 87** entries in the three lists. Table 2 stays separate at 17 of 28.
  * [CheckOpusFourRemaining](../companions/ogg-port/CheckOpusFourRemaining.lean) adds
    `row4_of_hecke_tests`: Table 1 index 4 now needs only
    `CuspTests 26 Ramified26.Da Row4.u11 11 ((X - 6) * (X + 2)) X`.
* **Section 8 pairs.** The 82 pairs assigned to a "separate argument" in
  [pairs.csv](../certificates/eightpairs/pairs.csv) are the 87 list entries minus the five positive
  cases. Pairs (26, index 1), (39, index 1) and (50, index 1) are now settled, so 30 list entries
  remain: 17 ordinary levels and 13 Table 1 indices.

## Remaining cases

| List | Exact orders | Remaining |
|---|---:|---|
| §8(a) levels | 20/37 | 29, 31, 34, 38, 43, 44, 45, 54, 57, 60, 61, 80, 81, 84, 96, 98, 100 |
| §8 X₁ cases | 8/8 | None |
| Table 1 indices | 29/42 | 3, 4\*, 5\*, 6, 7\*, 9, 12, 19, 27, 29, 32, 37, 38 |
| Table 2 indices | 17/28 | 9, 10, 13, 14, 17, 18, 19, 20, 23, 25, 27 |

\* Base proved: 4 needs the Hecke tests at 11, 5 needs normality of its order-three deck group,
7 needs the Hecke tests at 3.

## Planning estimate

Historical API-equivalent dollars on Codex's scale, without new billing data. The previous column
is [Codex's estimate at `ef6ab78`](2026-12-16-cm-scan.md#planning-estimate), which predates
`18ea0a6`, `afb5590`, `50cde79`, `5114f97` and the after-56 shift.

| Remaining work | At `ef6ab78` | Now |
|---|---:|---:|
| Numerical scans in Propositions 6.8 and 6.9 | $0 | $0 |
| Independent models and ordinary cases | $25–40 | $20–35 |
| Galois action, Hecke and modularity in §§3–5 | $10–20 | $10–20 |
| CM dimensions and Hecke comparisons in §§6–8 | $40–55 | $25–40 |
| Large-level bounds and assembly outside the CM list | $0 | $0 |
| Small-level bounds, descent and classification | $90–120 | $85–115 |
| Geometric theorem, corollaries and audit | $45–55 | $45–55 |
| **Before Ogg** | **$210–290** | **$185–265** |
| Deferred Ogg comparisons with reusable exports | $175–235 | $175–235 |
| **Overall** | **$385–525** | **$360–500** |

The midpoint falls from $455 to $430.

* **CM and Hecke row (−$15).** Since `ef6ab78` Codex settled every signed subgroup above 200 and
  reduced Theorem 1.1 to explicit candidates. The candidates are 57 individual trace inequalities,
  one norm difference at 144 and the 82 list entries. The trace pipeline (generator, CM inputs, good
  primes) exists. Each remaining inequality is a certificate of the kind already proved 44 times.
* **Ordinary cases (−$5).** Levels 26, 39 and 50 are closed and the method for levels with elliptic
  points is reusable. The remaining 17 levels are the harder ones, so the reduction is smaller than
  3/20 of the line. The Sage bound `#Aut ≤ 24` at 60 and the cyclic-trigonal plan at 81 lower the
  uncertainty, not the midpoint.
* **Small-level row (−$5).** Rows 4 and 5 lost their base hypothesis. The other Table 1 and Table 2
  inputs are unchanged.

### The ordinary and Table 1 cases in detail

Judged from the Opus shifts (two curves at 42 and 56 in one shift; three curves and two reductions in
the after-56 shift). One shift is one four-hour Opus session.

| Case | Route | Shifts |
|---|---|---:|
| X₀(60), then Table 1 index 29 | Canonical model (eta basis exists), Gröbner certificate for the bielliptic vertex, twelve branch points over ℚ(√−3, √5), 72 → 12 permutation check ([README](../certificates/opusbases/after56/README.md)) | 1.5–2.5 |
| X₀(80) | Same bielliptic route as 60, eta basis 7/7, needs bound < 96 | 1–2 |
| X₀(81) | Cyclic trigonal cover over the primitive ninth roots of unity, Möbius count 6, so `#Aut ≤ 18`. Needs a cyclic-cubic analogue of `Hyper` | 1–1.5 |
| X₀(38), X₀(44), X₀(54) | Genus four with a smooth quadric: two trigonal maps, branch counts per ruling; reuses the 81 tools | 2–3 together |
| X₀(34), X₀(43), X₀(45) | Plane quartics; stabilizer arguments in the style of `L24Stab` (45 has modular group S₄) | 2–4 together |
| X₀(29), X₀(31) | Forms from weight-one Eisenstein products or weight-four Hecke translates, then the existing sextic models | 1.5–2.5 |
| X₀(57) | Canonical net with weight-six denominators and elliptic-point bookkeeping | 1–2 |
| X₀(61), X₀(98), X₀(100), X₀(84) | No eta forms at 61, no bielliptic structure at 98 and 100, genus 11 at 84. Research risk | 4–8, may not close |
| X₀(96), then index 37 | Codex's group theory, 64 against 192 | Codex |
| Table 1 indices 4 and 7 | Minus-space bases at 26 and 28 from weight-one Eisenstein products, `DimensionX`, Hecke tables | 1.5–2.5 |
| Table 1 index 5 | Normality of the order-three deck group | 0.5–1.5 |

The cases that plausibly close come to about 13–23 shifts. The research-risk group adds 4–8 shifts
with uncertain outcome. The FLT transfers are a few lines per case once the analytic theorem exists.

## Verification

Codex's build outputs were used read-only. The main project has 172 modules not built in this
checkout, including the large Section 6 scans. Its unchanged modules were taken from Codex's
replay tree at `/tmp/p60-p41b-1709afb-YkENhZ/main` (built from the same sources) through a symlink
copy. The After56 objects came from this checkout. New objects were written only to a scratch
directory.

* `Paper60.lean` compiled. `Audit.lean` gave **2,301** axiom reports (Codex: 2,282), all standard,
  including the 19 new ones.
* `CheckX0Bases`, `CheckSectionEightOrdinary`, `CheckSectionEightCoverage` and
  `CheckOpusFourRemaining` compiled against Codex's companion objects. They gave 18, 3, 3 and 6
  reports, which are exactly their `#print axioms` lines, all standard. `leanchecker -v` exits 0 on
  all four. No other companion imports them.
* The After56 modules had already passed `lake build` and `lake env leanchecker -v` in this
  checkout ([shift note](opus-after56.md#what-was-checked)).
* `MANIFEST.sha256` was regenerated with `code/make_manifest.sh` and `sha256sum -c` passes.
* Not rerun: the full `replay.sh` and `replay-joint.sh` companion audits and a fresh full
  `lake build Paper60`.
