# §8 inventory: full automorphism groups of the small-level curves (2026-12-12)

**15 December update.** All eight explicit X₁ cases and the full orders in 16 of the 42 rows are now proved analytically. See the [current inventory](2026-12-15-costs.md) and [status](../STATUS.md). The lists below are historical.

Base: Codex's last commit 3ad0551 (branch codex/paper60-arithmetic-oldforms). Proved endpoints found by grep
(`table1_row*_full_aut`, `card_aut_le`, `result_for_level`). STATUS.md mentions only levels 13, 16, 18 and 63; the
Table 1 rows below are not on it.

## X₁(N) (§8, list b)

| N | genus | #Aut | Lean |
|---|---|---|---|
| 13 | 2 | 12 | `X13ModelWork.Classification.result_for_level` |
| 16 | 2 | 8 | `OpenAILevel16Work.Classification.result_for_level` |
| 18 | 2 | 12 | `X18ModelWork.Classification.result_for_level` |
| 20 | 3 | 16 | `X20ModelWork.Classification.result_for_level` (model: Codex; bound: Claude, 2026-12-12 — Kummer model w⁴ = 8s³ − 8s² + 1, the four hyperflexes characterised by ℓ(4Q) ≥ 3, orbit–stabilizer ≤ 4·4) |
| 21, 22, 24, 30 | 5, 6, 5, 9 | — | open (the paper uses canonical models over finite fields) |

## Table 1 (42 rows; zero-based), genus from Sage `GammaH(N, …).genus()`

Proved "genus ∧ #Aut = M ∧ all modular": rows 0 (21, also `X21HyperellipticWork/` with the paper's octic),
1, 2 (24), 13 (36), 24 (48), 25 (49, Klein quartic, Hurwitz), 26 (50, Bring's curve), 31 (64, Hurwitz),
35 (72). Rows 14 (37) and 30 (63) are exceptional: `ExceptionalPositiveWork`, Proposition 9.1.

Open: 3–12, 15–23, 27–29, 32–34, 36–41. Hurwitz with Lagrange (|Aut| = kM ≤ 84(g−1), k ≥ 2, excluding orders
> 24(g−1) that are not triangle-group orders) decides none of them by orders alone; the near-Hurwitz rows are
36 (75: only k = 2, signature (2,3,10)), 39 (128: only k = 3, (2,3,8)), 40 (144: only k = 2, (2,3,8)),
41 (192: k = 2 or 5). Proved 2026-12-12 (Claude, `NearHurwitzWork/`): rows 36 (75, g 17, #Aut 240), 40 (144, g 25, 576) and 41 (192, g 41, 384), all modular — a sharpened gap lemma (`Gap.three_of_branch`: for n > 6(2g−2) the quotient is a triangle orbifold, the branch indices listed by `GapChecks`) and a modular automorphism with a fixed point of order 12 (row 40: τ ↦ τ + 1/12 fixing ∞) or 6 (rows 36, 41: an elliptic normalizer element). Row 39 (128): proved as well (`Row39Full.table1_row39_genus_full_aut`, Claude Fable 5.2): genus 17, #Aut = 256, all modular. If #Aut = 768, the point fixed by the order-4 elliptic modular element y has ramification index 8 = e(∞), so it lies in the Aut-orbit of ∞ (one branch point per index in (2,3,8)); then y² is Aut-conjugate to t⁴, which contradicts the centralizer sizes in the 2-group of modular automorphisms (≥ 65 elements commute with t⁴; y² has ≥ 5 distinct conjugates).

| row | N | g | M | possible k ≥ 2 |
|---|---|---|---|---|
| 3 | 25 | 4 | 10 | 2–7, 9, 12 |
| 4 | 26 | 4 | 8 | 2–9 |
| 5 | 26 | 4 | 12 | 2–6, 9, 10, 12 |
| 6 | 28 | 4 | 36 | 2, 3, 4, 7 |
| 7 | 28 | 4 | 8 | 2–9 |
| 8 | 30 | 5 | 16 | 2–6, 9, 10, 12 |
| 9 | 31 | 6 | 10 | 2–9 |
| 10 | 32 | 5 | 32 | 2, 3, 5, 6 |
| 11 | 33 | 5 | 8 | 2–9 |
| 12 | 36 | 7 | 36 | 2–6, 8, 14 |
| 15 | 40 | 7 | 8 | 2–9 |
| 16 | 40 | 9 | 64 | 2, 3, 5, 6 |
| 17 | 40 | 5 | 32 | 2, 3, 5, 6 |
| 18 | 42 | 9 | 16 | 2–9 |
| 19 | 44 | 8 | 8 | 2–9 |
| 20 | 45 | 5 | 48 | 2, 3, 4, 7 |
| 21, 22 | 48 | 7 | 32 | 2, 3, 4, 9 |
| 23 | 48 | 13 | 64 | 2, 3, 4, 9 |
| 27 | 54 | 10 | 108 | 2, 3, 4, 7 |
| 28 | 56 | 9 | 32 | 2–6, 9, 10, 12 |
| 29 | 60 | 15 | 16 | 2–9 |
| 32 | 69 | 13 | 8 | 2–9 |
| 33 | 72 | 13 | 48 | 2–6, 9, 10, 12 |
| 34 | 72 | 25 | 96 | 2–6, 9, 10, 12 |
| 36 | 75 | 17 | 240 | 2 |
| 37 | 96 | 17 | 128 | 2, 3, 5, 6 |
| 38 | 120 | 33 | 64 | 2–9 |
| 39 | 128 | 17 | 256 | 3 |
| 40 | 144 | 25 | 576 | 2 |
| 41 | 192 | 41 | 384 | 2, 5 |

## The 37 curves X₀(N) of §8 list a)

Not formalized: the paper cites Ogg, Kenku–Momose, Elkies and Harrison. The existence direction at 37, 63, 108
is proved (`ExceptionalPositiveWork/Five.lean`, Proposition 9.1).

## Update (2026-12-12, afternoon): rows with only triangle cases left

Rows 6, 10, 16, 17, 20, 27, 37 have every candidate order kM > 12(g−1), but the fixed-point method cannot finish
them: the modular group acts with signature (0;2,2,2,3) (rows 6, 20, 27; normalizers Γ₀(7)⁺, Γ₀(5)⁺, Γ₀(6)⁺) or
(0;2,2,2,4) (rows 10, 16, 17, 37; Γ₀(8)⁺, Γ₀(10)⁺, Γ₀(6)⁺), so every stabilizer order (≤ 3, resp. ≤ 4) divides an
index of every candidate triangle signature. Proved instead (`NearHurwitzWork/Level{28,32,40a,40b,45,54,96}.lean`):
genus, modular count, and #Aut in an explicit finite set:

| row | N | g | M | #Aut ∈ |
|---|---|---|---|---|
| 6 | 28 | 4 | 36 | {36, 72, 108, 144, 252} |
| 10 | 32 | 5 | 32 | {32, 64, 96, 160, 192} |
| 16 | 40 | 9 | 64 | {64, 128, 192, 320, 384} |
| 17 | 40 | 5 | 32 | {32, 64, 96, 160, 192} |
| 20 | 45 | 5 | 48 | {48, 96, 144, 192, 336} |
| 27 | 54 | 10 | 108 | {108, 216, 324, 432, 756} |
| 37 | 96 | 17 | 128 | {128, 256, 384, 640, 768} |

Finishing them needs either group theory of the possible overgroups (e.g. no group of order 252 acting with
signature (2,3,7) in genus 4) or the paper's inputs (finite-field computations, or Lemma 8.2 with the Jacobian
decomposition, marked a) in the paper's table for rows 16 and 37).
