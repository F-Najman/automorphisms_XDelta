# Table 1, row 38: exploration of the base X₀(120) (2026-12-20)

Model: Claude Opus 5.5 (`claude-opus-5-5`). Sage/Magma and reading Lean; no Lean proofs, no edits
outside this directory. Goal: `hbase : ∀ a : Analytic.Aut (gammaDelta 120 ⊤), Analytic.IsModular a`
(equivalently `#Aut X₀(120) = 32`), the only open input of row 38
(`table1_row38_genus_full_aut_of_base`, `Row38.row38_of_commute`).

Notation: `G = Aut X₀(120)`, `M` the 32 modular automorphisms, `S₂ : τ ↦ τ + 1/2`,
`S₂' = w₈ S₂ w₈ = [[1,0],[60,1]]` (deck of the forgetful map `X₀(120) → X₀(60)`),
`z = (w₈ S₂)² = S₂ S₂'`, `V = ⟨S₂, S₂'⟩ = {1, S₂, S₂', z}`, `C` = the 16 cusps.

## 0. What exists in Lean

* `OpusFour.TgapBases.X0_120`: `#G ∈ [32, 64, 96, 128, 160, 192, 256, 288, 320, 384, 480, 576, 640, 768, 1344]`;
  `modular120`: 32 modular automorphisms. Nothing else bounds `G`.
* `OpusBases.G120`, `OpusBases.X120T`: `S₂` as `tAut` (order 2, fixes `∞`). Not used anywhere.
* `OpusFour.Unramified120`: genus 17, `ellipticTwo`/`ellipticThree` (exact statements not checked).
* `companions/gonality/SectionEightCoverage.lean`: 120 is in `leftLevels`, i.e. not covered by the
  good-prime tests. Nothing in `Paper60/SectionEight*`, `X0Batch`, `X0Aut`, `OpusBases` or the
  companions proves or reduces modularity of `Aut X₀(120)`.
* Reusable: `AutomorphismLiftingWork/FreeLift.modular_of_preserves_cusps_of_free` (cusp-preserving
  ⇒ modular, no elliptic points); `OpusBases/Descent96` (descent along a forgetful double cover:
  `over_eq`, `descends_of_commute`, `card_centralizer_le`); `X60/Classification.full60`;
  `O30Full.X0_30_full_aut`; `T1R27/Restrict`; `OpusFour/Mobius*`; TauCeti's Castelnuovo inequality
  (used in `SectionEight/DiamondUnique.lean`, which proves uniqueness of genus-1 involutions in genus 6).

## 1. The modular group M (grp.m → grp.log)

* `M ≅ C₂² × D₄ = SmallGroup(32, 46)` = `⟨w₃, w₅⟩ × ⟨w₈, S₂⟩`. Centre `⟨w₃, w₅, z⟩ ≅ C₂³`.
* **`S₂` is not central in `M`** (it does not commute with `w₈`; its class is `{S₂, S₂'}`), so
  `⟨S₂⟩` is not normal in `M`. The plan "S₂ central in Aut, descend to X₀(60)" of
  `explore-t1/README.md` is impossible.
* Involutions (quotient genus h, fixed points r = 36 − 4h):

  | class | h | r |
  |---|---|---|
  | w₃, w₅, z, w₃z, w₁₅z (central) | 9 | 0 |
  | w₁₅, w₅z (central) | 5 | 16 |
  | {S₂, S₂'}, {w₃w₈, w₃w₈z}, {w₃w₅w₈, ·z}, {w₃w₅S₂, ·z} | 7 | 8 |
  | {w₈, w₈z}, {w₅w₈, ·z}, {w₃S₂, ·z}, {w₅S₂, ·z} | 9 | 0 |

  The 8 elements of order 4 (squares = z) act freely; z acts freely.
* Characteristic subgroups (abstract): `⟨z⟩`, `⟨w₃, w₅, z⟩`, `⟨w₃, w₅, w₈S₂, z⟩ ≅ C₂²×C₄`, `M`.
  `Aut(M)` has order 3072; 32 automorphisms preserve the trace character (8 outer classes); they
  are transitive on the 8 genus-7 involutions and do not fix `V`.
* `X/M ≅ P¹` with signature (0; 2⁶): six branch points b₁…b₆, inertia `⟨w₁₅⟩, ⟨w₅z⟩, ⟨S₂⟩, ⟨w₃w₈⟩,
  ⟨w₃w₅w₈⟩, ⟨w₃w₅S₂⟩`, each one M-orbit of 16 points; b₃ is the image of the cusps. The outer
  classes act on (b₁…b₆) as `id, (45), (36), (36)(45), (12)(34)(56), (12)(35)(46)` and two
  `(12)·(4-cycle)`.
* Quotients: `X/⟨S₂'⟩ = X₀(60)` (forgetful), `X/⟨S₂⟩ ≅ X₀(60)` (`τ ↦ 2τ`), `X/V ≅ X₀(30)`. All
  subgroups with quotient genera: `grp.log`.

## 2. Cusps and the Lean-ready reduction

`S₂` fixes exactly the 8 cusps `1/d` with `4 | d` (hand computation; it matches r(S₂) = 8, so **every
fixed point of S₂ is a cusp**); `S₂'` fixes the other 8. The cusps form one M-orbit.

For `u ∈ C_G(S₂')`: `u` descends to `X₀(60)` (port of `Descent96`), the descended automorphism is
modular (`full60`) hence preserves cusps, cusps of X₀(120) are the preimage of those of X₀(60), so
`u` preserves cusps and is modular (`FreeLift`). Hence `C_G(S₂') = C_M(S₂')` (order 16), likewise
`C_G(S₂) = C_M(S₂)`, and since point stabilizers are cyclic, `Stab_G(∞) = ⟨S₂⟩`. Therefore

> **`u ∈ M ⟺ u(∞) is a cusp`**, so `hbase ⟺ G·∞ ⊆ C`.

(If `u(∞) = m(∞)`, `m ∈ M`, then `m⁻¹u ∈ Stab_G(∞) = ⟨S₂⟩`.) Also `N_G(V) = M`.

## 3. Routes to `#G < 64`

**(a) Castelnuovo–Severi: fails.** No involution has quotient genus ≤ 3 (minimum 5, for w₁₅ and
w₅z). For Klein subgroups with quotient genus 1 the inequality is an equality
(17 = 4 + 4 + 9; for an intersection of order 2, 5 = 2 + 2 + 1). For V: 17 ≤ 33.

**(d) Group theory with fixed-point data (search2.m).** For every group G with a subgroup H ≅ M,
every embedding (up to Aut H), every branch datum (0; C₁,…,C_r) of cyclic stabilizers satisfying
Riemann–Hurwitz for g = 17 (h = 0 since X/G is a quotient of X/M), compare the induced fixed-point
numbers on H with M's (0/8/16 on involutions, 0 on order 4). Validated on G = M: (0; 2⁶).

* **Orders 96, 160, 288, 480 (all odd multiples of 32 in the Tgap list): no survivors**
  (6, 4, 28, 28 groups with Sylow 2-subgroup ≅ M). Pure group theory plus §2 does not suffice:
  `S₄ × C₂²` has a self-normalizing Sylow subgroup ≅ M with `C_G(S₂) = 16`, `N_G(V) = 32`; it fails
  only on the fixed-point numbers (w₁₅ would be conjugate to an element of class w₃w₅w₈).
* **Order 64: survivors** `SmallGroup(64,73)`, `(64,75)` (datum (0; 2,2,4,4)) and `(64,128)`
  ((0; 2⁵)); ids 255–267 not finished. All have `M` normal and `C_G(S₂)` of order 16: an outer
  class moving b₃ to b₄/b₅/b₆, i.e. **an automorphism sending a cusp to a CM point**.

**(b) Excluding the order-64 survivors: Hecke packets (packets.m, twists.sage).**
`S₂(Γ₀(120)) = 15a⁴ ⊕ 20a⁴ ⊕ 24a² ⊕ 30a³ ⊕ 40a² ⊕ 120a ⊕ 120b`; the seven curves are non-CM and no
two are twists (`twists.log`), so they are pairwise non-isogenous over ℂ. M commutes with T_p
(p ∤ 120). Dimensions of t-invariants per packet (15a, 20a, 24a, 30a, 40a, 120a, 120b):

| t | 15a | 20a | 24a | 30a | 40a | 120a | 120b |
|---|---|---|---|---|---|---|---|
| S₂ (X₀(60)) | 3 | 2 | 0 | 2 | 0 | 0 | 0 |
| w₃w₈ | 2 | 2 | 0 | 1 | 1 | 1 | 0 |
| w₃w₅w₈ | 2 | 2 | 1 | 1 | 1 | 0 | 0 |
| w₃w₅S₂ | 1 | 2 | 1 | 1 | 1 | 0 | 1 |
| w₁₅ | 0 | 2 | 1 | 0 | 1 | 1 | 0 |
| w₅z | 2 | 0 | 1 | 1 | 0 | 0 | 1 |

So `J(X/⟨S₂⟩) ≁ J(X/⟨t⟩)` for the three other genus-7 classes, hence `σ S₂ σ⁻¹ ∈ M` forces
`σ S₂ σ⁻¹ ∈ {S₂, S₂'}`. For `σ ∈ N_G(M)` this gives `σ(∞) ∈ Fix(S₂) ∪ Fix(S₂') = C`, so `σ ∈ M` by
§2: **`N_G(M) = M`**, M is a Sylow 2-subgroup, `#G/32` is odd, and (d) leaves only `#G = 32`.
This is a complete (computer-assisted) proof sketch of `#Aut X₀(120) = 32`; the Jacobian step and
the group enumeration are the parts with no cheap Lean counterpart.

Other geometric invariants considered: cross-ratios of b₁…b₆ on X/M (would also give
`N_G(M) = M`; not computed); the Weierstrass gap sequence at ∞ is {1,…,15,17,21} (weight 5, a
differential vanishing to order 20) — if no CM point shares it, §2 finishes directly (not checked).

**(c) Hecke/Frobenius (`realize`).** Needs a diamond deck with `ρ a = D` from
`fourierAutEquiv_diamond`; X₀(120) has none, S₂ can never be central (not even in M), and a
modular non-diamond element has no Lean comparison `ρ(a) = r(P(T_p))`. Packet separation would
need several primes (collisions a_p(f) = ±a_p(g) at 7, 11, 13). Not recommended as stated, but the
packet table above is what a Tate-module version of (b) would use.

## 4. Recommendation

1. **Now (cheap, solid, reusable):** `Descent120`: port `Descent96` to the forgetful cover
   `X₀(120) → X₀(60)` with deck `S₂' = normalizerAut [[1,0],[60,1]]` (`over_eq`,
   `descends_of_commute`); a lemma that the preimage of cusps is the cusps; `hfree` for Γ₀(120)
   (from `Unramified120.ellipticTwo/Three` or a direct torsion argument, UNVERIFIED form); then
   `FreeLift` + `full60` give `centralizer_S₂'_le_modular`, `Stab_G(∞) = ⟨tAut⟩` and the reduction
   `hbase ↔ ∀ u, u ∞ is a cusp`. Estimate 250–400k tokens (Opus). The same FreeLift step also
   upgrades `Descent96.card_centralizer_le` to "the centralizer of deck96 is modular".
2. **Remaining inputs (no cheap route):** (i) `N_G(M) = M` — Lean options: Möbius configuration of
   the six branch points on `X/M` (explicit Hauptmodul of the conjugate of Γ₀(30)+, branch values via
   quadratic subextensions, `OpusFour.Mobius` counts; ~0.8–1.5M, and UNVERIFIED that the
   configuration has no symmetry), or a Tate-module version of the packet comparison (~1–2M,
   feasibility UNVERIFIED); (ii) odd index — only the computer enumeration above; a Lean proof would
   need the fixed-point numbers of all involutions of M and a hand group-theoretic argument
   (not found), ≥ 0.5–1M. **Row 38 stays > 1.5M tokens overall; defer it after step 1** unless a
   cheaper intrinsic characterization of the cusps (e.g. the Weierstrass gap at ∞) is verified.

## Files

* `grp.m`, `grp.log` — M, element table, subgroups with quotient genera, characteristic subgroups.
  (`grp.sage`/`grp.sage.py`: failed Sage attempt, no Atkin–Lehner operator on `CuspForms`.)
* `search.m`, `search_32_96.log` — trace-preserving automorphisms of M and their action on the
  inertia classes (header); its character-extension test was too slow and was stopped.
* `search2.m` — branch-data test; `search2_progress_32_64partial.txt` (orders 32, 64 up to id 254),
  `search2_odd_progress.txt`, `search2_odd.log` (orders 96, 160, 288, 480), `search2_a.log`.
* `twists.sage`, `twists.log` — isogeny classes of conductor dividing 120; no twist pairs.
* `packets.m`, `packets.log` — Hecke packets (by T₇, T₁₁, T₁₃ eigenvalues) and invariant dimensions.

## UNVERIFIED / not done

* Order-64 groups with ids 255–267 and orders ≥ 128 in (d) (not needed once `N_G(M) = M`).
* Cross-ratios of b₁…b₆; Weierstrass gap sequences at CM points.
* The cusp computation of §2 is by hand (consistent with r(S₂) = 8).
* The Lean statement giving "Γ₀(120) has no elliptic points" in the form `FreeLift` needs.
* The descent of §2 is a proof sketch, not checked in Lean.
