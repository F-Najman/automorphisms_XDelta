# Exploration: bounds for #Aut X₀(N), N = 80, 84, 98, 100 (Sage/Magma only, no Lean)

19 December 2026 · Claude Code (Claude Opus 5.5, no subagents) · nothing here is read by Lean;
no other file was edited.

Targets (`Paper60/X0Batch/Modular.lean`): modular counts 80 → 48, 84 → 24, 98 → 4, 100 → 12, so
`full_of_field_le` needs `#Aut < 96, 48, 8, 24`.

## Summary

| N | g | model | structure found | argument | numerical end-to-end | status |
|---|---|---|---|---|---|---|
| 100 | 7 | 10 quadrics | C ⊂ smooth **toric sextic del Pezzo S** (9 of the 10 quadrics), C ∈ \|−2K_S\| | Aut(C) ⊂ Aut(S) = T² ⋊ D₆; T_C = 1 | **12** linear automorphisms | recommended first |
| 80 | 7 | 10 quadrics | same, smooth toric dP₆ | same; T_C = (±1, ±1) | **48** | second |
| 98 | 7 | 10 quadrics | C ⊂ **singular** dP₆ (Aut⁰ = G_m ⋉ U₃); canonical flag ⟨v*⟩ ⊂ … ⊂ H* | flag from n = [L, L]; C ∩ H* = 4 points over ℚ(√5, √−2); orbit–stabilizer | **4** | third (data step open) |
| 84 | 11 | 36 quadrics | no del Pezzo-type subspace (Q_P span all of Q) | none found | — | open, last |

For 80, 98 and 100, the 9-dimensional subspace Q_S of quadrics is the quadric ideal of a sextic del
Pezzo surface S, and C = S ∩ {q_C = 0} with C ∈ |−2K_S|. For 80 and 100, S ≅ Bl₃ℙ² is smooth, so
X₀(80) and X₀(100) are plane sextics with three nodes, in two ways. For 98, S is singular. S is the
2-dimensional part of Σ₅ = {v : ≥ 5 quadrics singular at v}. The conic bundles of S cut out g¹₄'s on
C. Matching them with the genus-2 quotients is UNVERIFIED. For 100 it is consistent with the 3
rank-3 quadrics whose vertex meets C in 4 points.

## Models (`setup.sage`, `group.sage`, `invol.sage`)

`sage setup.sage N` computes the integral echelon basis of S₂(Γ₀(N)), the quadrics (weight-four
Sturm bound), the Hilbert polynomial, the Atkin–Lehner matrices from newform data (formula checked by
`W² = 1` and preservation of the ideal) and τ ↦ τ + 1/h (h = 4, 2, 1, 2 for 80, 84, 98, 100).
`sage group.sage N` generates the modular group modulo 97 (orders 48, 24, 4, 12).

* **All four** are cut out by quadrics (Hilbert polynomial 12t − 6, resp. 20t − 10 for 84): not
  hyperelliptic, not trigonal, not plane quintics. None is bielliptic: no modular involution has a
  genus-1 quotient, and none of the four levels is on Bars' list. 80, 98 and 100 are tetragonal
  (π_c^* g¹₂ for the genus-2 quotients c).
* Involution quotient genera (count): 80: g2 ×6, g3 ×9, g4 ×4 (one central); 100: g2 ×3, g3 ×3,
  g4 ×1 (central w₂₅); 98: w₉₈ → 2, w₄₉ → 3, w₂ → 4; 84: g4 ×3, g5 ×7, g6 ×5 (centre
  {w₃: 5, w₇: 6, w₂₁: 6}); 84 also has two elements of order 6 with genus-1 quotient.
* Rank profile (Magma `rank3.m`, `rankstrata.m`, `rank3inv.m`, over 𝔽₉₇ / 𝔽₉₇²): rank ≤ 2 never;
  rank ≤ 3 locus finite for 80 (142 points) and 100 (79 points), a curve of degree 16 plus points
  for 98. Invariant classes (common-vertex pattern): 100 has a unique rank-3 quadric in its class
  and 3 whose vertex meets C in 4 points; 80 has a class of 4. Not used further (certificates for
  rank ≤ 3 loci would be 4×4 minors in 10 variables).
* Vertex loci Σ_k = {v : dim Q_v ≥ k} (`vertexloci.m`): generic 3; Σ₅ = S (degree 6, contains C);
  Σ₆ = ∅ for 80, 100 and **Σ₆ = {v*}**, v* = (5, −11, 4, 5, 2, 2, 1), for 98 (the singular point of S,
  in the (w₂, w₄₉) = (+, −) eigenspace; Q_{v*} has ranks 6, 4, 4, 4, 4, 3). For 84 the generic value
  is 25 and Σ₂₆ ⊇ Sec(C) (any secant line), so it carries no information.

## The del Pezzo argument (80, 100) — proposed Lean route

Notation: Q = span of the quadrics (Hessians H_k), Q_P = {q ∈ Q : H_q P = 0}, Q_S ⊂ Q the 9-dim
subspace, q_C a complement, L(U) = {D ∈ gl₇ : DᵀH + HD ∈ U for H ∈ U}.

1. **Q_S is canonical** (`dp6.sage`, `step1.sage`).
   * Q_S = Q_{P₁} + Q_{P₂} + Q_{P₃} for any three of the four rational cusps (images of ∞ under the
     Atkin–Lehner group; ∞ = (1, 0, …, 0)); each Q_P is 5-dimensional.
   * L(Q_S) = ⟨1, D₁, D₂⟩ (3-dimensional, a split 2-torus) and DᵢᵀH + HDᵢ ∈ Q_S for H ∈ Q_S
     (18 linear identities). For P ∈ Z(Q) and q ∈ Q singular at P, pairing with DᵢP kills the Q_S part
     and leaves c_C·g_i(P), g_i(P) = (DᵢP)ᵀ H_C P. So Q_P ⊂ Q_S unless g₁(P) = g₂(P) = 0.
   * Z(Q, g₁, g₂) = {0} for 80; for 100 it is the six torus-fixed points (all on C, rational), and at
     each of them Q_P ⊂ Q_S directly.
   * Hence span{Q_P : P ∈ Z(Q)} = Q_S, and every automorphism matrix A has AᵀQ_S A = Q_S.
2. **A is monomial in toric coordinates** (`toric.sage`). A normalizes L(Q_S); a generic D ∈ ⟨D₁, D₂⟩
   has 7 distinct rational eigenvalues, so A permutes the 7 eigenlines (toric coordinates over ℚ).
   The permutation must be an affine symmetry of the weight set (hexagon + centre): 12 permutations.
   In toric coordinates Q_S is spanned by 9 binomials.
3. **Diagonal part** (`count_dp6.sage`, `laurent.sage`). On S the curve is f(x, y) = 0 with Newton
   polygon 2·hexagon:
   * 80: f ∝ x² − y² + 16x²/y² + 2 + y²/x² − 16/y² + 1/x² (support in 2M), so T_C = {(±1, ±1)}, order 4;
   * 100: 13 terms, support generates M, T_C = 1; f has no 2·vertex monomials (C passes through the
     six torus-fixed points).
   Then #Aut ≤ 12·|T_C|.

**Numerical end-to-end** (`count_dp6.sage`): for each of the 12 permutations, the diagonal solutions
(projectively, over ℚ̄, after saturation) number 1 for 100 and 4 for 80. Totals **12** and **48** are
exactly the modular counts, which is well below 24 and 96.

**Certificates and Lean size.** Everything is over ℚ (toric coordinates are rational). The only
non-linear certificate is in step 1: Z(Q, g₁, g₂) ⊂ {0} for 80, or ⊂ {six points} for 100. In ℙ⁶
the Gröbner basis has 36/34 elements of degree ≤ 5, and x_i⁵ (one x_i⁶) ∈ (Q, g₁, g₂) for 80
(`nullcert.sage`), which makes cofactors of degree 3–4 in 7 variables. Cheaper is the toric form:
on the torus f = x f_x = y f_y = 0 has no solution (`laurent.sage`: the ideal with xyz − 1 is (1)),
which gives a 2-variable Nullstellensatz; then 6 boundary lines (quadratic edge polynomials) and
6 vertices. For 80, span(Q, g₁, g₂) also has 6 rank-2 members mod 97, so an X60-style splitting tree
is an option (`rank3.m` on `quads_G80.m`). Steps 2–3 are linear algebra: a rank certificate for
L(Q_S) (49 unknowns), the eigenline argument, a finite check of the permutations against
span(1, w₁, w₂), and character equations for the diagonal part.
Estimate: data modules as for X60 (`Data` … `Sections`), plus about six hand-written modules. That
is about the size of X57 and lighter than X60: there is no biquadratic field and no 462-subset
hypergraph. 80 reuses everything from 100 except the data, the 4-element torus kernel and the empty
exceptional set.

## X₀(98)

* S is a **singular** sextic del Pezzo: L(Q_S) is 5-dimensional (scalars, a 1-dimensional torus and a
  3-dimensional nilpotent n = [L, L], `v98.sage`). Step 1 works as above with the 4 non-scalar
  fields: Z(Q, g_D) = {0}, and x_i⁵ ∈ ideal (`step1.sage`, `nullcert.sage`).
* A normalizes L, hence preserves the canonical flag n⁴V = ⟨v*⟩ ⊂ n³V (3) ⊂ n²V (5) ⊂ nV = H* (6).
  This gives v* without the Σ₆ minor certificate, which would need 5×5 minors of a 7×10 polar
  matrix. No 5 polar columns suffice, so it would need at least 6 columns and degree-5 minors.
* C ∩ H* = 4 points, each with contact order 3, defined over **ℚ(√5, √−2)** (same type as X60's
  ℤ[√5][√−3]).
* **Numerical end-to-end** (`count98.sage`, p = 211): for each permutation π of the 4 points, the
  matrices A with A v* ∼ v*, A P_i ∼ P_{π(i)}, A preserving the flag and span(Q) are counted (Gröbner,
  saturated). Only the Klein-four permutations occur, each with exactly one A. Total **4**.
* Proposed Lean tail (X60 pattern): orbit–stabilizer on the 4 points. The stabilizer of P₁ is trivial:
  in H* the points v*, P_i and the points P_iP_j ∩ n²V give a frame, and cross-ratio tests mod p
  exclude π ≠ id. The kernel argument (A scalar on H* ⇒ A scalar) uses the quadrics, as in X60's
  `dichotomy`. Bound #Aut ≤ 4 < 8. Size about X60.
* Earlier route, kept for the record (`closure.sage`, `vertexloci.m`): v* = unique point of Σ₆;
  Λ' = zeros of the polars of v* with respect to the quadrics vanishing at v* (a ℙ³);
  C ∩ Λ' = the same 4 points; Σ₅ ∩ Λ = ℓ_c ∪ 3 points.

## X₀(84) (stopped; no progress after about 25 minutes)

Genus 11, 36 quadrics, G = S₃ × V₄ (order 24, centre V₄ = ⟨w₃, w₇⟩). Tried: Σ_P Q_P over 𝔽₁₀₀₉-points
of C is all of Q (so C lies on no surface with ≥ 35 quadrics), the tangent-line analogue also spans Q,
L(Q) is scalar, dim Q_v = 25 generically with jumps only on secant lines, and the incidence variety
`incid2.m` is dominated by Sec(C). Not tried for cost reasons: rank-≤3/4 loci in the 36-dimensional
space. Candidate canonical structures for a later attempt:
* the 5 étale involutions (genus-6 quotients): each gives a ℙ⁴ = ℙ(V₋) along which 6 quadrics
  (cone over the canonical model of the quotient) are singular. A general ℙ⁴ has none, since that
  takes 55 conditions on 36;
* the 3 genus-4-quotient involutions (8 fixed points): 11 quadrics singular along a ℙ³;
* the genus-1 quotient by the order-6 elements.
Certifying "these are all such subspaces" is a Grassmannian computation, so expect 84 to be
considerably heavier than the others.

## Eta / theta data for the data step

`eta2.sage N` (LP branch and bound) for 80, 98, 100, and `eta_small.sage N` (exponents in {−1, 0, 1, 2})
for 84, 98. `eta2M.sage N M` uses eta quotients of level M.

| N | cuspidal weight-2 eta quotients | span ∩ S₂ | denominator with equal order at all cusps |
|---|---|---|---|
| 80 | 50 | 7 = all | η₄²η₂₀² (order 2 at every cusp, as X60's e₅) |
| 100 | 12 | 7 = all | none; e.g. η₁₀²η₅₀² (orders 1,…,1,5,5,5) |
| 84 | ≥ 38 | 11 = all | none among the small-exponent ones |
| 98 | 6 (level 98) | 6 of 7 | none |

For 98, the six level-98 eta quotients miss exactly **f₄₉(τ) − 2f₄₉(2τ)**, the (w₂, w₄₉) = (−, −) line,
where f₄₉ is the CM newform 49a. f₄₉(τ) + 2f₄₉(2τ) is covered. Level-196 eta quotients (24 cuspidal)
span all of S₂(Γ₀(98)) (`eta_98_196.log`). Using them in Lean needs an argument that the combinations
are Γ₀(98)-invariant. The Brandt/Eichler theta route does not reach the missing form: B_{2,∞} with
level 49 only gives the 2-new part, and B_{7,∞} would need a non-Eichler level-49 order, which
`BrandtModule` does not support. Options: (i) level-196 eta quotients plus invariance, (ii) the
weight-2 CM theta series of ℚ(√−7) (Hecke character, harmonic polynomial of degree 1), or (iii) avoid
the coordinate: the toric/flag argument only needs the quadrics and Q_S, but the canonical
coordinates still need all 7 forms.

## Recommended order

1. **100**: all data rational, T_C = 1, Step 1 has six rational exceptional points. This settles the
   del Pezzo machinery (Toric, Lie algebra, monomial normalizer, diagonal count).
2. **80**: the same modules; T_C of order 4, empty exceptional set; η₄²η₂₀² denominator as in X60.
3. **98**: same Step 1 and Lie algebra, then flag, 4 points over ℚ(√5, √−2) and an X60-style
   orbit–stabilizer. First decide the 7th coordinate (see the eta section).
4. **84**: needs a new idea; see the candidates above.

## Files

Run everything from this directory. Magma scripts go through `./mrun.sh script.m N name:=value`,
which prepends `quads_N.m`, writes into `run/` and caps at `TMO` seconds, 40 GB, no swap.

* Sage: `common.sage` (basis, Atkin–Lehner from newforms, shifts, quadrics), `setup.sage`
  (→ `data_N.sobj`), `export.sage` (→ `quads_N.m`), `export_ext.sage` (→ `quads_G{80,98,100}.m`:
  span(Q, g_D)), `group.sage` (→ `G_N_97.sobj`), `invol.sage`, `joint.sage`, `closure.sage`,
  `dp6.sage` (→ `dp6_N.sobj`), `toric.sage` (→ `toric_N.sobj`), `count_dp6.sage`, `laurent.sage`,
  `step1.sage`, `nullcert.sage`, `v98.sage`, `count98.sage`, `span84.sage`, `eta2.sage`,
  `eta2M.sage`, `eta_small.sage`.
* Magma: `rankstrata.m`, `rank3.m`, `rank3inv.m`, `vertexloci.m`, `surf.m`, `incid2.m`.
* Logs: `setup_N.log`, `eta_*.log`, `run/*.log`.

Typical run times on Mordell: under 1 min each, except `eta2.sage 80` (about 20 min).
`eta2.sage 84` did not finish in 30 min, hence `eta_small.sage`. `count98.sage` takes about 1 min.
The Magma decompositions of Σ₅ did not finish within 15 min and were stopped.
