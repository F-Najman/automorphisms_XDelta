# Exploration: Table 1 rows 9, 12, 19, 27, 32, 38 (Sage/Magma only, no Lean)

19 December 2026 · Claude Code (Claude Opus 5.5, no subagents) · nothing here is read by Lean;
no other file was edited.

Targets: zero-based rows of `NormalizerDelta/Table1.lean`. The goal per row is
`Nat.card Aut = count ∧ ∀ u, IsModular u`; as in `T1R3`–`T1R5` and `X0Batch.full_of_field_le`, a
bound `#Aut < 2·count` suffices, because the modular group is a subgroup.

## Summary

| row | N | Δ | g | count | need | #Aut mod p (Magma) | structure found | proposed argument | Lean estimate |
|---:|---:|---|---:|---:|---|---|---|---|---|
| 12 | 36 | ⟨−1, 17, 19⟩ | 7 | 36 | < 72 | **36** (𝔽₇₃, 𝔽₇₃²) | smooth **toric sextic del Pezzo**, toric coordinates over ℚ(√−3), T_C of order 3 | `DP6` unchanged: 12 · 3 = 36 | ≈ 0.4–0.5M; **first** |
| 19 | 44 | ⟨−1, 7⟩ | 8 | 8 | < 16 | **8** (𝔽₁₃₂₁, 𝔽₁₃₂₁²) | no surface (the Q_P span all 15 quadrics) | **Hecke route**: base X₀(44) is proved (`X44.full44`); only `CuspTests 44 … 3` remain; basis = 4 eta quotients (χ₄₄ part) + the X44 forms (trivial part) | ≈ 0.3–0.45M (FLT companion) |
| 9 | 31 | ⟨−1, 26⟩ | 6 | 10 | < 20 | **10** (𝔽₁₄₈₉, 𝔽₁₄₈₉²) | **quintic del Pezzo** S (5 of the 6 quadrics); its 10 lines fall into two classes 5 + 5 under a projective invariant | dP5: Q_S canonical; the 20 points C ∩ lines are canonical; orbit ≤ 10 (or 5), small stabilizer | ≈ 0.8–1.0M (new algebra) |
| 27 | 54 | ⟨−1, 35⟩ | 10 | 108 | < 216 | **108** (𝔽₄₃₃, 𝔽₄₃₃², 𝔽₄₃₃³) | no surface, not a plane sextic. G₁₀₈ ≅ C3.S3² has the deck as its unique normal C₃ | 216 and 324 fall to group theory plus descent to X₀(54). 432 falls to Sylow theory plus the two genus-2 quotients, each with 12 automorphisms (Möbius count 6 modulo 31 and 79) | ≈ 0.6–0.9M |
| 32 | 69 | ⟨−1, 44⟩ | 13 | 8 | < 16 | not finished (two runs > 30 min) | none: the Q_P span all 55 quadrics | Hecke route: base X₀(69) (cone over an elliptic sextic, see below) + `CuspTests 69 … 11`; eta quotients give only 3 of 13 forms | ≈ 1.2–1.5M |
| 38 | 120 | ⟨−1, 7, 71, 61⟩ | 33 | 64 | < 128 | not computed (g = 33) | base X₀(120): #Aut = **32** mod 241, no surface (105 quadrics) | descent is proved apart from the base; the base needs centrality of S₂ in Aut X₀(120), then descent to X₀(60) | open, > 1.5M |

All six genera and modular counts agree with `Table1Genera` and Table 1. Every curve except row 38
(not tried) is cut out by quadrics: the Hilbert polynomial of the quadric ideal is
(2g − 2)t − (g − 1). So none of them is hyperelliptic, trigonal or a plane quintic.

## Method and files

* `setup.sage KEY` computes:
  * the integral echelon basis of S₂(Γ_H) (Sage `GammaH`, −1 added to the generators);
  * the quadrics, LLL-reduced, from the weight-four Sturm bound `⌈idx/3⌉`;
  * the files `data_KEY.sobj` and `model_KEY.m`.

  Keys: `r9 r12 r19 r27 r32 r38` and the bases `b69 b120`. The cusp ∞ is `(1 : 0 : … : 0)`.
* `auto.m` gives the full automorphism group of the canonical model over 𝔽_{p^k} (Magma
  `AutomorphismGroup`, function-field method), with p ≡ 1 mod lcm(N, 24). Reduction modulo a good
  prime p > 2g + 1 is injective on automorphisms. The count over 𝔽_{p^k} is evidence for the
  bound over ℚ̄; it is not a proof, because only k ≤ 3 was checked.
* `qp.m`: for points P ∈ C(𝔽_p) it computes Q_P = {q ∈ Q : q singular at P} and the span of the
  Q_P. A proper span Q_S is Aut-invariant and cuts out a surface S ⊃ C. This is the test of
  explore-g7.
* `dp.m` gives the singular locus of S and the Lie algebra L(Q_S) = {D : DᵀH + HD ∈ Q_S}.
* `dp6.m` (toric case) computes:
  * Q_S over ℚ, by rational reconstruction from p ≈ 10⁹;
  * L(Q_S) over ℚ and the splitting field;
  * integer weights;
  * the support of q_C modulo Q_S;
  * the torus kernel T_C.
* `lines.m`, `lines2.m` (row 9): the Fano scheme of lines of S, the incidences, and the invariant
  of (3 incidence points, 2 points of C) on each line. They also give the rank profile of the
  pencil Q_P.
* `eta.sage N s₁,s₂ [B]`: the span of holomorphic weight-2 eta-quotient cusp forms with quadratic
  character in the given square classes, with exponents |r_d| ≤ B.
* `grp2.m` (G₁₀₈ via `AutomorphismGroup(AlgorithmicFunctionField)`), `overgroups.m`,
  `agl23.m`, `quot27.m` (row 27 group theory), and `g2quot27.m` (the two genus-2 quotients:
  automorphism groups, G2 invariants and the Möbius count).
* `grp.m` evaluates automorphism maps at points; it is too slow and was killed by its timeout.

## Row 12: X_Δ(36), genus 7, count 36 — toric dP6, same as X₀(80)/X₀(100)

* `qp_r12.log`: dim Q_P = 5 at all 31 test points, span 9 of 10, Hilbert polynomial of Q_S
  3t² + 3t + 1.
* `dp_r12.log`: S is smooth. L(Q_S) has dimension 3 (scalars included) and is abelian, and a
  generic element has 7 distinct eigenvalues. So S is a smooth toric sextic del Pezzo and
  C ∈ |−2K_S|.
* `dp6_r12.log`:
  * Q_S is spanned by 9 of the 10 LLL quadrics of `model_r12.m` (the echelon basis has height 1).
  * Over ℚ, the characteristic polynomial of a generic element of L is (x − 1/2) times three
    irreducible quadratics with discriminants −108/64, −300/16 and −2028/64. These are all
    ℚ(√−3).

    **The toric coordinates are defined over ℚ(√−3), not over ℚ.** This is the difference from
    X₀(80) and X₀(100).
  * Integer weights: the centre plus the hexagon (±1, 0), (0, ±1), ±(1, 1).
  * The support of q_C modulo Q_S consists of the 6 points (2,1), (1,−1), (1,2), (−1,−2), (−1,1)
    and (−2,−1). There is no 2·vertex monomial, so C passes through the six torus-fixed points, as
    for X₀(100).
  * The differences have Smith form [1, 3], so **|T_C| = 3**.
* Bound: #Aut ≤ 12 · |T_C| = 36 = count, so all 12 hexagon symmetries are realized. Magma gives
  36 over 𝔽₇₃ and 𝔽₇₃².
* **Lean route.** Reuse `OpusBases/DP6/` unchanged and follow the X100 pattern:
  * Step 1: Q_P ⊂ Q_S, by the torus certificate plus a vertex-by-vertex check on the boundary;
    C contains the 6 fixed points, as in X100.
  * The Lie normalizer, then `DP6.classify` (12 permutations), then a kernel lemma of order 3.
* **Forms.** S₂(Γ_Δ(36)) = S₂(Γ₀(36)) ⊕ S₂(36, ψ) ⊕ S₂(36, ψ̄), of dimensions 1 + 3 + 3, where
  ψ is the cubic character mod 9 (Δ = (ℤ/4)ˣ × {±1 mod 9}).
  * Eta quotients give only the trivial part (η(6τ)⁴).
  * The other six forms need weight-one Eisenstein products with characters mod 36 of order
    dividing 6. This is Tau Ceti `normalizedCharE1MF`, as in T1R5, with data over ℤ[ω].
  * T_C is presumably the diamond group, so the toric coordinates should be character-pure forms.
    This is UNVERIFIED, but consistent with T_C ≅ C₃ and with the weights.

  The toric coordinates will then be ℤ[ω]-combinations of W2 coordinates.
* **Estimate:** ≈ 0.4–0.5M (X100 was 0.5M including writing DP6). The extra cost compared with
  X80 is the ℤ[ω] data.

## Row 19: X_Δ(44), genus 8, count 8 — Hecke route

* **Numerics.**
  * #Aut = 8 over 𝔽₁₃₂₁ and 𝔽₁₃₂₁².
  * dim Q_P = 9 everywhere, and the span is all 15 quadrics. There is no del Pezzo, cone or
    scroll surface from this test.
* **No direct geometric argument was found.**
* **Existing reduction.** `CheckOpusFourRemaining.row19_of_cusp_tests` needs:
  * `hbase` on X₀(44), now supplied by `OpusBases.X44.full44 : X0Batch.Full 44 4 12`;
  * `CuspTests 44 Ramified44.Da Row19.u3 3 ((X−1)(X+1)) (X²+3)`.

  So **only the two Hecke tests remain**, as for row 4 at 26.

  Sanity check: the plus space is S₂(Γ₀(44)), and its a₃ values are −1 (11a, old) and +1 (44a).
  The minus space is S₂(44, χ₄₄), with T₃² = −3. This was not recomputed here.
* **Basis (`eta.sage`).** The characters trivial on Δ are 1 and χ₄₄ = (44/·):
  * the χ₄₄ part (dimension 4) is **spanned by 4 eta quotients** (`eta_44_chi.log`);
  * the trivial part (dimension 4) gets only 3 of 4 from eta quotients (`eta_44_triv.log`, also
    with |r_d| ≤ 14).

  Take S₂(Γ₀(44)) from the existing X44 forms (weight-one Eisenstein products, `OpusBases/X44`).
* **Lean route.** Port `certificates/opusfour/heckerow.py`, as for rows 15/18/28/38:
  * `FormsData`, `FormsEuler`, `Samples`, `FormsModular`, `DimensionX` and `Hecke`, with the
    mixed basis;
  * the dimension bound either from Clifford with a layered divisor, or from
    `W2.canonical_coordinates` (`f ↦ f/g` injects S₂ into L(D_g) with deg D_g = 2g − 2);
  * then apply `row19_of_cusp_tests` in the FLT companion.
* **Estimate:** ≈ 0.3–0.45M. The endpoint lives in the FLT companion, like rows 15/18/28/29.

## Row 9: X_Δ(31), genus 6, count 10 — quintic del Pezzo

* **Numerics.**
  * #Aut = 10 over 𝔽₁₄₈₉ and 𝔽₁₄₈₉².
  * dim Q_P = 2 everywhere, and the span Q_S has dimension 5 of 6, with Hilbert polynomial
    (5/2)t² + (5/2)t + 1. So S is a **quintic del Pezzo** and C = S ∩ {q_C = 0} ∈ |−2K_S|.
    Then Aut C ⊂ Aut S ≅ S₅.

    The subgroups of S₅ containing D₅ (the modular group: deck C₅ ⋊ w₃₁) are D₅, F₂₀, A₅ and
    S₅.
* **Lines** (`lines_r9.log`).
  * The Fano scheme is 10 reduced points, all rational over 𝔽₁₄₈₉, and each line meets 3 others
    (the Petersen graph).
  * Each line ℓ carries the 3 points where other lines meet it (a binary cubic u) and the
    2 points of C ∩ ℓ (a binary quadratic v). The absolute invariant
    I = Res(u,v)²/(disc u · disc v³) takes **two values, 5 lines each** (1344 and 1367 mod 1489).

    Hence F₂₀, A₅ and S₅, which are transitive on the 10 lines, are excluded, and Aut = D₅.
* **Canonical points on C** (`lines2_r9.log`).
  * For P ∈ C, the restriction of the pencil Q_P to V/⟨P⟩ has a determinant that is a binary
    quintic. Its 5 roots are the rank-4 members, which are the 5 conic bundles of S.
  * At generic P the 5 roots are distinct. At **each of the 20 points of C on the 10 lines the
    quintic has a double root**.

    So the 20 points are cut out on C by the discriminant of an explicit binary quintic in the
    coefficients of Q_P: a canonical finite set, X60-style.
* **Proposed Lean route.**
  1. Q_S is canonical. A quadric of Q singular at a point of C lies in Q_S, because S and C are
     smooth along C. This needs a Nullstellensatz certificate in 6 variables: there is no torus,
     so the X100 trick is unavailable. Size UNVERIFIED.
  2. Every automorphism permutes the 20 points.
  3. Use the line invariant, or a point invariant derived from it, to split them into two classes
     of 10. Then orbit ≤ 10, and the stabilizer of a point must be shown to be ≤ 1.

     The orbit structure of D₅ on the 20 points (free or not) is UNVERIFIED. If D₅ has orbits of
     size 5, use classes of 5 and a stabilizer ≤ 3.

  An alternative is `UnramifiedDecks.row9_of_normal`: the deck C₅ is normal, and X₀(31) is proved.
  But normality also needs the S₅ embedding, since Sylow arguments alone leave 60 with signature
  (0; 2,2,2,3).
* **Estimate:** ≈ 0.8–1.0M (comparable to X98/X60). The pieces are new: the Nullstellensatz step
  and the finite point set over a number field. The 10 lines are rational modulo 1489, but their
  field of definition over ℚ was not computed (UNVERIFIED).

## Row 27: X_Δ(54), genus 10, count 108 — group theory plus two genus-2 quotients

* **Numerics.**
  * #Aut = 108 over 𝔽₄₃₃, 𝔽₄₃₃² and 𝔽₄₃₃³, with 433 ≡ 1 mod 216.
  * The Q_P span all 28 quadrics (dim Q_P = 20). Hence C is **not** a smooth plane sextic: a
    plane sextic would give a 27-dimensional Veronese span. There is no del Pezzo or cone.
* **Context.** `NearHurwitzWork/Level54` leaves k ∈ {1, 2, 3, 4} (orders 108, 216, 324, 432).
  X_Δ(54) → X₀(54) is an **unramified** cyclic triple cover (18 = 3 · 6), and X₀(54) is proved
  (`X54.full54`, order 36). So `TripleCovers.all_modular_of_normal` would finish the row once the
  deck C₃ = D is shown to be normal in Aut. If D is normal, then Aut/D ↪ Aut X₀(54), so
  #Aut ≤ 108.
* **The modular group** (`grp2.m`, from Magma's function-field `AutomorphismGroup` modulo 433):
  * G₁₀₈ ≅ C3.S3², with trivial centre;
  * derived subgroup He₃, the Sylow 3-subgroup;
  * Sylow 2-subgroup C₂²;
  * a **unique normal subgroup of order 3**, which is therefore D. It is characteristic, and
    D = Z(He₃).
* **216 and 324** (`overgroups.m`, over all SmallGroups of orders 216 and 324 and every subgroup
  ≅ G₁₀₈): D is always normal. So both orders are excluded by descent. Lean-friendly proofs:
  * **216.** G₁₀₈ has index 2, so it is normal, and D is characteristic in it.
  * **324.** The core of G₁₀₈ has index dividing 6, so it is G₁₀₈ or has order 54.

    A normal subgroup of order 54 of G₁₀₈ contains the normal Sylow He₃. Then
    D = Z(He₃) is characteristic in it.

  The orbifold facts need only the explicit modular group. Writing G₁₀₈ concretely in Lean is
  UNVERIFIED in cost.
* **432.**
  * Only **AGL(2,3)** (SmallGroup(432, 734)) contains G₁₀₈ with D non-normal and admits (2,3,8).
  * `agl23.m`: G₁₀₈ ⊂ AGL(2,3) inherits exactly the modular signature (0; 2,2,2,3), so fixed-point
    and orbifold arguments cannot exclude it. This agrees with the NearHurwitzWork remark.
  * The translations T ≅ C₃² are normal in AGL(2,3) and lie in G₁₀₈. G₁₀₈ has exactly two normal
    C₃², N₁ and N₂.
  * `quot27.m`: for every generating vector of type (2,2,2,3), **both quotients C/N₁ and C/N₂
    have genus 2** (free actions), and C/D has genus 4.

  So under #Aut = 432 one of the genus-2 modular quotients C/Nᵢ would carry GL(2,3), i.e. 48
  automorphisms; that is the curve y² = x⁵ − x. Neither does (see below).
* **The two genus-2 quotients** (`g2quot27.m`, follow-up). D ⊂ Nᵢ, so C/Nᵢ = X₀(54)/⟨τᵢ⟩.
  * In the X54 model `t³(w³ − 8) + w³ + 1 = 0` (`OpusBases/X54`), the Sylow 3-subgroup of
    Aut X₀(54) is (t, w) ↦ (ζᵃt, ζᵇw).
  * Only the diagonal subgroups a = ±b act freely: they have no fixed points with t, w ∈ {0, ∞}.
    They are therefore N₁/D and N₂/D. Normal subgroups of order 3 lie in every Sylow, and there
    are exactly two Nᵢ.
  * Explicit quotients:
    * **C/N₁** (a = b; s = t/w, W = w³): s³W² + (1 − 8s³)W + 1 = 0, so **y² = 64s⁶ − 20s³ + 1**;
    * **C/N₂** (a = −b; s = tw): W² + (1 + s³)W − 8s³ = 0, so **y² = s⁶ + 34s³ + 1**.
  * Magma `GeometricAutomorphismGroup`: **both have exactly 12 automorphisms (D₆)**, against
    GL(2,3) of order 48 for y² = x⁵ − x.
  * G2 invariants, which are absolute and so give an invariant mismatch:
    * C/N₁: (−20503125/4, 2885625/32, 32625/64);
    * C/N₂: (772987077/512, 3485547/64, 39401/8);
    * y² = x⁵ − x: (50000, 3750, −125).

    The two quotients are not isomorphic to each other either.
  * **Lean-friendly certificate:** a Möbius count, as in X61, T1R4 and `S29`/`S31`.
    * The sextics have discriminants 2²⁴3¹² and 2²¹3¹², and they split modulo 31 and 79
      respectively.
    * Exactly **6** Möbius maps permute the 6 roots: modulo 31 for C/N₁ and modulo 79 for C/N₂.
      A Möbius map permuting 6 roots in 𝔽_q is defined over 𝔽_q, so this is the count over 𝔽̄_q.
    * Hence #Aut(C/Nᵢ) ≤ 2 · 6 = 12 < 48.
* **The exclusion at 432 follows cleanly**, with Sylow theory only and no use of SmallGroups.
  Let P = He₃ be the Sylow 3-subgroup (27 ∥ 432).
  1. P ⊴ G₁₀₈, so N(P) ⊇ G₁₀₈ and n₃ ∈ {1, 4}.
  2. If n₃ = 1, D = Z(P) is normal, and descent gives #Aut ≤ 108.
  3. If n₃ = 4, let K be the kernel of the action on the 4 Sylows. The image lies in S₄, so
     |K|₃ ≥ 9.
  4. K ⊆ N(P′) for every Sylow P′, so O = K ∩ P is the unique Sylow 3-subgroup of K. Hence O is
     normal in Aut and |O| ∈ {9, 27}. If |O| = 27 then O = P is normal, a contradiction.
  5. So O is a normal C₃² of Aut contained in G₁₀₈, hence O ∈ {N₁, N₂}.
  6. Aut/O acts faithfully on C/O: the kernel is the deck group O of the Galois cover. So
     #Aut ≤ 9 · 12 = 108, a contradiction.

  The same Sylow argument does not cover 324 (Sylow of order 81), which keeps its core argument.
* **Proposed Lean route.**
  1. Group theory on the explicit G₁₀₈: D is its unique normal C₃ and equals Z(He₃); its normal
     C₃² are N₁ and N₂. This settles 216, 324 and the Sylow step at 432.
  2. Descent through `TripleCovers.all_modular_of_normal` and `X54.full54`.
  3. The function fields of C/Nᵢ as fixed fields, generated by the explicit invariants s and W of
     the X54 model.
  4. A Möbius count of 6 modulo 31 and modulo 79 for the two sextics.
* **Estimate:** ≈ 0.6–0.9M. The group theory is the uncertain part.

## Row 32: X_Δ(69), genus 13, count 8 — Hecke route, two new pieces

* **Numerics.**
  * The Q_P span all 55 quadrics (dim Q_P = 44).
  * `AutomorphismGroup` did not finish: 30 min over 𝔽₁₆₅₇, then 40 min over 𝔽₃₃₁₃. Both runs
    were killed by their timeouts, and the logs have no `AUT` line.
    **#Aut mod p is UNVERIFIED for this row.**
* **Existing reduction.** `row32_of_cusp_tests` needs:
  * `hbase` on X₀(69), which is not proved;
  * `CuspTests 69 Cover69.Da Row32.d2 11 ((X−4)(X²+6X+4)) X`.

  The cover is an unramified double cover of X₀(69), with genus 7.
* **Base X₀(69)** (`b69`, count 4, need < 8):
  * #Aut = 4 over 𝔽₁₆₅₇.
  * Q_S has dimension 9 with Hilbert polynomial 3t² + 3t + 1. S has **one singular point**, and
    L(Q_S) has dimension 8 and is non-abelian, with dim [L, L] = 6.

    This is the **cone over an elliptic normal sextic**: X₀(69) is bielliptic (Bars), and the
    canonical model lies on the cone with vertex P₊, the + eigenline of the bielliptic involution.
  * Lean route, as in X98:
    1. The nilradical of L(Q_S) (the 6-dimensional translations x ↦ x + l(x)v) has common image ⟨v⟩.
       So every automorphism fixes v.
    2. Projection from v is C → E, of degree 2, so the bielliptic involution σ is central.
    3. Hence Aut C/⟨σ⟩ ↪ Aut(E, B), where B is the 12 branch points, and Aut(E, B) needs to be
       ≤ 3. It is 2 numerically (4 = 2 · 2).
    4. That last bound needs an X60-style orbit/stabilizer on B, or a Möbius count on E/±1.
  * Estimate ≈ 0.5–0.7M.
* **Hecke basis at 69.** The characters trivial on Δ are 1 and χ₆₉.
  * Eta quotients give only 3 of the 13 forms (`eta_69.log`).
  * The rest needs weight-one Eisenstein products. For example:
    * E₁ with χ₋₃ times E₁ with χ₋₂₃ gives character χ₆₉;
    * squares and twists give the trivial character;
    * θ for the forms of discriminant −23 is possible, as is η(τ)η(23τ).
* **Total ≈ 1.2–1.5M.** A direct genus-13 argument was not found.

## Row 38: X_Δ(120), genus 33, count 64 — open (base X₀(120))

* **Existing reduction.** Descent is proved: `CheckOpusFourHecke` gives centrality of ⟨13⟩, and
  `Row38.row38_of_commute` then reduces the row to **modularity of every automorphism of X₀(120)**
  (genus 17).
* **X₀(120) numerics.**
  * #Aut = 32 over 𝔽₂₄₁, which matches the modular count of `TgapBases.X0_120`.
  * The Q_P span all 105 quadrics, so there is no surface.
* **Observation.** Conjugation by diag(2, 1) maps Γ₀(120) onto Γ₀(60) ∩ Γ⁰(2), which has index 2
  (so is normal) in Γ₀(60). Hence X₀(120)/⟨S₂⟩ ≅ X₀(60), with S₂ : τ ↦ τ + 1/2. The cover has
  8 fixed points.
* **Consequence.** If S₂ is central (or ⟨S₂⟩ is normal) in Aut X₀(120), every automorphism
  descends to X₀(60), where `X60.full60` gives order 24 and all modular. Then #Aut ≤ 48 < 64, so
  #Aut = 32.
* **Missing piece.** Centrality of S₂ has no ready mechanism. The `realize` Frobenius argument is
  written for diamond decks, and S₂ is not a diamond on Γ₀(120). Not attempted; UNVERIFIED that
  the Frobenius argument adapts.
* **Not recommended now.**

## Recommended order and pairing (two Lean workers)

* **Worker A:**
  1. **Row 12**: DP6, mostly reuse, the quickest win.
  2. **Row 9**: dP5. It shares the "Q_S is canonical" step-1 machinery and del Pezzo know-how
     with row 12.
* **Worker B:**
  1. **Row 19**: a Hecke-package port with X44 forms, in the FLT companion.
  2. If time remains, **X₀(69)** (cone/bielliptic, X98-style flag), then the **row 32** Hecke
     package. The Hecke work from row 19 carries over.
* **Row 27** can follow either worker, or a third worker if one is free. It reuses `S29`/`S31`
  for the two genus-2 quotients, plus group theory, and first needs a cheap exploration of
  Aut(C/Nᵢ).
* **Row 38** needs more exploration (centrality of S₂ on X₀(120)) before any Lean work.

## Not done / UNVERIFIED

* The Magma counts are over 𝔽_{p^k} with k ≤ 3 only, at one prime per row. Row 32 has no count:
  two attempts, of 30 and 40 min, both timed out.
* Row 9: the field of definition of the lines over ℚ, the orbit structure of D₅ on the 20 points,
  and the size of the Nullstellensatz certificate.
* Row 12: that the toric coordinates are character-pure forms.
* Row 27: identifying the Nᵢ with explicit modular operators on X₀(54) (in the X54 model they
  are (ζt, ζ^{±1}w)), and the Lean cost of building G₁₀₈ concretely.
* Row 32: the count modulo p.
* Row 38: whether the curve itself is cut out by quadrics.
