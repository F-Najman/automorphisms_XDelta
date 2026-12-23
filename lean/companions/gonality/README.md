# Gonality in §7 of the automorphisms paper

This companion covers the good-prime estimate on the complex curves used by paper 60 and the scan in Remark 7.3 of the manuscript (revision `71261d1`; same number at `395e542`). Proposition 7.1(c) supplies the original 113-level list. The remark was added after the Hexagon v1 release. [Paper 60, v1](https://hexagonmath.org/2611.00443v1) · [Gonality paper, Theorem 1.2](https://hexagonmath.org/2611.01082v1)

For every positive level $N$, subgroup Δ containing −1 and prime $p$ away from $N$, `Paper60.GonalityBridge.goodPrime_gammaDelta` proves that the complex gonality of $X_\Delta(N)$ is at least

$$
\frac{p-1}{12(p^2+1)}\,[(\mathbf Z/N\mathbf Z)^\times:\Delta]\,\psi(N).
$$

The gonality is taken on the meromorphic function field of `Paper60.Analytic.Curve (gammaDelta N Δ)`, precisely the compactified quotient in the automorphisms project. The analytic quotient used in paper 63 is definitionally the same space. `gammaDelta_projective_index_eq` identifies its projective index with the displayed arithmetic factor. [Analytic theorem](AnalyticGonality.lean) · [Index calculation](DeltaIndex.lean)

For each of the 107 levels on the scan outside 510, 540, 570, 600, 630 and 840, `Paper60.GonalityBridge.scan_X0_strict` proves that the actual complex gonality of $X_0(N)$ exceeds $2(\ell+1)$, where ℓ is the least prime away from $N$. Changing the good prime while keeping that threshold fixed cannot clear any of the six remaining levels with this estimate. Reinstating the levels on the paper’s CM exception list leaves exactly 19. The computation certifies the list reduction. Proving the CM or modular-symbol tests at the retained levels is separate work. The good-prime estimate suffices for all 107 conclusions independently of the classical Abramovich bound. [Prime comparison and exact list](PrimeScan.lean)

## Section 7 without the spectral estimate

Let ℓ be the least prime away from the level. For every signed Δ at every level above 500, [SectionSeven](SectionSeven.lean) gives one of the following two strict inequalities at ℓ.

- The complex gonality is greater than $2(ℓ+1)$.
- The real trace of the inverse-diamond-corrected Hecke square is greater than $(ℓ+1)^2$, with zero imaginary part.

The point-count estimate misses exactly the eight index-one levels 510, 540, 570, 600, 630, 840, 1050 and 1260, and the index-two case at 630. All nine pairs have trace certificates. In particular, 630, 1050 and 1260 use the level-105 trace at 11. This proves the alternative without invoking Abramovich's theorem. The older [comparison of the bounds](LargeLevelGonality.lean) and [exceptional arithmetic calculations](ExceptionalCounts.md) remain available for the stronger goal of proving gonality alone.

[`Paper60.GonalityBridge.sectionSeven_complete`](SectionSeven.lean) proves the strict gonality or trace alternative for **every** signed subgroup at every level above 200. The prime is good and may differ from ℓ. For full diamond quotients the [first 42 certificates](../../Paper60/SectionSeven/ResidualTrace.lean), [next 25](../../certificates/extra/README.md) and [last 40 quaternionic theta certificates](../../Paper60/SectionSeven/Brandt/Coverage.lean) exhaust the earlier list of 107 levels up to 500. The scan in Remark 7.3 above 500 is separate.

The CM condition of Proposition 4.1(a,c) is separate from the standalone gonality proof. For general signed Δ above 200, `numerical_complete_of_ribetModulus` supplies both inequalities outside the 58 levels of Proposition 6.9 under the [RibetModulus hypothesis](../../Paper60/SectionSeven/Ribet.lean). The joint FLT proof below removes this hypothesis and handles all 58 levels.

## Small levels

The [enumeration](../../Paper60/SectionEight/PointCount.lean) proves exactly 978 of the 1,449 signed subgroups of genus at least two at levels 13 through 200 pass the least-prime point-count test. [SectionEight](SectionEight.lean) shows that at least 978 meet the actual gonality threshold and at least 979 satisfy the trace or gonality inequality, using the trace at 105. The strict gonality bound for X₁ holds at every level above 60.

## Hecke correspondences and cusp preservation in §§4–5

At every prime $p$ away from $N$, the two maps from the good-prime correspondence to the compactified $X_\Delta(N)$ have degree $p+1$. The divisor $T_p(P)$ is effective of that degree, with ramification multiplicities also at elliptic points and cusps. Pullback and pushforward of divisors induce the corresponding operator on the analytic $\mathrm{Pic}^0$. [Bidegree](HeckeBidegree.lean) · [Divisors](HeckeDivisor.lean) · [Picard action](HeckePicard.lean)

Suppose that $u,v$ are biholomorphisms, $T_pu=vT_p$ on $\mathrm{Pic}^0$, and the gonality exceeds $2(p+1)$. Then $T_p(uP)=v_*T_p(P)$ as effective divisors for every point. The union of the supports of the forward Hecke iterates is finite exactly at the cusps. If a Hecke-equivariant permutation of points conjugates $u$ to $v$, it follows that $u$ permutes the cusps. In particular, commutation on $\mathrm{Pic}^0$ suffices for the least good prime at every one of the 107 passing scan levels, on every signed intermediate curve. The paper's arithmetic argument identifying the Galois conjugate and proving the twisted Picard identity still needs a formal proof. [Divisor rigidity](DivisorRigidity.lean) · [Hecke iteration](HeckeIteration.lean) · [Characterization of the cusps](HeckeReturns.lean) · [Application to the scan](HeckeApplications.lean)

## The exceptional levels

At level 630 the signed index-two subgroups are exactly the three kernels of conductors 5, 21 and 105. Lean proves an unconditional complex gonality bound of 24 for each, 20 for $X_0(1050)$ and 24 for $X_0(1260)$. For the conductor-five kernel the compactified **complex curve has exactly 64 cusps**. The arithmetic level subgroup cuts out the same congruence subgroup in $\mathrm{SL}_2(\mathbf Z)$. [Character classification](ExceptionalCharacters.lean) · [Analytic cusp count](ExceptionalAnalyticCusps.lean) · [Congruence subgroup and gonality bounds](ExceptionalCongruence.lean)

On the conductor-five arithmetic special fibre at 11, Lean constructs 2,880 distinct supersingular geometric points fixed by squared Frobenius. The point-count bound is $122$ times the geometric gonality. Thus 49 additional distinct fixed boundary points suffice for gonality at least 25. Identifying the fixed residue-column labels with arithmetic cusp sections and comparing the resulting arithmetic bound with the exact complex quotient are the outstanding steps on this route. The trace computation records which of the other exceptional curves can be addressed by the same numerical test. [Supersingular sections](ExceptionalSupersingular.lean) · [Frobenius bound](ExceptionalSupersingularPrimeBound.lean) · [Boundary threshold](ExceptionalBoundaryThreshold.lean) · [Arithmetic cusp interface](ExceptionalSupersingularGonality.lean) · [Trace calculations and their scope](ExceptionalCounts.md)

## Reusing the proofs

The public FLT replay builds the divisor rigidity and Hecke correspondence slice through
`HeckeDivisor.lean` using the pinned Paper 60 dependencies and `GonalityDivisorUniqueness.lean`.
Follow the [FLT replay command](../ogg-port/README.md#replay) to check this slice and its consumers.

The complete audit also uses [Paper 63](https://github.com/F-Najman/formalization_papers/tree/d545bab9ba483111ef6fcb3ef2a490ae46e157b6/gonality-density). With Paper 60 already built, run the following from the `lean` directory. The script checks the two projects' Lean and TauCeti pins and combines the compiled TauCeti modules in a temporary directory. It leaves both dependency trees untouched.

```bash
git clone https://github.com/F-Najman/formalization_papers.git ../../formalization_papers
git -C ../../formalization_papers checkout --detach d545bab9ba483111ef6fcb3ef2a490ae46e157b6
(cd ../../formalization_papers/gonality-density && lake build)
python3 companions/gonality/verify-full.py ../../formalization_papers/gonality-density
```

For an existing built checkout at these pins, run just the last command with the actual path. It rebuilds the companion modules and checks every axiom report in [Audit.lean](Audit.lean). Add `-j N` to compile independent modules in parallel and `--work DIR` to keep the objects and reuse those that are up to date. With `--joint DIR` (the joint FLT objects) and `--corollaries`, as called by [replay-joint.sh](../ogg-port/replay-joint.sh), it continues through the FLT companion, the Section 8 trace families and Theorem 1.1 with its corollaries. Every axiom report printed by any module must use only the three standard axioms.

## Applying the estimates to automorphisms

[SectionSevenModularity](SectionSevenModularity.lean) imports [the full criterion above 200](SectionSevenAll.lean), [the order formulas and reduction of Theorem 1.1](SectionSevenReduction.lean) and [the §8 reduction to 170 specified pairs](SectionEightTraceResults.lean) with [61 sufficient trace inputs and one norm difference](SectionEightTraceFinal.lean). Every signed subgroup is covered above 200 in both models. See [proof map and replay instructions](../../notes/2026-12-16-individual-traces.md#verification). The standalone gonality audit stays independent of FLT.
