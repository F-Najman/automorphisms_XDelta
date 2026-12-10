# Gonality in §7 of the automorphisms paper

This companion covers the good-prime estimate on the complex curves used by paper 60 and the scan in Remark 7.3 of the working manuscript at `395e542`. Proposition 7.1(c) supplies the original 113-level list. The remark was added after the Hexagon v1 release. [Paper 60, v1](https://hexagonmath.org/2611.00443v1) · [Gonality paper, Theorem 1.2](https://hexagonmath.org/2611.01082v1)

For every positive level $N$, subgroup Δ containing −1 and prime $p$ away from $N$, `Paper60.GonalityBridge.goodPrime_gammaDelta` proves that the complex gonality of $X_\Delta(N)$ is at least

$$
\frac{p-1}{12(p^2+1)}\,[(\mathbf Z/N\mathbf Z)^\times:\Delta]\,\psi(N).
$$

The gonality is taken on the meromorphic function field of `Paper60.Analytic.Curve (gammaDelta N Δ)`, precisely the compactified quotient in the automorphisms project. The analytic quotient used in paper 63 is definitionally the same space. `gammaDelta_projective_index_eq` identifies its projective index with the displayed arithmetic factor. [Analytic theorem](AnalyticGonality.lean) · [Index calculation](DeltaIndex.lean)

For each of the 107 levels on the scan outside 510, 540, 570, 600, 630 and 840, `Paper60.GonalityBridge.scan_X0_strict` proves that the actual complex gonality of $X_0(N)$ exceeds $2(\ell+1)$, where ℓ is the least prime away from $N$. Changing the good prime while keeping that threshold fixed cannot clear any of the six remaining levels with this estimate. Reinstating the levels on the paper’s CM exception list leaves exactly 19. The computation certifies the list reduction. Proving the CM or modular-symbol tests at the retained levels is separate work. The good-prime estimate suffices for all 107 conclusions independently of the classical Abramovich bound. [Prime comparison and exact list](PrimeScan.lean)

## The large-level proof in the published paper

Write $i$ for the index of Δ in the unit group and ℓ for the least good prime. The companion proves the strict gonality threshold on the actual curve for all $N>500$ and $i\ge2$ except $(N,i)=(630,2)$. It also proves it for $N>200$, $N\ne210$, $i\ge4$, and at $N=210$ for $i\ge7$. For $X_0(N)$ above level 500, whenever the paper’s numerical Abramovich test is strict, the good-prime estimate gives the required geometric inequality except at $N=1050,1260$. Lean verifies the numerical difference between the estimates in these three cases. The geometric use of Abramovich’s bound in those cases is still an external input. [Analytic statements](LargeLevelGonality.lean) · [Large least good primes](LargePrime.lean) · [Small primes](SmallPrime.lean) · [The $X_0$ comparison](X0Large.lean)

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

The full gonality audit, including `Paper63AnalyticGonality` and the supersingular applications,
also needs the corresponding Paper 63 proof modules on the same pins. The Lean sources for the
Paper 60 side are here so the comparison can be replayed as those dependencies become available.
