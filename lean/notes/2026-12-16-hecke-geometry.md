# General modularity tests and the point-count application

> Update later on 16 December. [The sign question and Lemma 3.1(a) are proved](2026-12-16-real-twists.md). The hypotheses below describe the earlier checkpoint. The current joint build uses `modular_above200_both` and the [new ranges](2026-12-16-real-twists.md#large-levels). The replay commands at the end remain applicable.

16 December 2026 · Paper 60 · manuscript `395e542` · based on `9210103`

## What can be applied now

[SectionSevenModularity](../companions/gonality/SectionSevenModularity.lean) proves that **every automorphism of squarefree X₀(N) is modular for N > 438 with N ≠ 510, 570**. The result holds on the compact analytic curve and on the arithmetic Fourier field over the algebraic closure of ℚ. The two exclusions concern the point-count estimate. Neither is asserted to have an exceptional automorphism.

Use `squarefreeTop_modular_above438` for the infinite family. The same proof covers **69 more squarefree levels between 13 and 438**. The kernel checks the exact filtered list `squarefreeTopSmall`, its length and absence of duplicates. Apply `squarefreeTop_modular_small` with membership in that list. These results use the good-prime bound from Paper 63 and the gonality argument. They require neither the finite-intersection trace formula nor the standalone Abramovich estimate.

The joint module also gives the following reductions. All names are in `Paper60.OggPort`.

| Theorem | Range | Hypotheses still needed |
| --- | --- | --- |
| `squarefreeTop_modular_above200` | Squarefree X₀, N > 200 | The finite-intersection formula at strict trace tests where the gonality inequality fails |
| `modular_above200` | Signed Δ, N > 200, outside `Levels.exactLevels` | `PacketCMUpperBound` and that intersection comparison |
| `modular_above200_of_pointCount` | Same, with `pointCountBound N Δ.index` | `PacketCMUpperBound` |
| `xOne_modular_above200` | X₁, N > 200, outside the 58 listed levels | `PacketCMUpperBound` |
| `modular_above200_of_excludeRealTwists` | Signed Δ, N > 200, outside the list, both realizations | `ExcludeRealTwists` and the intersection comparison only if the point count fails |
| `xOne_analytic_modular_above200` | X₁ in that range, compact analytic curve | `ExcludeRealTwists` |

The [two inputs](../companions/ogg-port/CheckLargeLevelTests.lean) are deliberately separate. For the first it suffices to bound the number of copies of primitive forms with a nontrivial quadratic Dirichlet self-twist **from above** by the dimension of `cmSubspaceDelta`. The bound counts lower levels with all degeneracy indices and counts each copy once even if several characters fix it. The intersection comparison concerns the two actual translates of the Hecke correspondence. The existing §7 numerical certificates and `Ribet.sectionSeven` supply the other inequalities. The identification with the paper's global marked moduli model remains separate.

## Matching the CM indices

* [CheckPacketCMIndex](../companions/ogg-port/CheckPacketCMIndex.lean) fixes one comparison of coefficient fields for all packets. `card_compatibleCMIndices_eq` identifies the dimension of the CM subspace at Δ with the number of triples (primitive level, degeneracy divisor, newform) in the CM index set.
* [CheckPacketCMCount](../companions/ogg-port/CheckPacketCMCount.lean) embeds the arithmetic copies into the classical indices. `packetCMUpperBound_of_excludeRealTwists` supplies the bound above. Its hypothesis `ExcludeRealTwists Δ` asks, for each compatible primitive form at a divisor of N and each positive fundamental discriminant d > 1, for an inert good prime outside any prescribed finite set at which the coefficient is nonzero.
* [CheckPacketCMBasis](../companions/ogg-port/CheckPacketCMBasis.lean) proves surjectivity using the rank-two coordinates and the doubled period comparison. For p away from N, `card_imaginaryTwistCopies_eq` proves exact equality with the CM dimension for the copies with an imaginary quadratic twist. This equality is independent of the real-twist question. The equivalences in `exists_strong_and_cm_equivs` preserve every good Hecke eigenvalue. They use `ExcludeRealTwists Δ` to identify the two summands.
* [CheckClassicalCMTrace](../companions/ogg-port/CheckClassicalCMTrace.lean) gives `classicalNorms_eq_packetNorms`, `proposition41b_classical` and `modular_of_classical_norm_difference`. The two sums use the original primitive coefficients, once per degeneracy divisor. `fourierAut_corollary34_classical` now accepts the numerical CM inequality on the actual cusp space, with the same real-twist hypothesis and conductor control between strong packets.

## Where the proof changed

1. **Galois representations.** [The finite-flat argument](../companions/ogg-port/CheckNebentypusInertia.lean) gets the cyclotomic determinant on inertia from split Frobenius values. For a stable line either the line or the quotient would be unramified there. [The split-prime argument](../companions/ogg-port/CheckNebentypusSpan.lean) then forces a trace q + 1, contrary to the strict eigenvalue bound. [Transfer through the Γ₁ model](../companions/ogg-port/CheckNebentypusAdic.lean) and [the native diamond convention](../companions/ogg-port/CheckNebentypusIrreducibility.lean) give `P.irreducible hp` for any primitive packet over the algebraic closure of ℚₚ at p away from the ambient level. This proves ordinary irreducibility. The stronger restriction statement is used only for the constituents without quadratic self-twists. Use `exists_primitiveCoordinates_allLevels` for simultaneous Galois and good Hecke coordinates.
2. **Multiplicities.** [The local threshold lemma](../companions/ogg-port/CheckFiberThreshold.lean) detects when a moving value occurs more than m times. [Analytic continuation](../companions/ogg-port/CheckCorrespondenceIncidence.lean) makes its minimum count generic. [Holomorphic sums over fibres](../companions/ogg-port/CheckCorrespondenceWeights.lean) extend the resulting comparison across the exceptional fibres. In particular `correspondence_divisor_of_infinite` gives an equality of weighted divisors for the specified pair of automorphisms, including ramification.
3. **Trace normalization.** [The integral matrices](../companions/ogg-port/CheckFullNormTrace.lean) and [the eigenbasis calculation](../companions/ogg-port/CheckFullNormEigen.lean) prove that the norm trace on Tate equals twice the full sum of squared eigenvalue norms. [The packet calculation](../companions/ogg-port/CheckFullNormPacket.lean) and [the trace difference](../companions/ogg-port/CheckFullNormStrong.lean) use the same complex embedding for both sums. The [invariance argument](../companions/ogg-port/CheckInvariantTateTrace.lean) permits any projection onto the strong part. Part (b) still assumes compatible adjoints for Hecke and automorphisms. [Averaging](../companions/ogg-port/CheckInvariantAverage.lean) gives an alternative estimate conditional on explicit quotient coordinates. Those coordinates have yet to be constructed on the actual quotient.
4. **Quantifiers.** [The three modularity tests](../companions/ogg-port/CheckAllLevelsCriterion.lean) need just one Frobenius lift. [The weighted identity](../companions/ogg-port/CheckWeightedTrace.lean) retains the positive diamond at the output. [Corollary 3.4 and all three correspondence identities](../companions/ogg-port/CheckAllLevelsLifts.lean) for every lift also use `StrongTwistsFactor`. The trace routes retain their intersection and adjoint hypotheses. Part (b) uses the strong sum minus the self-twisted sum, with no smallness condition. The identification with the paper's non-CM and CM sums now reduces to excluding real quadratic self-twists.

## Next independent proofs

* Prove `ExcludeRealTwists Δ`. This alone would give the point-count cases and the classical interpretation of both sums. The index and multiplicity comparison is complete.
* Establish `FiniteHeckeIntersectionFormula` in [CheckTraceModularity](../companions/ogg-port/CheckTraceModularity.lean). The finite-intersection branch needs the degree terms and both mixed traces. Generic multiplicity and passage to the ramified fibres are already handled.
* Finish conductor control for all lifts in Lemma 3.1(b). This is independent of the two modularity applications above. For part (b), either construct the compatible adjoints or supply the matrices in the averaging lemma.

### Possible approach to the sign question

This is a proof idea, still to be checked. For a real quadratic character χ of conductor m, work on the common kernel of the inert good Hecke operators outside the finite exceptional set. Project away coefficients divisible by bad primes (including all primes of the level, conductor and exceptional set) by rational averages of translations. The good-prime recurrences should force the remaining Fourier coefficients to be supported on χ(n) = 1. Compare the projected forms with their χ-weighted sum of translations by a/m on a common refinement of the level.

The key check is rationality on **both** period summands. For an even χ, the Gauss sum is real and the predicted scalar is the same on both summands. If both maps on the common kernel admit rational matrices and the projection is nonzero, this forces a rational scalar, contradicting the irrationality of the quadratic Gauss sum. Start with `exists_integral_goodOperator_matrices` in [CheckNewformMultiplicity](../companions/ogg-port/CheckNewformMultiplicity.lean) and inspect the period maps for the translations. A rational q-expansion alone would not justify rationality of the translated map.

Opus owns `Paper60/OpusBases/` and `certificates/opusbases/` on `claude/paper60-opus-bases`, starting from the same commit. Keep these out of the general comparison work until a separate integration.

## Replay

Lean 4.37.0-rc1, TauCeti `0f7badd622bd`, FLT `6e837e753555`. The ordinary incremental audit checked 1,034 axiom reports in 252 modules. The 24 changed or affected modules also passed kernel replay. The joint build checked 699 reports in its own closure of 196 modules, including 11 in the application, and replayed the application in the kernel. These counts overlap. Reports use at most `propext`, `Classical.choice` and `Quot.sound`. The checks reused built pinned dependencies and rebuilt the affected sources. The public scripts below describe the replay from prepared checkouts.

The ordinary [FLT runner](../companions/ogg-port/replay.sh) includes the [Γ₁ compatibility patch](../companions/ogg-port/flt-nebentypus-lean-4.37.patch). To replay the joint application, first follow the [FLT instructions](../README.md#flt-companion) and build [the Paper 63 dependency](../companions/gonality/README.md) at the indicated pins. From `lean` run

```bash
bash companions/ogg-port/replay-joint.sh ../../flt-paper60 ../../formalization_papers/gonality-density
```

[The joint preparation](../companions/ogg-port/prepare_joint.py) stages FLT sources under `.lake/paper60-joint` in the prepared FLT checkout. It renames colliding declarations in those sources and their references before recompilation. It leaves the original FLT, TauCeti and Paper 63 sources and ordinary objects untouched. The extra build is isolated because the full Paper 63 analytic estimate imports TauCeti files that duplicate names from the FLT development. Neither companion is imported into the main Paper 60 umbrella.
