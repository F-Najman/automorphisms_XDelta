# General Galois and geometric arguments in §§3–5

16 December 2026 · Paper 60 · manuscript `395e542` · local branch `codex/paper60-general-galois` based on `4af5973`

The strongest immediate application is [the squarefree X₀ criterion](../companions/ogg-port/CheckSquarefreeGonality.lean). If N is positive and squarefree, ℓ is a prime away from N and the complex gonality exceeds 2(ℓ+1), then every automorphism is modular. This is checked on the compact analytic curve and on the arithmetic Fourier field over the algebraic closure of ℚ for every embedding into ℂ. Riemann–Roch supplies the genus hypothesis. The same file gives the marked ramification-weighted correspondence for every cyclotomic lift in this case.

The general case has the inputs listed below. No numerical row of §8 is claimed here. The Opus queue works in a different checkout.

## What to import

All modules in the table are in the [FLT companion](../companions/ogg-port/README.md). Declarations are in `Paper60.OggPort` except for the indicated packet namespace and the local analytic arguments in `Paper60.MarkedHecke`.

| Application | Lean entry point | Inputs and scope |
|---|---|---|
| Primitive decomposition | [`exists_topPrimitiveCoordinates_allLevels`](../companions/ogg-port/CheckGeneralTateCoordinates.lean) | X₀ at every level, with auxiliary prime p away from N. For general Δ use `primitiveCoordinates_of_irreducible` with ordinary irreducibility. |
| Self-twist test | [`IntermediateTatePrimitivePacket.hasQuadraticSelfTwist_iff_hasQuadraticDirichletSelfTwist`](../companions/ogg-port/CheckSelfTwistComparison.lean) | Continuous coefficient map and irreducible primitive block. [Strong multiplicity one](../companions/ogg-port/CheckGeneralSelfTwistClassical.lean) gives an exact classical primitive twist from cofinite equality. |
| Character quotient | [`exists_heckePrimitiveJacobianRealization`](../companions/ogg-port/CheckGeneralTateSplitting.lean) | The actual scalar-extended Tate module of the intermediate Jacobian, with all old copies. The kernel consists of the copies irreducible on every open subgroup. Each self-twisted copy supplies two character coordinates after finite extension. |
| Proposition 3.2 | [`tate_invariance_and_diamond_on_nonCM`](../companions/ogg-port/CheckCorollary34.lean) and [`intermediateHeckeTate_proposition32c`](../companions/ogg-port/CheckGaloisHecke.lean) | Every prescribed lift with the twist factorization input. For an actual good Frobenius use `intermediateHeckeTate_on_strong_range` without conductor or size bounds. |
| Corollary 3.4 and Proposition 4.1(c) | [`fourierAut_corollary34_of_packets` and `proposition41c_of_packets`](../companions/ogg-port/CheckGeneralDescent.lean) | Ordinary irreducibility, `StrongTwistsFactor` and twice the number of self-twisted copies strictly below g−1. For (c) also a signed subgroup and strict gonality at the good prime. |
| Proposition 3.5 | [`markedAnalyticHeckePicard_at_frobenius`](../companions/ogg-port/CheckGaloisSquares.lean) | The Picard identity in the positive marked convention at each actual Frobenius under the size hypothesis. |
| The gonality branch | [`modular_of_few_classicalSelfTwists`](../companions/ogg-port/CheckClassicalGonality.lean) | Signed Δ, ordinary irreducibility, the classical self-twist bound, and strict gonality at one good prime. For arbitrary X₀ irreducibility is discharged and only nonsquarefree primitive levels can contribute. |
| The trace branches | [`analyticAut_modular_of_tate_trace` and `analyticAut_modular_of_tate_trace_difference`](../companions/ogg-port/CheckTraceModularity.lean) | Conditional on the finite-intersection trace formula, the respective numerical hypotheses, and the Tate realization. Part (b) uses a compatible Hermitian representation and a self-adjoint projection. |
| Geometric criterion | [`analyticAut_modular_of_infinite_hecke_intersection`](../companions/ogg-port/CheckHeckeCommonComponent.lean) | For every u, find v such that for infinitely many P there exists Q in the support of T(P) with vQ in the support of T(uP). This suffices at every good prime, including 2 and 3. |

## Why the shorter route works

For one fixed automorphism and one actual Galois element s we can work in a finite Galois extension where the automorphism is defined and the complementary quotient splits into characters. Schur's lemma on the remaining blocks gives twists factoring through this finite quotient. Determinants identify their squares at s with the diamond ratios. [The square relation](../companions/ogg-port/CheckGaloisSquares.lean) applies to s² itself. That suffices for Eichler–Shimura at s. The assertion for every lift of the same cyclotomic label still requires conductor control.

In the gonality case the weighted identity [descends from Picard to divisors](../companions/ogg-port/CheckMarkedCorrespondence.lean). Conjugating the output automorphism by the marking diamond gives the bare correspondence identity. [Choose a successor again](../companions/ogg-port/CheckMarkedCorrespondenceIteration.lean) for each new automorphism. The proof never needs the successors to come from a single prescribed list of cyclotomic lifts.

For the trace cases [the incidence argument](../companions/ogg-port/CheckCorrespondenceIncidence.lean) represents the local incidence condition by a polynomial along the first fibre. Its coefficients are holomorphic at branch values by Tau Ceti's `analyticAt_esymm_map_fiberMultiset`. On the compact connected source infinitely many coincidences imply incidence everywhere. Applying this also to the inverse pair gives equality of supports.

[Support identities alone](../companions/ogg-port/CheckMarkedHeckeCriterion.lean) recover both markings. The supports of the iterates at cusps have bounded size and those at interior points have unbounded size. From any interior lift z a sufficiently long diagonal branch approaches a cusp and ends outside the finite elliptic locus. Over its regular endpoint the branch has a local inverse. The first projection of this germ has multiplicity equal to the stabilizer order at z. The image germ belongs to a finite family of [matrix branches](../companions/ogg-port/CheckMarkedHeckeBranches.lean), so [the identity theorem and multiplicativity](../companions/ogg-port/CheckMarkedHeckeGerm.lean) imply divisibility by the stabilizer order at the image. The inverse gives equality. The existing orbifold lift finishes the proof. This bypasses the separately numbered descending-isogeny and multiplicity results.

## Trace normalization and remaining inputs

Let T be the standard operator and B the inverse diamond times T. B acts for the bare correspondence. Thus the relevant pair is X = Bu and Y = vB with v the ordinary Galois conjugate. Write E for any projector onto the strong part. The [Tate identity](../companions/ogg-port/CheckTateMixedTrace.lean) computes the sum M of the two cross traces.

$$
M + 2\operatorname{tr}(TB)
= 4\operatorname{tr}(TBE) +
\operatorname{tr}\big((X^\dagger+Y^\dagger)(X+Y)(1-E)\big).
$$

[The two trace formulas](../companions/ogg-port/CheckHeckePacketTrace.lean), `heckeNorm_trace_all` and `heckeNorm_trace_strong`, give twice the sum of the packet values
\(a_\ell^2\chi(\ell)^{-1}\) on the full module and the strong subspace respectively. Each old copy appears once in its sum. These are identities in the Tate coefficient field. The prime must be outside the chosen omitted set, which may be empty.

The formal adjoints here are u⁻¹T and Tv⁻¹. The algebraic identity uses only preservation of the strong part and equality of X and Y there. In a [compatible Hermitian realization](../companions/ogg-port/CheckTracePositivity.lean) with E self-adjoint, the last trace is the trace of a positive square by cyclicity. This gives the bound for part (b). Under the size hypothesis X = Y on the whole Tate module, so M = 2 tr(TB) directly.

1. Prove ordinary irreducibility for nontrivial nebentypus. Rule out positive-discriminant quadratic self-twists. For negative discriminants the [classical comparison](../companions/ogg-port/CheckGeneralSelfTwistClassical.lean) gives `HasCMBy`. Identify the packet count with the cusp-space count of §6, including degeneracy multiplicities.
2. Prove [`FiniteHeckeIntersectionFormula`](../companions/ogg-port/CheckTraceModularity.lean). In the finite case M plus twice the total local intersection multiplicity must equal 4(ℓ+1)². Match the arithmetic norm traces with the numerical cusp-space sums. For (b) construct the compatible Hermitian adjoints and projection. The resulting argument proves modularity via support. The full multiplicity identity of Proposition 4.1(a,b) would need a further argument.
3. For the every-lift form of the paper, establish [`StrongTwistsFactor`](../companions/ogg-port/CheckGeneralDescent.lean) for general packets. Keep the comparison between Fourier fields and the geometric marked moduli model explicit. The analytic conclusions do not identify a moduli scheme by themselves.

## Replay

From the Lean directory run the [FLT companion replay](../companions/ogg-port/README.md#replay) with a dedicated FLT checkout at the pinned revision.

```bash
bash companions/ogg-port/replay.sh PATH_TO_FLT
```

The companion audit discovers the files automatically. [The shared runner](../companions/gonality/verify.sh) prepares the extra Hecke iteration, cusp, growth and return modules. The main and full gonality umbrellas retain their known import conflict with FLT. Keep these endpoints in the companion.

The 16 December verification reused the prepared FLT and Paper 60 dependencies, rebuilt the shared Hecke prerequisites, and recompiled the changed companion modules and their affected clients. It checked **933 axiom reports in 226 modules**. Kernel replay with `leanchecker -v` covered the 26 changed Lean modules. All inspected endpoints use only `propext`, `Classical.choice` and `Quot.sound`. This was an incremental replay.
