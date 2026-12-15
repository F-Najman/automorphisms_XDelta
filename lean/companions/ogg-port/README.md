# Ogg dependencies for Paper 60


This companion ports selected proofs from the [FLT dependency pinned by Ogg/CES](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2). The build uses Paper 60’s Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4`. The FLT release uses Lean 4.33.1. The compatibility patches apply to a separate FLT checkout and preserve the statements of the exported theorems below. They also update FLT’s scoped-attribute utility for Lean 4.37’s environment logging API.

## Arithmetic automorphisms and Table 1

[Proof map](../../notes/2026-12-15-geometric-hecke.md) · [Group comparison](CheckLevel63HeckeComparison.lean) · [Proposition 9.1](CheckProposition91.lean) · [Five exceptional pairs](CheckFiveArithmetic.lean) · [Nineteen geometric orders](CheckTableOneGeometric.lean) · [Tate realization](CheckFourierTateRealization.lean) · [Conditional row 16](CheckRow16Realization.lean)

## Good reduction and specialization

[Proof map and exact scope](../../notes/2026-12-15-specialization.md). [CheckGoodModels](CheckGoodModels.lean) uses FLT's general abelian scheme and smooth proper models on one two-chart curve. [CheckGoodModelsAction](CheckGoodModelsAction.lean) identifies the generic and special actions on its integral points. [CheckGeometricSpecialization](CheckGeometricSpecialization.lean) gives an injection of function-field automorphism groups over the two algebraic closures at every prime away from the level, in genus at least two. [CheckSpecialPicardFaithful](CheckSpecialPicardFaithful.lean) proves faithfulness on the geometric special Jacobian. [CheckSpecialFrobeniusDescent](CheckSpecialFrobeniusDescent.lean) reduces a count over the fixed Fourier field to Picard commutation and an exhaustive list.

## Verified on the Paper 60 pin

| Check | Result |
|---|---|
| [CheckPullPush.lean](CheckPullPush.lean) | The native theorem `ModularCurve.JH.exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq` and its specialization to the canonical inclusion. The specialization constructs the diamond representatives and all inputs for every positive level and subgroup. It gives Galois-equivariant pullback and pushforward, their scalar composition, and the diamond averaging formula. |
| [CheckLevelGroup.lean](CheckLevelGroup.lean) | Identifies `CohCarrier.GammaH` with `Paper60.gammaDelta` and checks the inverse matrix-entry convention for diamond labels. |
| [CheckFoundations.lean](CheckFoundations.lean), [CheckPicardNorm.lean](CheckPicardNorm.lean), [CheckCoverWitnesses.lean](CheckCoverWitnesses.lean) | Checks `JH`, the Tate-module Galois action, norm equivariance, the deck fixed field, the canonical cover witnesses, and the comparison of q-expansion reduction with constant reduction. The construction hypotheses appear in each audit. |
| [CheckHeckeDiamondInputs.lean](CheckHeckeDiamondInputs.lean), [CheckHeckeNorm.lean](CheckHeckeNorm.lean) | Constructs the Hecke and diamond inputs on the intermediate Jacobian at every positive level and checks the q-expansion formula for the norm along the second map in the Hecke correspondence. |
| [CheckFrobenius.lean](CheckFrobenius.lean) | Proves the arithmetic Frobenius quadratic on the native Tate module of `JH` at a good prime distinct from the Tate prime. The specialization constructs the Hecke and diamond inputs. |
| [CheckGoodReduction.lean](CheckGoodReduction.lean) | Checks genus equality and the existence of the q-expansion reduction inputs at every prime away from the level. It proves injectivity on the full prime-to-residue-characteristic torsion subset of `JH`. |
| [CheckFrobeniusReduction.lean](CheckFrobeniusReduction.lean), [CheckFrobeniusPieces.lean](CheckFrobeniusPieces.lean) | Given the q-expansion reduction inputs, reducing arithmetic Galois Frobenius agrees with Frobenius pushforward. Frobenius pullback after pushforward acts by the residue characteristic given a finite transcendental generator. The native Hecke and diamond generators commute with the Galois action. |
| [CheckHeckeSpecialization.lean](CheckHeckeSpecialization.lean) | Checks the native specialization of the good-prime Hecke operator as Frobenius pushforward composed with diamond, plus Frobenius pullback, given the reduction inputs. |
| [CheckFrobeniusConditional.lean](CheckFrobeniusConditional.lean) | Proves the quadratic on the native Tate module at a prime away from the level, given genus equality between the generic and special Fourier function fields. The proof derives the reduction data and Hecke specialization. |
| [CheckReductionPrerequisites.lean](CheckReductionPrerequisites.lean), [CheckReductionInjectivity.lean](CheckReductionInjectivity.lean) | Checks the prime-to-residue-characteristic kernel theorem for constant reduction, and the criterion constructing the q-expansion reduction inputs from the degree bound and genus equality. Away from the level, genus equality supplies the reduction inputs and implies injectivity on the prime-to-ℓ m-torsion of `JH`. |

The audits report only `propext`, `Classical.choice` and `Quot.sound`.

## Analytic Hecke and Frobenius

The compact curve used in Paper 60 has the same complex function field as the FLT Fourier model. The equivalence is the Laurent expansion at infinity. At every good prime, for a subgroup containing $-1$, the two comparisons on degree-zero Picard groups identify the analytic Hecke action with the FLT transpose. The arithmetic comparison extends each place with ramification index one under the extension of constants and compares the ramification of both degeneracy maps. [Function fields](CheckAnalyticFieldComparison.lean) · [Analytic Picard action](CheckAnalyticPicard.lean) · [Arithmetic Picard conorm](CheckPicardCoefficientExtension.lean)

Write $D_\ell$ for the action of the diamond whose matrix has lower-right entry $\ell$ modulo the level. With the order of the degeneracy maps in the gonality companion, the arithmetic correspondence is $D_\ell^{-1}T_\ell^{\mathrm{FLT}}$. The complex diamond and its inverse are identified under the same comparison. [Arithmetic transpose](CheckHeckeTranspose.lean) · [Compact diamonds](CheckAnalyticDiamond.lean)

The Picard conorm is bijective on all positive-order torsion, so the comparison induces a $\mathbf Z_p$-linear equivalence on the entire analytic Tate module. For every good prime $\ell\ne p$, the actual analytic operator satisfies
$$
T_\ell^{\mathrm{an}} = F_\ell + \ell D_\ell^{-1} F_\ell^{-1}.
$$
Here $F_\ell$ is arithmetic Frobenius transported by that equivalence. The level-37 check uses $\ell=5$, $p=7$ and the matrix $\left(\begin{smallmatrix}15 & 2 \\ 37 & 5\end{smallmatrix}\right)$. The unit $5$ is outside the subgroup $\Delta_{37}$. [Torsion descent](CheckPicardTorsionExtension.lean) · [General theorem](CheckAnalyticFrobenius.lean) · [Level-37 specialization](CheckLevel37AnalyticFrobenius.lean)

## The twisted Hecke identity

The coefficient Galois action intertwines the actual analytic Tate actions of biholomorphisms whose pullbacks descend to conjugate arithmetic Fourier-field automorphisms. Both Galois directions are checked. The identity on curve points for the inverse diamond induces the corresponding identity on Tate. [Galois and diamond covariance](CheckAnalyticGaloisConjugation.lean)

The two composites in Proposition 3.5 are realized as finite correspondences on the same pair of complex Fourier fields, by precomposing one of the two function-field maps with an automorphism. Under the Abel–Jacobi comparison their Picard actions are induced by linear maps on a common period quotient. The full period lattice makes equality on Tate detect equality of these geometric Picard actions. [Composing correspondences](CheckPicardCorrespondenceComposition.lean) · [Faithfulness](CheckTateFaithfulness.lean)

`analyticHeckePicard_twisted_of_geometricConjugation` gives the Picard identity under the arithmetic descent of the original and both conjugate pullbacks and the corresponding inverse-diamond identity on the curve. `analyticHeckePointDivisor_twisted_of_tate` connects it to the existing gonality conclusion for the weighted Hecke point divisors. [Propositions 3.5 and 4.1(c)](CheckTwistedHecke.lean)

## Corollary 3.4 and the marked normalization

The cyclotomic character gives the restriction of good-prime arithmetic Frobenius to $K=\mathbf Q(\zeta_N)$. Every geometric Fourier-field automorphism has a finite Galois field of definition. Invariance under the cyclotomic kernel gives an actual $K$-automorphism with the prescribed pullback after scalar extension, and the conjugate depends only on the cyclotomic restriction. [Cyclotomic descent](CheckCyclotomicDescent.lean) · [Finite field of definition](CheckFiniteFourierDefinition.lean) · [Lift independence](CheckCyclotomicDiamondTwist.lean)

On the coefficient-extended arithmetic Jacobian Tate module a nonidentity automorphism fixes a subspace of rank at most $g+1$. The proof computes the fixed rank on the complex period lattice, applies the quotient-genus bound to regular differentials and transports it back through the Picard conorm. With $g-g_{\mathrm{CM}}$ two-dimensional summands, condition (CM) gives a detecting subspace. The assembly proves effective descent and positive diamond conjugation under the `NonCMJacobianRealization` input. It applies the restricted representation argument to an actual finite Galois field of definition enlarged until the CM quotient splits into characters. [Fixed-rank bound](CheckArithmeticNonCMFaithfulness.lean) · [Genus comparison](CheckFourierGenus.lean) · [Newform input](CheckCorollary34.lean) · [Corollary 3.4 assembly](CheckSectionThreeCM.lean)

The positive geometric diamond has the inverse label on pullbacks. On the marked complex torus it multiplies the marking by the lower-right entry. Postcomposing an interior Hecke arrow with the positive diamond at $\ell$ gives the marked cyclic-isogeny arrow. Fricke conjugates coefficient Galois globally to the action $D_{\chi_N(s)}G_s$ on the Fourier field, where $D$ on the field is `arithmeticDiamond`. The two statements keep the curve pushforward and field pullback orders explicit. [Toric arrows](CheckPaper60DiamondNormalization.lean) · [Diamond pullbacks](CheckDiamondDescent.lean) · [Fricke comparison](CheckFrickeCyclotomicDescent.lean) · [Fricke marking](CheckFrickeToricMarking.lean)

For the resulting defined normalization on the compact curve, write $\widetilde T_\ell=D_\ell T_\ell^{\mathrm{an}}$ and $\widetilde F_\ell=D_\ell F_\ell$, where $D_\ell$ is the geometric diamond on Tate. Lean proves $\widetilde T_\ell=\widetilde F_\ell+\ell D_\ell\widetilde F_\ell^{-1}$. The square-lift formula then gives the twisted Picard identity with the conjugate under the corresponding cyclotomic twist, using actual analytifications of the arithmetic pullbacks and Tate faithfulness. [Marked Tate operators](CheckMarkedAnalyticFrobenius.lean) · [Twisted Galois action on Tate](CheckCyclotomicAnalyticTate.lean) · [Analytic realizations](CheckAnalyticAutRealization.lean) · [Marked Picard identity](CheckCorollary34Hecke.lean) · [Proposition 3.5 assembly](CheckSectionThreeCM.lean)

## FLT newform interfaces

The [newform import audit](CheckFLTNewformImports.lean) checks the three main upstream interfaces and their newform and rank-two basis prerequisites at their original statements.

| FLT declaration | What it supplies |
|---|---|
| `CohCarrier.exists_eichlerShimura_H1_gammaH` | Identifies the parabolic subspace of weight-two cohomology with two copies of the cusp space, compatibly with good-prime Hecke, bad-prime Hecke, and diamond operators. |
| `ModularCurve.exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf` | Identifies the actual intermediate Jacobian Tate module with the scalar extension of the period lattice. Its intertwining law uses period functionals for parabolic classes and the good-prime Hecke and diamond inputs already constructed in this companion. |
| `ModularCurve.exists_galoisRepAdic_charpoly_frobenius_of_heckeDiamondChar_tateModule_quotient` | Gives a rank-two Galois-equivariant quotient of the actual Tate module of $J_1(M)$ from a rational Hecke-algebra character and a coefficient DVR. It gives the Frobenius characteristic polynomial under the stated Hecke and inverse-diamond eigenvalue conditions. |

The initial replay of these three interfaces finished with zero failures across 3,155 FLT modules. The follow-on [newform patch](flt-newform-lean-4.37.patch) preserves all three public theorem types. Upgrading a clean copy of the previous port reproduced every source file in the combined closure.

The same import closure supplies an explicit complex cusp-space basis indexed by primitive forms and divisors of the level ratio, a rank-two basis over the complex parabolic Hecke algebra, and a rank-two basis of the rational intermediate Tate module over its Hecke algebra. These comparisons supply the classical multiplicities and the arithmetic Hecke-module freeness. The arithmetic comparison below identifies the occurring eigenvalue systems with primitive forms and preserves the native Galois action on each simultaneous eigenspace.

## Arithmetic Hecke and diamond comparison

The good-prime Hecke and diamond operators on the rational Tate module and on the complex cusp space satisfy the same polynomial relations over $\mathbb Z$. The proof compares both actions with the same integral parabolic matrices, using a transpose on the Tate side. The resulting comparison identifies any character of the actual rational Tate Hecke algebra, on the included good primes and diamond units, with the eigenvalues of a normalized primitive form of level dividing $M$ whose nebentypus is trivial on $H$. It gives a homomorphism from the ring of the selected complex eigenvalues to the target field. [Hecke character comparison](CheckFLTNewformHeckeCharacters.lean)

Each native Hecke or diamond generator has a common integral monic annihilator. The primitive degeneracy basis gives complex semisimplicity, and the integral relations transfer semisimplicity to the arithmetic operator. The commuting arithmetic operators therefore split simultaneously over algebraically closed characteristic-zero coefficients. The resulting finite direct sum is equivariant for the native Galois action. Every occurring eigenvalue system is realized by a primitive form, through a ring map defined on the selected eigenvalues. [Arithmetic eigenspace decomposition and primitive-form identification](CheckIntermediateTateEigenforms.lean) · [Classical semisimplicity](CheckClassicalHeckeSemisimplicity.lean) · [Transfer through integral relations](CheckHeckePolynomialSemisimple.lean)

For any primitive form of level $L∣ M$ whose character is trivial on $H$, every characteristic-zero specialization of its good Hecke and diamond values occurs on the intermediate Jacobian Tate module. Over the coefficient field the block has dimension $2\,\#\{d:d\mid M/L\}$. The comparison uses a doubled classical degeneracy basis and the transposed integral matrices in the Tate action. Strong multiplicity one distinguishes the primitive forms even after omitting finitely many primes. At $M=L$, any rank-two Galois quotient with the same native eigenvalues restricts to an isomorphism on this block. [Exact multiplicities](CheckNewformMultiplicity.lean) · [Quotient comparison](CheckNewformQuotient.lean)

The canonical field inclusion for $X_1(M)\to X_H(M)$ is finite and has the fundamental identity and norm formula. Its pullback on degree-zero divisor classes intertwines the good-prime Hecke and diamond operators. At any positive level and over a characteristic-zero coefficient field over $\mathbb Z_p$, canonical pullback identifies the intermediate Jacobian Tate module with the $H$-diamond invariants of the $X_1(M)$ Jacobian Tate module, equivariantly for Galois, good-prime Hecke, and diamonds. [Field inclusion and operators](CheckIntermediateJacobianHeckePullback.lean) · [Tate equivalence](CheckIntermediateTateInvariants.lean)

Given a simultaneous decomposition at level $X_1(M)$, the Tate equivalence keeps exactly the summands whose diamond character is trivial on $H$. It carries their Galois action, good-prime Hecke eigenvalues and the inverse diamond label appearing in `NonCMJacobianRealization`. The general simultaneous-eigenspace assembly deduces a Galois-equivariant direct sum when the specified systems of eigenvalues span. A basis of simultaneous eigenvectors supplies the spanning assertion, including when several basis vectors have the same eigenvalue system. [Selection of summands](CheckIntermediateTateSummands.lean) · [Eigenspace assembly](CheckHeckeEigenspaceAssembly.lean)

## Rank-two representations and oldforms

For each primitive form the actual intermediate Jacobian has a rank-two Tate quotient with characteristic polynomial $X^2-a_\ell X+\ell\varepsilon(\ell)$ at good arithmetic Frobenius, in the manuscript’s normalization. The determinant uses the cyclotomic character times the positive geometric diamond eigenvalue. The native FLT operators give the positive diamond at the inverse label. The complex and arithmetic coefficient comparisons use this convention throughout. [Primitive quotient](CheckPrimitiveNewformRepresentationConjugate.lean) · [Ambient diamond determinant](CheckOldformArithmeticDecomposition.lean)

At level $M$ the arithmetic eigenspace uses the same coefficient ring as its primitive block at level $L$ after omitting the primes dividing $M$. The Frobenius quadratic and Chebotarev yield exactly one copy of the primitive representation for each divisor of $M/L$ when the primitive block is irreducible. If $M/L$ is squarefree and coprime to $L$, the geometric degeneracy maps give the same number of copies without an irreducibility hypothesis. This geometric comparison includes the canonical pullbacks through the intermediate Jacobians. [Coefficient specialization](CheckOldformPacketSpecialization.lean) · [General copies](CheckGoodFrobeniusDensity.lean) · [Geometric copies](CheckOldformTateSquarefree.lean) · [Full Tate coordinates](CheckOldformTateDecomposition.lean)

FLT primitive forms and Tau Ceti newforms at the same level have the same underlying cusp form and nebentypus. A classical primitive Dirichlet twist whose Galois character is trivial on the subgroup gives the restriction equivalence in Lemma 3.1(a), under ordinary irreducibility of the source and compatible specializations. Conversely, equivalence on an open normal subgroup with irreducible source restriction gives the exact primitive Dirichlet twist for the classically normalized Tate blocks under the paper’s common coefficient-field isomorphism. Continuous finite-order Galois characters descend to a primitive Dirichlet character at their conductor, with matching values at good arithmetic Frobenius. The conductor bound gives the kernel inclusion in this same normalization. The odd-order case applies directly. [Newform comparison](CheckPrimitiveNewformRepresentationTauCetiReverse.lean) · [Twist comparison](CheckPrimitiveNewformRepresentationTauCetiTwist.lean) · [Converse](CheckPrimitiveDirichletTwistConverse.lean) · [Galois character and conductor](CheckGaloisCharacterCyclotomicConductor.lean) · [Conductor bound and kernel](CheckDirichletTwistConductorAttachment.lean)

For CM forms, vanishing of the primitive Fourier coefficients at good inert primes gives the quadratic Galois self-twist and character coordinates on its kernel, provided the primitive block is irreducible. The character coordinates for a finite set of such blocks exist over one finite Galois extension. For every primitive packet the projective trace has infinite range. Ordinary irreducibility and exclusion of nontrivial continuous quadratic self-twists together give irreducibility on all open subgroups. The squarefree trivial-nebentypus Fricke argument excludes all such self-twists on the arithmetic primitive block. [Ribet irreducibility](CheckPrimitiveIrreducibilityComplete.lean) supplies the upstream theorem for trivial nebentypus when the Tate prime does not divide the primitive level. [CM characters](CheckPrimitiveNewformRepresentationCMCharacter.lean) · [CM quotient assembly](CheckPrimitiveNewformRepresentationCMAssembly.lean) · [Restriction](CheckPrimitiveIrreducibilityProjectiveTrace.lean) · [Squarefree restriction](CheckSquarefreeTateRestriction.lean) · [Ribet reduction](CheckPrimitiveIrreducibilityRibet.lean)

At squarefree ambient level the geometric comparisons give simultaneous Galois, Hecke and diamond coordinates for the entire Tate module. On the full diamond quotient all the corresponding classical primitive forms have trivial nebentypus and no CM. For a good Tate prime, restriction irreducibility now holds on every open subgroup. The [two-form twist obstruction](CheckTwoFormTwistComplete.lean) proves conductor divisibility and supplies the realization with an empty CM quotient. [Rigidity](CheckTwoFormTwistRigidity.lean) gives inequivalence of distinct blocks on every open subgroup. [The Section 3 applications](CheckTwoFormTwistSectionThree.lean) give Corollary 3.4 on the arithmetic Fourier model and the marked and unmarked Proposition 3.5 identities on analytic Picard groups for squarefree X₀ in genus at least two. Independently of squarefreeness, the exact arithmetic Tate rank is twice the analytic genus. A surjective CM projection of rank $2g_{\mathrm{CM}}$ therefore determines the dimension of the non-CM part used by Corollary 3.4 and Proposition 3.5. [Squarefree coordinates and CM vanishing](CheckSquarefreeFullTateDecomposition.lean) · [Non-CM realization](CheckSquarefreeNonCMRealization.lean) · [Exact rank](CheckArithmeticTateGenusRank.lean) · [Rank-nullity in Section 3](CheckSectionThreeCMRank.lean)

## CM restriction and inertia

[CheckRibetTate](CheckRibetTate.lean) constructs the continuous character of the quadratic subgroup from the actual CM newform. [Inertia](CheckRibetInertia.lean) and [vanishing](CheckRibetVanishing.lean) control the discriminant and give unconditional CM vanishing at levels supported on primes congruent to 1 modulo 4. The [inertia patch](flt-inertia-lean-4.37.patch) changes one Mathlib lemma name to `isCyclic_of_injective_ringHom` in the proof of the restriction of inertia to a number field.

[Consistent Frobenius labels](CheckRibetFrobenius.lean), [fixed tame exponents](CheckRibetUniform.lean) and the [bounded ray criterion](CheckRibetEquivalence.lean) are checked. For p > N² the conductor away from p is already determined at residual precision. A [single residual-field bound](CheckRibetResidual.lean) together with unramifiedness at the opposite prime suffices.

[CheckRibetComplete](CheckRibetComplete.lean) proves the ordinary split-prime input, the Hecke–Ribet correspondence of Proposition 6.1, the CM dimension formula of Proposition 6.3, and the general CM inequality for Section 7 outside the 58 exceptions. [The proof map](../../notes/2026-12-15-ordinary.md) explains the varying-prime norm argument, the comparison of the FLT ordinary line with the Tate representation and exact newness for repeated prime powers.

## Replay

Run `bash companions/ogg-port/replay.sh PATH_TO_FLT` from the Lean project. `PATH_TO_FLT`
should be a dedicated checkout pinned to FLT `6e837e75355538c7f80bab5b956861e86c4eacc2`.
See the [checkout and command](../../README.md#flt-companion). The runner builds Paper 60 and the
Tau Ceti modules imported by the companion, applies the nine local FLT patches, and checks
the companion modules in dependency order. The [arithmetic oldforms patch](flt-arithmetic-oldforms-lean-4.37.patch)
updates the pinned Chebotarev, Tate continuity and degeneracy dependencies for Lean 4.37. A checked copy of the Paper 63 divisor rigidity lemma
supplies the Hecke companion input.

The [ordinary-line patch](flt-ordinary-lean-4.37.patch) adapts the additional geometry and Hecke modules for primitive forms of arbitrary nebentypus. The [Ribet patch](flt-ribet-lean-4.37.patch) supplies the weight-two Γ₀ irreducibility dependencies and disambiguates three names shared with Tau Ceti. The [specialization patch](flt-specialization-lean-4.37.patch) updates two uses of the Mathlib lemma for an injective map on finitely supported functions. The [special Tate patch](flt-special-tate-lean-4.37.patch) updates 24 solution files for the fixed-space and torsion comparisons. The compatibility patches adapt source from the pinned FLT repository. [FLT Apache 2.0 license](FLT-LICENSE)

The dependency replay uses a larger Lean thread stack. Its module logs are under
`PATH_TO_FLT/.lake/ogg-port-logs`. The companion audit writes objects and logs in
`PATH_TO_FLT/.lake/paper60-companion-audit`. For focused work use that directory and the
FLT build path `PATH_TO_FLT/.lake/paper60-flt/lib/lean`, followed by the pinned packages on
`LEAN_PATH`, and run the check through `companions/gonality/verify.sh -- lean` as in `replay.sh`.

The combined 15 December replay checked 6,749 FLT dependency modules with cached objects, and all their sources matched a fresh preparation. The companion audit passed **807 axiom reports across 193 modules**.


Use the [tested import list](../../notes/2026-12-15-ordinary.md#combining-imports) when combining these results with Paper 60. The full umbrella and the full gonality companion each bring in a Tau Ceti definition that conflicts with FLT's `WeierstrassCurve.invar`.

## Remaining comparisons

Beyond squarefree X₀, the construction of `NonCMJacobianRealization` needs ordinary irreducibility beyond the trivial-nebentypus case proved here, exclusion of quadratic self-twists for the general non-CM family, and a conductor bound for twists between the actual arithmetic blocks. Paper 60’s local conductor theorem gives the bound from `HasLocalNewformTwistRealization`, which supplies compatible Weil–Deligne realizations and identifies their conductor exponents with the original and twisted primitive levels. [Local conductor input](../../Paper60/SectionThreeNewformConductors.lean) It also needs the rank and identification of the selected CM quotient to apply condition (CM). [Input structure](CheckCorollary34.lean)

A global equivariant comparison of the Fricke-twisted Fourier curve with the marked moduli model, and a global identification of the marked weighted Hecke correspondence, also remain open. The checked specialization acts on the function fields and on valuation-ring points. Extension of automorphisms as morphisms of integral schemes is a separate question.
