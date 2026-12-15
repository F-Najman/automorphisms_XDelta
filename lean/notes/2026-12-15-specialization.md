# Good reduction in §8 and the squarefree X₀ case of §3

15 December 2026 · base `4133c26` · manuscript `395e542` · [handoff](../HANDOFF.md) · [status](../STATUS.md)

**Later checkpoint.** The [geometric proof map](2026-12-15-geometric-hecke.md) supersedes the proposed level-63 assignment and gives the [updated planning estimate](2026-12-15-geometric-hecke.md#planning-estimate).

## Specialization and the good model

Let N be positive, Δ any subgroup of the units modulo N and ℓ a prime not dividing N. Work with the Fourier function fields `ModularCurve.xHFunctionFieldBar N Δ` over the algebraic closure of ℚ and `ModularCurve.xHFunctionFieldC K N Δ` in characteristic ℓ. For analytic genus at least two, [`exists_geometric_specialization`](../companions/ogg-port/CheckGeometricSpecialization.lean) gives an injective homomorphism

$$
\operatorname{Aut}_{\overline{\mathbf Q}} F_{N,\Delta}
\hookrightarrow
\operatorname{Aut}_{\overline{\mathbf F}_\ell} F_{N,\Delta,\ell}.
$$

These groups act on function fields. Passing to the inverse pullback gives the usual covariant convention on curves. The proof does not need the stronger congruence ℓ ≡ 1 mod N used for the computations. The following declarations are in `Paper60.Specialization` unless otherwise indicated.

| Import | Result and reason to reuse it |
|---|---|
| [CheckGoodModels](../companions/ogg-port/CheckGoodModels.lean) | In `Paper60.OggPort.GoodReduction`, `models_nonempty` gives one smooth proper geometrically integral two-chart curve over the localization of ℤ at ℓ. Its two geometric fibres, cusp section, generic Galois action, abelian scheme and normalized Abel–Jacobi map share the same data. The construction works for every valuation above ℓ. `Models.lift_place`, `Models.lift_class` and `Models.chart_centres` specify the comparisons. |
| [CheckReductionUniqueness](../companions/ogg-port/CheckReductionUniqueness.lean) | `integers_eq` proves uniqueness of the valuation ring for two prolongations of full positive genus admitting full-degree parameters. If the rings differ, the genus inequality forces the sum of the two residual degrees of a common parameter to be strictly smaller than its generic degree. Invert each individual parameter if needed to make it integral at both valuations. Its other residue is constant. The sum now contradicts the pole-degree bound. |
| [CheckSpecializationAction](../companions/ogg-port/CheckSpecializationAction.lean) | `existsUnique_action_of_isGood` constructs the residue action. In positive genus `specialization` is an actual homomorphism. `specialization_place` and `specialization_pic0` intertwine it with FLT's place and divisor-class reductions. |
| [CheckSpecializationInjective](../companions/ogg-port/CheckSpecializationInjective.lean) | `genusFF_eq_analyticGenus` compares the two genus conventions through the Tate rank. `specialization_injective` uses prime-to-ℓ torsion injectivity and the fixed-rank bound. A kernel element fixes all of a Tate module of rank 2g, whereas a nonidentity automorphism fixes a subspace of rank at most g + 1. |
| [CheckGoodModelsAction](../companions/ogg-port/CheckGoodModelsAction.lean) | `Paper60.OggPort.GoodReduction.Models.integral_actions` compares the induced permutations on valuation-ring points of both the curve and the Jacobian with both fibre actions. This statement concerns integral points. Extension as morphisms of the integral schemes is a separate assertion. |
| [CheckGeometricSpecialization](../companions/ogg-port/CheckGeometricSpecialization.lean) | Transport on Laurent coefficients identifies the target over `AlgebraicClosure (ZMod ℓ)`. Use `geometric_aut_card_dvd` for divisibility or `geometric_aut_exhaustion` when the positive special-fibre count equals the order of a known subgroup. |

## Counting over finite fields

The other faithfulness input from §8 is now available in all characteristics. [CheckPlaceFaithful](../companions/ogg-port/CheckPlaceFaithful.lean) proves that a nonidentity automorphism moves a place outside any prescribed finite set. [CheckSpecialPicardFaithful](../companions/ogg-port/CheckSpecialPicardFaithful.lean) proves `faithful_on_pic0` over any algebraically closed field for a one-variable function field of genus at least two, and `special_fibre_faithful` on our geometric special fibre. If σ acts trivially on Pic⁰, fix P and choose successive new moved points Q. The principal divisors σQ − σP − Q + P give an extra independent function each time a pole Q is allowed. Riemann–Roch in large degree rules this out.

[CheckSpecialFrobeniusDescent](../companions/ogg-port/CheckSpecialFrobeniusDescent.lean) works with the power map on coefficients. `fixed_constants_card` gives exactly ℓⁿ fixed constants for n positive. `finite_field_coefficients` identifies the fixed subfield by its Laurent coefficients. If every geometric special-fibre automorphism commutes with the nth power of arithmetic Frobenius on Pic⁰, then `frobenius_commutes_of_pic0` gives commutation on functions. Restriction to the fixed Fourier field is faithful because the integral ratios generating the geometric field are fixed. `geometric_aut_exhaustion_of_frobenius` reduces equality with a given finite subgroup in characteristic zero to this commutation hypothesis and a covering list of the descended automorphisms of size at most the subgroup order.

**Next calculation.** At level 63 and ℓ = 127, [the characteristic-polynomial argument](../Paper60/Level63FrobeniusDescent.lean) already treats the ratio bound for n = 2. Supply the actual semisimple Frobenius realization, identify its polynomial and prove the required commutation on the special Picard group. The [general linear algebra](../Paper60/Level63LiftFrobenius.lean) applies to other rows. A certified comparison with the finite-field model and an exhaustive automorphism list are still required for a new count. The current total stays at 19 of 42 full analytic orders. The known level-63 count offers a test of this route.

## Squarefree twists and the Section 3 applications

1. [Two newforms](../companions/ogg-port/CheckTwoFormTwist.lean). `Paper60.CharacterHeckeWork.CMNext.not_cofinite_quadratic_twist_of_squarefree` excludes a primitive quadratic twist of conductor greater than one between two weight-two newforms of trivial nebentypus and squarefree levels, even with finitely many primes omitted. Their levels may be different. Applying the twist bound in both directions identifies the parts of the levels prime to the conductor. The Fricke calculation then gives a contradiction.
2. [One embedding](../companions/ogg-port/CheckTwoFormTwistSpecialization.lean). Compare both eigensystems with complex newforms using the same coefficient embedding. [CheckTwoFormTwistComplete](../companions/ogg-port/CheckTwoFormTwistComplete.lean) tracks the given Dirichlet character in the Frobenius traces. In `Paper60.OggPort`, `squarefreeTop_quadraticConductorBound` discharges the input left at `4133c26`. For p outside the level and included in the finite omission set, `exists_squarefreeTop_nonCMRealization` constructs the entire realization over the algebraic closure of the p-adics.
3. [Rigidity](../companions/ogg-port/CheckTwoFormTwistRigidity.lean). `squarefreeTop_twist_eq_one` excludes every nontrivial scalar twist between these packets. With p outside the level and in the omission set, `squarefreeTop_eq_of_restrictEquiv` identifies the labels of constituents equivalent on any open subgroup.
4. [Corollary 3.4 and Proposition 3.5](../companions/ogg-port/CheckTwoFormTwistSectionThree.lean). For squarefree X₀(M) with genus at least two, `squarefreeTop_fourierAut_corollary34` gives cyclotomic descent and diamond conjugation for every arithmetic Fourier-field automorphism. At any good Hecke prime and for any lift with the required cyclotomic image, the marked and coefficient-coordinate versions of Proposition 3.5 hold on the compact analytic Picard group. The general non-CM quotient, other diamond subgroups, repeated prime powers and the global comparison of the marked models remain open.

## Ogg sources and replay

[Ogg/CES main](https://github.com/erenup/ogg-ces-rational-torsion/tree/720a050918451cb8af34bba19b358ba8ee392a0d/lean) was rechecked at `720a05091845`. Its [model specialization](https://github.com/erenup/ogg-ces-rational-torsion/blob/720a050918451cb8af34bba19b358ba8ee392a0d/lean/ogg-ces/OggCES/GammaOneModelSpecialization.lean) and [torsion reduction](https://github.com/erenup/ogg-ces-rational-torsion/blob/720a050918451cb8af34bba19b358ba8ee392a0d/lean/ogg-ces/OggCES/GammaOneGoodReductionTorsion.lean) treat Γ₁. The common [FLT pin](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2) supplies the intermediate-level inputs. The [eighth compatibility patch](../companions/ogg-port/flt-specialization-lean-4.37.patch) changes two uses of the renamed `Finsupp.mapDomain_apply_of_injective` lemma. No upstream checkout was edited.

Use the [main and FLT replay commands](../README.md#flt-companion). The 15 December verification used cached dependencies, rebuilt the main import and checked 1,385 main reports. All 6,589 FLT sources in the dependency closure matched a fresh preparation. The companion audit compiled 163 modules in parallel, resuming after an interrupted process and checking all 642 reports. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`. The two companion targets also loaded together with `CheckRibetComplete`, `Paper60.Level63FrobeniusDescent`, `Paper60.SectionEight.PointCount` and `Paper60.MainStatement`. The full umbrella still has the [known import conflict](2026-12-15-ordinary.md#combining-imports).

## Planning estimate

These are rough remaining-work allowances on the historical paid-worker scale. The [previous written estimate](2026-12-15-ribet-irreducibility.md#planning-estimate) was $1,450. An intervening source review suggested $1,325–1,400 before these proofs. No separate paid run was launched.

| Remaining work | At 4133c26 | Low | High |
|---|---:|---:|---:|
| Numerical scans in Propositions 6.8 and 6.9 | $0 | $0 | $0 |
| Independent models and proofs | $100 | $100 | $100 |
| Galois action, Hecke and modularity in §§3–5 | $385 | $325 | $355 |
| CM dimensions and Hecke certificates in §§6–8 | $95 | $95 | $95 |
| Large-level assembly | $10 | $10 | $10 |
| Small-level bounds, specialization and descent | $380 | $340 | $360 |
| Geometric theorem, corollaries and audit | $80 | $80 | $80 |
| **Before Ogg comparisons** | **$1,050** | **$950** | **$1,000** |
| Remaining Ogg comparisons | $400 | $220 | $275 |
| **Total** | **$1,450** | **$1,170** | **$1,275** |

The Ogg reduction accounts for the shared model and specialization work. The small-level allowance changes only for the separate faithfulness and finite-field descent arguments. The change in §§3–5 covers the squarefree X₀ case. These estimates leave room for the marked comparison, general CM quotient and individual finite-field certificates. A standalone Abramovich proof remains outside the totals.
