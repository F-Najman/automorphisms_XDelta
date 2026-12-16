# Paper 60 · Lemma 3.1(b) and the finite-intersection trace formula

16 December 2026 · `codex/paper60-intersection-conductor` · based on `d21877e05a49` · manuscript `395e542`

Both proofs are complete in the FLT companion. The [joint theorem](../companions/gonality/SectionSevenModularity.lean) now proves modularity for every signed subgroup at every level above 200 outside the [58 levels in the CM calculation](../Paper60/Levels.lean). A signed subgroup contains −1. Membership in that list means only that the general CM estimate does not apply.

All endpoint names below are in `Paper60.OggPort`. The branch leaves the ordinary base and cover computations in the separate Opus checkout.

## Lemma 3.1(b)

Import [CheckConductorDescent](../companions/ogg-port/CheckConductorDescent.lean). Given a weight-two newform F and a Dirichlet character ψ, `primitiveTwist_conductor_and_kernel` assumes that both the level of F and `F.primitiveTwistLevel ψ` divide a common level N. It proves both that the conductor of ψ divides N and that the kernel of the mod-N cyclotomic character lies in the kernel of the Galois character of ψ. The proof works with arbitrary nebentypus and also for CM forms.

* [Localize the twist](../companions/ogg-port/CheckConductorLocalize.lean) at a prime q. Absorb the part away from q into the source newform.
* If the twisting conductor qʳ exceeds both level parts, compute the first Fourier coefficient after the Fricke involution in two ways. The [Gauss sum](../companions/ogg-port/CheckConductorFrickeSource.lean) makes it nonzero, of absolute value one when q is good. On the [oldform side](../companions/ogg-port/CheckConductorOldFricke.lean), the target level exponent j is smaller than r. The top degeneracy exponent 2r − j is greater than two for r ≥ 2, forcing vanishing. For r = 1 both forms are good at q and the coefficient has absolute value strictly below one.
* [Conductor.conductor_dvd](../companions/ogg-port/CheckConductorFricke.lean) combines the prime bounds. This argument avoids assuming any local Weil–Deligne comparison.

`exists_packets_strongTwistsFactor` supplies conductor control on the full primitive packet system. Under the numerical CM inequality on the weight-two cusp space, `fourierAut_corollary34` gives descent and diamond conjugation on the arithmetic Fourier field. `markedAnalyticHeckePicard_proposition35` and `analyticHeckePicard_proposition35` give the Hecke relation on the analytic Picard group for each prescribed lift. [CheckConductorDescentLifts](../companions/ogg-port/CheckConductorDescentLifts.lean) gives `proposition41c` and `proposition41c_analytic` under the CM and strict gonality tests.

## Proposition 4.1

For a good prime ℓ, let T be the Hecke action and B the product of the arithmetic diamond at ℓ with T in the Lean normalization. Let A denote the Tate action. For automorphisms u and v descending to a and b, the [single-trace theorem](../companions/ogg-port/CheckIntersectionSingle.lean) `heckeIntersectionNumber_add_crossTrace` proves, under finite incidence,

```text
I(u,v) + tr((A(a⁻¹) T) (A(b) B)) = 2(ℓ+1)².
```

Here I is the sum of [local analytic orders](../companions/ogg-port/CheckIntersectionLocal.lean) on the Hecke cover, computed from the product over a ramification-weighted fibre. [Grouping by the first coordinate](../companions/ogg-port/CheckIntersectionFibres.lean) gives positive integral multiplicities at the incident points. The proof includes ramified fibres.

1. Construct a [normalized differential with moving pole](../companions/ogg-port/CheckIntersectionCauchyKernel.lean) and analyze its [variation at the normalization points](../companions/ogg-port/CheckIntersectionMovingPole.lean).
2. Add the [two orientations](../companions/ogg-port/CheckIntersectionGlobal.lean) of the incidence differential. By the residue theorem the logarithmic terms count the local orders, the fixed poles contribute −2(ℓ+1)² and the corrections give the two differential traces. [CheckIntersectionComplete](../companions/ogg-port/CheckIntersectionComplete.lean) proves `heckeIntersectionNumber_add_differentialTrace` and `finiteHeckeIntersectionFormula`.
3. Compare [differential and Tate traces](../companions/ogg-port/CheckIntersectionProjections.lean). The [Weil pairing](../companions/ogg-port/CheckIntersectionWeil.lean) identifies the two cross traces. Cancel two over the rational Tate module and descend to the integral module before changing coefficients. This gives the single trace even in characteristic two.

Import [CheckIntersectionApplications](../companions/ogg-port/CheckIntersectionApplications.lean) for `proposition41a` and `proposition41a_analytic`. The hypotheses are the cusp-space CM bound and the strict norm inequality at a good prime. The marked identity holds at every prescribed lift.

## Large levels

After the joint build use `modular_above200_both` for the compact analytic curve and the arithmetic Fourier field. The point count and the strict trace test now cover both branches of the numerical alternative. This includes all eleven [previously outstanding intermediate pairs](2026-12-16-real-twists.md#large-levels). The separate squarefree X₀ results `squarefreeTop_modular_above200` and `squarefreeTop_analytic_modular_above200` have no excluded levels above 200.

## Next independent proofs

**Update.** [The positive adjoints, part (b) and the §5 criterion](2026-12-16-positive-adjoints.md) have since been proved. The list below records the earlier checkpoint.

* **Proposition 4.1(b)** still uses `proposition41b_of_adjoints`. Construct a common trace-preserving complex matrix realization in which B has Hermitian adjoint T and every automorphism has adjoint its inverse. The finite-intersection formula and conductor control are discharged.
* **CM and small levels.** Apply the checked comparisons to the remaining cases, including the levels excluded from the general CM estimate. The comparison of the cusp-space CM dimension with the CM factor of the Jacobian and the marked algebraic moduli comparison remain separate.
* The [subsequent integration](2026-12-16-bases-integration.md) includes the Opus work and the updated cost table.

## Replay

Lean 4.37.0-rc1, TauCeti `0f7badd622bd`, FLT `6e837e753555`. Run the [ordinary replay](../companions/ogg-port/README.md#replay) and the [gonality companion](../companions/gonality/README.md#reusing-the-proofs) first. Then run [replay-joint.sh](../companions/ogg-port/replay-joint.sh) with the prepared FLT and built Paper 63 checkouts. The ordinary replay builds the additional TauCeti imports and includes HeckeBidegree in the local dependency list.

This verification reused compiled dependencies. The main audit had 2,076 reports. The incremental FLT audit had 1,278 reports across 331 modules. The joint check had 913 across 263 modules, including 16 in SectionSevenModularity. These totals overlap. Only `propext`, `Classical.choice` and `Quot.sound` occurred. Separate Lean kernel replay succeeded on all 70 new ordinary modules, HeckeBidegree and SectionSevenModularity. The companion builds are independent of the main Lake umbrella.
