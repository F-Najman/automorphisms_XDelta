# Hecke characters and the CM dimension estimate

The working manuscript at `395e542` labels the three results `prop:hecke`, `lem:count` and `prop:cm_count`. The declarations below use the namespace `Paper60.CMBridgeWork.IdealCharacters` unless noted. They keep the existing [ideal characters and theta series](../Paper60/CMBridgeWork/CMThetaForms/Result.lean) and [CM subspace](../Paper60/CMBridgeWork/DimensionBridge/Result.lean). Earlier handoffs in those directories describe the inputs when those modules were written.

## What is proved

* [Lemma 6.2](../Paper60/CMBridgeWork/OddCharacterCount.lean), `lemma62_odd`. For a nonzero integral ideal 𝔣, use the modulus N = Norm(𝔣) and inflate ω to N. The character is odd and satisfies ξ((z)) = zω(z) on the integers prime to N. The local groups are finite residue unit groups at the p-parts of 𝔣. The finite character restricts to **ωₚ⁻¹**. Its conductor must be exact. The count equals the class number times the product of the local counts for D > 4 and is at most that product times the class number for D = 3, 4.
* [Arithmetic formula](../Paper60/CMBridgeWork/HeckeCharCount.lean), `lemma62` and `heckeCharCount`. For even χ at level N and each positive M dividing N, count primitive characters of infinity type σ with M = D Norm(𝔣) and induced nebentypus χ. This discharges the original [`BridgeAssembly.HeckeCharCount`](../Paper60/CMBridgeWork/BridgeAssembly/Result.lean) for an imaginary quadratic field of discriminant −D. [`thetaIndex_count`](../Paper60/CMBridgeWork/RibetBound.lean) counts characters with all allowed degeneracy shifts. The same exceptional-unit caveat applies.
* [Uniqueness in Proposition 6.1](../Paper60/CMBridgeWork/ThetaUniqueness.lean), `primitive_eq_of_coefficients_away`. Equality at primes and their squares outside any finite set determines the primitive character and its conductor for fixed K and σ. [`primitive_ext_away`](../Paper60/CMBridgeWork/CharacterMultiplicity.lean) recovers the conductor from the common finite part and detects the remaining class character on ideals prime to the excluded modulus. [`thetaSeries_count`](../Paper60/CMBridgeWork/RibetReduction.lean) therefore counts distinct positive-index Fourier coefficient sequences. `theta_nebentypus` proves the claimed character of any matching weight-two newform at the stated level.

The arithmetic proof [extends characters](../Paper60/CMBridgeWork/CharacterExtension.lean) into ℂˣ, [identifies the fibers](../Paper60/CMBridgeWork/ClassGroupFiber.lean) using ideal classes and proves [primitivity is exactness of the finite part](../Paper60/CMBridgeWork/PrimitiveFiber.lean). The [Chinese remainder theorem](../Paper60/CMBridgeWork/ExactCRT.lean) separates primes. [Local counting](../Paper60/CMBridgeWork/ExactLocalCount.lean) and the [quadratic splitting calculation](../Paper60/CMBridgeWork/QuadraticShapes.lean) evaluate the factors including p = 2. Extra units can only decrease the number of compatible finite characters. These arguments use ideals and finite quotients directly. No comparison of local topological character spaces with the finite quotients is required in these statements.

## What is still conditional

Two routes are available. Each uses `HasCMBy` in the existing sense that good inert prime coefficients vanish.

| Goal | Sufficient new input | Checked implication |
| --- | --- | --- |
| Upper bound in Proposition 6.3 | `RibetModulus`. For each such newform of level M, find a character of some modulus 𝔣 with D Norm(𝔣) dividing M and matching Euler factors outside a finite set. | [`cm_upper_of_modulus`](../Paper60/CMBridgeWork/RibetModulus.lean) and [`cm_inequality_gammaDelta_of_ribetModulus`](../Paper60/SectionSeven/Ribet.lean) for signed Δ at N > 200 outside [58 levels](../Paper60/Levels.lean). |
| Full `DimensionBridge.RibetHeckeCount` | [`ThetaGoodPrimes`](../Paper60/CMBridgeWork/RibetEuler.lean) gives a newform at the stated level with the theta coefficients at p and p² for every prime p away from that level. [`RibetUnramified`](../Paper60/CMBridgeWork/RibetModulus.lean) gives the converse match at almost all good primes for some nonzero modulus, with no bound on it. | [`ribetHeckeCount_of_goodPrimes`](../Paper60/CMBridgeWork/RibetEuler.lean) recovers the level and the bijection for counting. The equality for D > 4 then follows from `DimensionBridge.finrank_cmSubspaceBy_eq`. |

For a Galois proof, use [`matchesAway_iff_trace_det`](../Paper60/CMBridgeWork/RibetModulus.lean). It is enough to match the trace with the theta coefficient at p and the determinant pχ(p) with ε(p)ξ((p)). The finite excluded set may depend on the form. `MatchesAway.primitive` replaces a nonminimal modulus by a primitive conductor, enlarging the excluded set. [`MatchesAway.level_and_form`](../Paper60/CMBridgeWork/ThetaMultiplicity.lean) uses TauCeti strong multiplicity one, deriving nebentypus compatibility from the prime-square coefficient. For the upper bound [`index_le_thetaIndex`](../Paper60/CMBridgeWork/RibetBound.lean) maps a degeneracy image Vₐg to the pair (character, a). If J divides M and aM divides N, then aJ divides N. Strong multiplicity one recovers M and g, so the map is injective.

For Proposition 6.1 itself, [`ThetaModularity`](../Paper60/CMBridgeWork/RibetReduction.lean) with all Fourier coefficients and `RibetUnramified` suffice. The forward and converse existence proofs remain open. The cusp-space bound also needs a separate comparison with the CM part of the Jacobian for the automorphism argument.

## Other independent results

* [Residual trace certificates](../Paper60/SectionSeven/ResidualTrace.lean) cover 42 of the previous 107 full diamond quotients. The [invariant-subspace argument](../Paper60/SectionSeven/ResidualMatrix.lean) verifies Hecke action by a Sturm comparison and independence by a left inverse on Fourier coefficients. [`numericalAbove200_refined`](../Paper60/SectionSeven/ResidualCoverage.lean) and the gonality companion's [`sectionSeven_reduction_refined`](../companions/gonality/SectionSeven.lean) leave only the following 65 levels on the trace-or-gonality branch. The automorphism conclusion needs further arguments.

```text
201 202 203 205 206 207 209 211 215 217 218 219 221
223 226 229 233 237 238 241 242 244 247 250 254 257
258 259 263 265 267 268 269 271 274 277 278 281 283
287 289 292 293 294 296 298 301 302 307 311 313 314
317 318 319 323 331 337 347 349 353 359 366 402 438
```

* [Unramified covers](../Paper60/SectionEight/X1Covers.lean) at X₁(21), X₁(22), X₁(24) and X₁(30) have degrees 2, 5, 2 and 4. The double covers are over the specified intermediate quotients. The others are over X₀. [Descent](../Paper60/SectionEight/X1Descent.lean) counts 24 and 16 descending automorphisms at 21 and 24. Corollary 1.2 at each of these levels is equivalent to centrality of its deck involution. This centrality and the explicit square classes in the [function fields](../Paper60/SectionEight/X1Fields.lean) remain open.
* [Table 1](../Paper60/NearHurwitzWork/RefineHurwitz.lean) uses zero-based row indices. The full analytic orders are now restricted to {36, 72, 108, 144} in row 6 at level 28 and {108, 216, 324, 432} in row 27 at level 54. The excluded orders are 252 and 756.

## Replay

From `lean/` with the [pinned dependencies](../README.md#build-and-audit), use the following focused targets. The §7 application imports the full numerical scans.

```bash
lake build Paper60.CMBridgeWork.OddCharacterCount Paper60.CMBridgeWork.RibetEuler
lake build Paper60.SectionSeven.ResidualCoverage Paper60.SectionSeven.Ribet
lake build Paper60.SectionEight.X1Fields Paper60.SectionEight.X1Descent Paper60.NearHurwitzWork.RefineHurwitz
```

Use [the main and companion instructions](../README.md) for the full audits. To regenerate the trace files, run `python3 certificates/residual/generate.py` from `lean/` with SymPy installed. [The generator](../certificates/residual/generate.py) includes the data, overwrites 36 `ResidualSource*.lean` modules and `ResidualTrace.lean`, and is independent of Lean's check of the results.

The local verification used Lean 4.37.0-rc1, targeted Lake builds, then direct Lean checks of `Paper60/SectionSeven/Ribet.lean`, `Paper60.lean` and the main audit with cached unchanged scan modules. The main audit verified 715 axiom reports and the full gonality replay verified 130, all within `propext`, `Classical.choice`, `Quot.sound`. All 37 generated files were reproduced byte for byte. The list above was checked against the exported `openX0`.
