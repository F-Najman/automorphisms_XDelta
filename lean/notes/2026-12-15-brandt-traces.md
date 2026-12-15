# Residual X₀ trace certificates from quaternionic theta series

15 December 2026 · branch `claude/paper60-x1-30` · Claude Opus 5.5 (orchestrator) with three Claude Opus 5.5 workers

## Result

[`numericalAbove200_brandt`](../Paper60/SectionSeven/Brandt/Coverage.lean) reduces the residual alternative above
level 200 from the 40 full diamond quotients in `outstandingX0` to the four levels in `finalX0 = [221, 247, 250, 289]`.
The other 36 levels get `HasStrictTrace N` (`brandtTrace`): for a good prime ℓ,
(ℓ+1)² < Re tr(T_ℓ² | S₂(Γ₀(N))), and by Codex's transfer this holds on every intermediate curve.
`#print axioms` for every endpoint gives only `propext`, `Classical.choice` and `Quot.sound`.

## Method

The cusp forms come from definite quaternion algebras instead of eta quotients. This is Eichler's basis problem in
weight two, but Lean never uses Eichler's theorem: independence and the Hecke relation are checked on coefficients.

1. For a prime M | N, take the maximal order of the quaternion algebra ramified at M and ∞. For pairs of right ideal
   classes, the lattices I·J̄ with norm form scaled by 1/(N(I)N(J)) are even quaternary lattices of determinant M² and
   level M. [Tau Ceti's Hecke–Schoeneberg theorem](../Paper60/SectionSeven/Brandt/GramTheta.lean) makes each theta series a
   weight-two form on Γ₀(M) with trivial character. Its coefficients count integer vectors, `PrimeGram.coeff_thetaForm`.
2. [Shell counts](../Paper60/SectionSeven/Brandt/Shell.lean) are certified by kernel evaluation over a box. The box is
   justified by Cauchy–Schwarz with an adjugate `H = M·G⁻¹` and an exact `LDLᵀ` certificate (`box_of_cert`,
   `psd_of_ldl`, `card_shell_eq`). Each point costs two integer additions.
3. [Differences](../Paper60/SectionSeven/Brandt/ThetaCusp.lean) θ₁ − θ₂ of lattices with equal covolume are cusp forms
   at prime level. At ∞ both constant terms are 1. At 0, Tau Ceti's inversion law gives the same constant
   (−i)²/covol for both. Every other cusp is Γ₀(M)·S·Tʲ.
4. g + 1 lattices are chosen whose differences are independent (g = dim S₂(Γ₀(M))). The matrix of T_ℓ on them has a
   denominator d. [`RationalTrace`](../Paper60/SectionSeven/Brandt/RationalTrace.lean) extends Codex's certificate
   (`hecke_eq_of_jet`, `trace_ge_matrix`, `strictTrace_of_degeneracy`) to `A / d`. The condition becomes
   (ℓ+1)²·d² < tr((degeneracy A)²).
5. Degeneracy maps carry the family to level N with k = d(N/M) copies. Independence there is certified by an integer
   left inverse, as in Codex's eta certificates.

Data and generators are in [scripts/brandt](../scripts/brandt): `gen_data.sage N M ℓ` writes `cert_N.json` (Sage
`BrandtModule`, LLL-reduced Gram matrices, exact certificates), and `gen_lean.py` and `gen_coverage.py` write the Lean
files. `coverage.sage`, `plan.sage` and `rest.sage` record how the levels were chosen. The trace values agree with
modular symbols.

## The four remaining levels

- **221 and 247** need forms new at the composite level (13·17, 13·19). The Brandt module of an Eichler order of level
  13 in the algebra ramified at 17 or 19 supplies them (traces 53 and 59 against (2+1)² = 9). The missing Lean step is
  the cusp condition at the cusps 1/p and 1/q of Γ₀(pq). Tau Ceti's
  `thetaSeries_slash_apply_eq_tsum_gaussSumTwisted` reduces it to equality of the Gauss sums G_L(a, c) of lattices in
  the same genus.
- **250 and 289** need non-squarefree level (125 or 289). This method does not reach them: Pizer orders, eta quotients,
  or the trace formula would be needed.

## Verification

Each `Level<N>.lean` compiles with `lake env lean` under a 20 GB cap, in 13 to 300 s (the log is
`scripts/brandt/logs/summary.txt`, which omits 205). `lake build Paper60.SectionSeven.Brandt.Coverage` then built all
36 levels and the coverage theorem: 22,472 jobs in 36 minutes, log `scripts/brandt/logs/coverage_build.log`. A
focused `#print axioms` run over 48 endpoints (the shared lemmas, the 36 level certificates, `brandtTrace`,
`finalX0_eq`, `numericalAbove200_brandt` and the X₁(30) descent results) gave only the three standard axioms. Shared modules: `Brandt.Shell` (Mathlib only), `Brandt.GramTheta`,
`Brandt.ThetaCusp`, `Brandt.RationalTrace` and `Brandt.Family`. No Tau Ceti module was rebuilt. Only Tau Ceti modules
with existing `.olean` files are imported.
