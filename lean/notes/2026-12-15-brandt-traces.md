# Residual X₀ trace certificates from quaternionic theta series

15 December 2026 · branch `claude/paper60-x1-30` · Claude Opus 5.5 (orchestrator) with three Claude Opus 5.5 workers

## Result

[`numericalAbove200_complete`](../Paper60/SectionSeven/Brandt/Coverage.lean) closes the residual alternative above
level 200:

```lean
theorem numericalAbove200_complete {n i : ℕ} (hn : 200 < n) (hi : 1 ≤ i) :
    pointCountBound n i ∨ HasStrictTrace n
```

All 40 full diamond quotients in `outstandingX0` get `HasStrictTrace N` (`brandtTrace`, `finalX0_eq : finalX0 = []`).
That is, for a good prime ℓ, (ℓ+1)² < Re tr(T_ℓ² | S₂(Γ₀(N))), and by Codex's transfer this holds on every intermediate
curve. `#print axioms` for every endpoint gives only `propext`, `Classical.choice` and `Quot.sound`.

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

This settles 36 levels. Generators: `gen_data.sage N M ℓ` writes `cert_N.json` (Sage `BrandtModule`, LLL-reduced Gram
matrices, exact certificates), and `gen_lean.py` writes `Level<N>.lean`. `coverage.sage`, `plan.sage` and `rest.sage`
record how the levels were chosen. The trace values agree with modular symbols.

## Composite and non-squarefree level: 221, 247, 250, 289

None of these four has enough forms coming from a prime divisor, so the lattices have level N itself.

| N | Order | Ideal classes / lattices used | ℓ | tr(T_ℓ²) on the span | (ℓ+1)² |
|---:|---|---|---:|---:|---:|
| 221 | Eichler order of level 13 in the algebra ramified at 17 | 20 | 2 | 495/9 = 55 | 9 |
| 247 | Eichler order of level 13 in the algebra ramified at 19 | 22 | 2 | 59 | 9 |
| 250 | Eichler order of level 125 in the algebra ramified at 2 | 13 | 3 | 42 | 16 |
| 289 | genus of the norm form of ℤ + 𝔓·O_max, level 17², in the algebra ramified at 17 | 7 | 2 | 14 | 9 |

For 221 and 247 the theta differences span all of S₂(Γ₀(N)) (dimensions 19 and 21); for 250 they span the 12-dimensional
2-new part, for 289 a 6-dimensional subspace of the 17-dimensional S₂(Γ₀(289)).

The new ingredient is a cusp criterion at arbitrary level ([GaussCusp](../Paper60/SectionSeven/Brandt/GaussCusp.lean)):

- `exists_Gamma0_mul_eq_gcd`: every A ∈ SL₂(ℤ) is γ⁻¹B with γ ∈ Γ₀(N) and B₁₀ = gcd(A₁₀, N).
- `tendsto_thetaSeries_slash_gaussSum`: by Tau Ceti's coset splitting, Θ_L ∣ B tends at i∞ to
  (covol L)⁻¹ (−i/c)ᵏ G_L(B₀₀, c), where c = B₁₀ > 0 and G_L is the Gauss sum over L/cL.
- `isCusp_sub_of_gaussSum`: so Θ_{L₁} − Θ_{L₂} is a cusp form on Γ₀(N) if the covolumes agree and G_{L₁}(a, c) =
  G_{L₂}(a, c) for every c | N.

[GramLevel](../Paper60/SectionSeven/Brandt/GramLevel.lean) makes this checkable. `LevelGram.gaussSumC_eq` identifies the
Gauss sum of a Gram-matrix lattice with the explicit sum over (ℤ/c)⁴. An `IsoCert G₀ G₁ N` is an integral U, invertible
modulo N with inverse V, with UᵀG₀U − G₁ = N(Y + Yᵀ); `IsoCert.gSum_eq` then gives equal Gauss sums at every divisor
of N. All lattices of one genus have such a certificate. `isocert.sage` (`iso_cert_padic`) computes it from Sage's
canonical p-adic normal forms at each p^e ∥ N, combined by the Chinese remainder theorem; the kernel checks the three
matrix identities.

Generators: `gen_eich.sage N P ℓ` (Eichler orders) and `gen_pizer.sage p ℓ` (the order of level p²) write
`cert_N.json` with the isometry certificates, `gen_lean_eich.py` writes `Level<N>.lean`, and `gen_coverage.py`
writes `Coverage.lean`.

## Verification

Each `Level<N>.lean` compiles with `lake env lean` under a 20–40 GB cap, in 13 to 300 s; the times are in
`scripts/brandt/logs/summary.txt` (which omits 205). `lake build Paper60.SectionSeven.Brandt.Coverage` built
everything: first 22,472 jobs in 36 minutes, then the last four levels in 2.5 minutes (Lake times 57, 67, 142 and 19 s
for 221, 247, 250, 289). The full logs are local and not committed (`*.log` is ignored). Focused `#print axioms` runs
over 48 + 18 endpoints gave only the three standard axioms. No Tau Ceti module was rebuilt; only Tau Ceti modules with
existing `.olean` files are imported.
