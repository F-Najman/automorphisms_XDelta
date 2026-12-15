# Full automorphism groups of X(M) for every M ≥ 7

15 December 2026 · Manuscript `395e542`, `rem:XM` and the modular curves in `rem:klein`

For every $M\ge 7$, Lean identifies the full group of the compact analytic curve with
$\mathrm{SL}_2(\mathbf Z/M\mathbf Z)/\langle-I\rangle$. Every automorphism is modular.
The same result holds over $\overline{\mathbf Q}$ on the Fourier field of
$X_\Delta(M^2)$, where $\Delta$ consists of the units congruent to $\pm1$ modulo $M$.
This proves the classification of Theorem 1.1 on this family without assuming the general theorem.
The quotient uses precisely the two signs, which matters at composite levels.

## Proof and reusable results

All references below use the namespace `Paper60.FullLevel`.

1. [FixedPoint](../Paper60/FullLevel/FixedPoint.lean) proves `fixed_point_bound`. If a genus $g\ge2$ compact connected Riemann surface has an automorphism of order $m>1$ fixing a point, its full meromorphic function field automorphism group $G$ satisfies
   $$|G| (1/6-1/m)\le 2g-2.$$
   The marked branch has stabilizer order at least $m$. In quotient genus zero the other branch weights sum to more than one, hence at least $1/2+2/3$. Positive quotient genus gives the bound directly. For $m>6$ this gives a useful upper bound on the order.
2. [Principal](../Paper60/FullLevel/Principal.lean) constructs the integral action and computes its kernel. Translation fixes the cusp at infinity and has exact order $M$. The genus formula shows that the image attains the upper bound. Thus the action is surjective. `autEquiv` gives the group isomorphism and `autEquiv_action` identifies the image of each integral matrix.
3. [Transport](../Paper60/FullLevel/Transport.lean) uses the [normalizer conjugation](../vendor/normalizer-lean/NormalizerDelta/GammaConj.lean). For $M^2\mid N$ and units $\Delta$ congruent to $\pm1$ modulo $N/M$, `mixedIso` identifies the compact curve with the one for $\Gamma(M)\cap\Gamma_1(N/M)$. At $N=M^2$, `squareIso` identifies it with $X(M)$. The library's `hStar_deltaPm_sq` gives $h'_\Delta=M$. Now `nStar_eq_one` and `wStar_eq_one` give `square_card_formula`, the full order $i_\Delta\psi(M^2)$.
4. [Examples](../Paper60/FullLevel/Examples.lean) identifies the first two subgroups of Table 2, constructs the maps to $X(7)$ and the curve for $\Gamma(5)\cap\Gamma_0(2)$, and proves both failures of normalizer containment. It reuses the known genera and full orders. Explicit polynomial models of the Klein and Bring curves are outside this calculation.
5. [Arithmetic comparison](../companions/ogg-port/CheckFullLevel.lean) gives `fourierEquiv`, `full_level_remark` and `full_level_classification` for each complex embedding. The comparison uses the existing Fourier function field. Identifying a separately constructed marked moduli scheme with that model remains a separate question.

## Table 2

The existing [normalizer table](../vendor/normalizer-lean/NormalizerDelta/Table2.lean) checks 28 normalizer indices. [TableTwo.full_orders](../Paper60/FullLevel/TableTwo.lean) and [TableTwo.geometric_orders](../companions/ogg-port/CheckFullLevel.lean) identify eight of them with the full groups' orders and prove modularity of every automorphism.

| Zero-based index | Level | Identification or subgroup | Full order |
|---:|---:|---|---:|
| 0 | 49 | X(7) | 168 |
| 1 | 50 | X₁(5,10) | 120 |
| 3 | 75 | ⟨−1, 59⟩ | 240 |
| 4 | 81 | X(9) | 324 |
| 6 | 100 | X(10) | 360 |
| 8 | 121 | X(11) | 660 |
| 16 | 169 | X(13) | 1,092 |
| 21 | 196 | X(14) | 1,008 |

The first three already had full orders through Table 1. The five further counts leave the Table 1 tally unchanged.

## Replay

From `lean/` with the [pinned dependencies](../README.md#build-and-audit) run

```bash
lake build Paper60.FullLevel.TableTwo
lake env leanchecker -v Paper60.FullLevel
{
  echo 'import Paper60.FullLevel.TableTwo'
  grep '^#print axioms Paper60.FullLevel\.' Audit.lean
} | lake env lean -j2 -s65536 --stdin
```

Use the [FLT replay](../companions/ogg-port/README.md#replay) for `CheckFullLevel`.
All five main modules passed kernel replay. With cached dependencies, the main audit passed 1,591 reports including 51 for this family. The incremental companion audit passed 815 reports across 195 modules, including six new reports. Only `propext`, `Classical.choice` and `Quot.sound` were needed.
