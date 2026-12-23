# Table 1, row 17 at level 40

[Paper60.table1_row17_genus_full_aut](../../Paper60/Row40/Classification.lean) reads the subgroup from zero-based entry 17 of the normalizer table. For the compact analytic curve
$Y=X_\Delta(40)$ with $\Delta=\langle -1,9,21,31\rangle$ it proves genus five, exactly 32 automorphisms, and modularity of every automorphism. The proof uses the [existing genus and cusp computations](../../Paper60/NearHurwitzWork/L40bGenus.lean) and [modular count](../../Paper60/NearHurwitzWork/Level40b.lean).

## Canonical coordinates

For $d\mid40$ write $\eta_d=\eta(d\tau)$. The [eta data](../../Paper60/Row40/FormsData.lean) and [modularity proof](../../Paper60/Row40/FormsModular.lean) give the weight-two cusp forms

$$
\begin{aligned}
x_0 &= \eta_2^2\eta_{10}^2, & x_1 &= \eta_4^2\eta_{20}^2,\\
x_2 &= -x_0+2x_1+2\frac{\eta_1\eta_8\eta_{10}^2\eta_{20}^2}{\eta_5\eta_{40}},\\
x_3 &= \frac{\eta_4^4\eta_{10}}{\eta_2}, & x_4 &= \frac{\eta_2\eta_{20}^4}{\eta_{10}}.
\end{aligned}
$$

The [weight-four Sturm check](../../Paper60/Row40/Sturm.lean) verifies three quadrics by coefficients 0 through 48 at index 144.

$$
x_0^2+4x_1^2-x_2^2=0,\qquad
2x_1^2-2x_3x_4=0,\qquad
x_0^2+6x_1^2-x_3^2-5x_4^2=0.
$$

The denominator $x_1$ has order two over the cusps of $X_0(40)$ of denominators $4,8,20,40$ and order one at all other cusps. Each cusp has two preimages of unchanged width. Thus the ratios $x_i/x_1$ have at most [eight simple poles](../../Paper60/Row40/Poles.lean). The [rank certificates](../../Paper60/Row40/Rank.lean) give five independent sections and twelve independent products. The sections form a [complete canonical system](../../Paper60/Row30/Canonical.lean), generate the [full meromorphic function field](../../Paper60/Row40/Faithful.lean), and have [exactly the indicated net of quadratic relations](../../Paper60/Row40/Complete.lean).

## The upper bound

The [net action](../../Paper60/Row40/Transport.lean) preserves the [determinant](../../Paper60/Row40/DiscAction.lean) up to a nonzero factor. In the parameters $a,b,c$ of the displayed quadrics the determinant is

$$2(a+c)(2a+b+3c)a(b+\sqrt5c)(b-\sqrt5c).$$

Label the five line normals in this order by $0,1,2,3,4$ and let $[ijk]$ be the determinant of three normals. For the tuple $(i,j,k,l,m)=(0,1,2,3,4)$ the cross-ratio
$[ijk][ilm]/([ijl][ikm])$ equals $(5+\sqrt5)/2$. Exchanging the first two indices gives $(5-\sqrt5)/2$. The [finite check over $\mathbf Z[\sqrt5]$](../../Paper60/Row40/Lines.lean) leaves only the identity and $(01)(34)$ preserving both values. The [determinant comparison](../../Paper60/Row40/Disc.lean) shows that the permutation determines the projectivity.

The [simultaneous isometry equations](../../Paper60/Row40/Kernel.lean) force the three scalar blocks and the two eigenvalues of the remaining block to be signs. Their common sign disappears projectively, leaving at most 16 kernel elements. The [combined bound](../../Paper60/Row40/NetBound.lean) of $2\cdot16=32$ is attained by the modular group.

## Replay

From the repository's `lean/` directory run

```bash
lake build Paper60.Row40.Classification
{
  echo 'import Paper60.Row40.Classification'
  echo '#print Paper60.table1_row17_genus_full_aut'
  echo '#print axioms Paper60.table1_row17_genus_full_aut'
} | lake env lean -j2 -s65536 --stdin
```

The generated Lean inputs are included. To reproduce them with Python and SymPy run

```bash
python3 -B certificates/row40/forms.py
python3 -B certificates/row40/ranks.py
python3 -B certificates/row40/commutant.py
```

These regenerate `FormsData.lean`, `FormsEuler.lean`, `RankData.lean` and `Centralizer.lean`. Lean checks the Euler factors, the two inverse matrices and the linear combinations in the commutant calculation.
