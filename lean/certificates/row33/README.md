# Table 1, row 11 at level 33

[Paper60.table1_row11_genus_full_aut](../../Paper60/Row33/Classification.lean) reads the subgroup directly from the normalizer table, using zero-based index 11. For $Y=X_\Delta(33)$ with $\Delta=\langle -1,29\rangle$ it proves genus five, exactly eight automorphisms of the compact analytic curve, and modularity of every one. It makes no claim about the full automorphism group upstairs on $X_1(33)$.

## Proof

1. The [diamond covers](../../Paper60/Row33/Covers.lean) have degrees five from $X_1(33)$ to $Y$ and two from $Y$ to $X_0(33)$. Riemann–Hurwitz proves the genus and absence of ramification.
2. Write $h=\eta(z)\eta(3z)\eta(11z)\eta(33z)$. The [eta data](../../Paper60/Row33/FormsData.lean) give five weight-six forms using fifteen eta quotients. The [Sturm test](../../Paper60/Row33/Sturm.lean) proves three quadratic identities in weight twelve using coefficients 0 through 96 at index 96. After division by $h^2$, the first three forms vanish at every cusp. The identities force the last two to vanish there too, giving [five cusp forms](../../Paper60/Row33/Forms.lean) of weight two.
3. Divide by $h$ again. Its order is two at every cusp, so the resulting meromorphic functions have at most [simple poles at the eight cusps](../../Paper60/Row33/Poles.lean). One function is constant 1. [Rank certificates](../../Paper60/Row33/Rank.lean) prove independence of the five functions and twelve of their products. The degree-eight divisor and the [canonical action from level 30](../../Paper60/Row30/Canonical.lean) give an action by matrices up to a common factor. The product rank proves [generation of the full function field](../../Paper60/Row33/Faithful.lean), hence faithfulness up to scalars.
4. The three quadrics exhaust all relations of degree two. Each automorphism therefore acts on their [net](../../Paper60/Row33/Transport.lean). In the chosen basis the determinant is

   $$6(11x^2+y^2)(24x^2y+3x^2z-8y^3+9y^2z-z^3).$$

   Its [projective stabilizer](../../Paper60/Row33/Disc.lean) has at most two elements, represented by changing the sign of $x$ or leaving it fixed. The [simultaneous centralizer](../../Paper60/Row33/Centralizer.lean) and [isometry equations](../../Paper60/Row33/Kernel.lean) allow at most four elements in the projective kernel. This bounds the group by eight. The existing normalizer calculation supplies eight modular automorphisms.

## Replay

From the repository's `lean/` directory run

```bash
lake build Paper60.Row33.Classification
{
  echo 'import Paper60.Row33.Classification'
  grep -E '^#print axioms Paper60\.(Row33\.|table1_row11_genus_full_aut)' Audit.lean
} | lake env lean -j2 -s65536 --stdin
```

All 36 focused reports use only the standard axioms. The generated inputs are checked in. To regenerate them with Python and SymPy, run

```bash
python3 -B certificates/row33/forms.py
python3 -B certificates/row33/ranks.py
python3 -B certificates/row33/commutant.py
```

These regenerate `FormsData.lean`, `FormsEuler.lean`, `RankData.lean` and `Centralizer.lean`. Lean verifies the Fourier arithmetic, ranks and matrix identities. For the exploratory basis and relations, run `magma ../lean/certificates/row33/Row11.m` from the repository's `code/` directory. Magma is optional for the proof.
