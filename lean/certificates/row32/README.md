# Table 1, row 10 at level 32

[Paper60.table1_row10_genus_full_aut](../../Paper60/Row32/Classification.lean)
uses the subgroup in the normalizer table at zero-based index 10. For
$\Delta=\langle-1,17\rangle=\{1,15,17,31\}$ the compact analytic curve
$X_\Delta(32)$ has genus five and exactly 32 automorphisms, all modular.

## Proof

Write $A$ for the full group and $G$ for its modular subgroup. The
[previous bounds](../../Paper60/NearHurwitzWork/Level32.lean) give
$|G|=32$ and $|A|\in\{32,64,96,160,192\}$.

1. The [normalizer matrices](../../Paper60/Row32/Modular.lean) give the
   Fricke involution $w$, the half-translation $t$ and the element $c$
   represented by $\left(\begin{smallmatrix}5&-1\\16&-3\end{smallmatrix}\right)$,
   fixing the cusp $x=1/4$. The [relations](../../Paper60/Row32/Relations.lean)
   show that $r=wt$ has order eight. The commuting involutions $w$ and
   $e=rc$ conjugate $r$ to $r^7$ and $r^3$, respectively. Thus
   $r^i s$ for $0\le i<8$ and $s\in\{1,e,w,ew\}$ give 32 distinct
   [normal forms](../../Paper60/Row32/Model.lean). Lean checks their
   multiplication and the finite assertions below.
2. Put $q=r^2$ and $z=r^4=c^2$. The [modular orbit](../../Paper60/Row32/Orbit.lean)
   of $x$ has size eight. Its cyclic stabilizer contains $c$, of order four,
   and every modular element commuting with $c$ has fourth power one.
   The involution $z$ is central in $G$ and fixes that whole orbit.
3. On the at most six cosets of $G$ in $A$, each cycle of $r$ has length
   dividing four. Thus every conjugate $y$ of $z$ belongs to $G$. If
   $y\ne z$, then $y$ and $zy$ are conjugate by the multiplication table.
   The three involutions $z,y,zy$ would each fix at least eight points.
   Their fixed sets are pairwise disjoint because point stabilizers are cyclic.
   [Riemann–Hurwitz](../../Paper60/Row32/Klein.lean) bounds the number
   of ramified points for their Klein four group by $8+2\cdot4=16$.
   Consequently $z$ is central in $A$.
4. Any involution fixes at most twelve points in genus five, so
   $|A\cdot x|\le12$. If $|A|>32$, the triangle signature gives
   $|A|/a+|A|/b+|A|/m+8=|A|$ for the three branch indices, with
   $m=|A_x|$. The [remaining possibilities](../../Paper60/Row32/Orbit.lean)
   are $(|A|,m)=(64,8)$ and $(96,12)$.
5. The [final exclusions](../../Paper60/Row32/Exclusions.lean) use the
   cyclic stabilizer $S=A_x$. At order 64, $G$ is normal. A generator
   of $S$ sends $q$ to $q^{\pm1}$ by conjugation because these are
   the only squares of elements of order eight in $G$. Its square
   centralizes $q$, so $c$ does too, contradicting $qcq^{-1}=c^{-1}$.
   At order 96, the centralizer of $c$ contains $S$ properly and has
   index at least four, hence order 24. It normalizes the order-three
   subgroup of $S$. The Sylow normalizer must be strictly larger, since
   it is self-normalizing while $q$ normalizes the centralizer and lies
   outside it. Thus the Sylow number is less than four and equals one.
   This normal subgroup fixes all eight points of $G\cdot x$, whereas
   an element of order three fixes at most seven.

## Replay

The finite calculations are internal to Lean. From the project's `lean/` directory run

```bash
lake build Paper60.Row32.Classification
{
  echo 'import Paper60.Row32.Classification'
  echo '#print axioms Paper60.Row32.z_central'
  echo '#print axioms Paper60.Row32.remaining'
  echo '#print axioms Paper60.Row32.exclude64'
  echo '#print axioms Paper60.Row32.exclude96'
  echo '#print axioms Paper60.table1_row10_genus_full_aut'
} | lake env lean -j2 -s65536 --stdin
```

All five reports use only `propext`, `Classical.choice` and `Quot.sound`.
