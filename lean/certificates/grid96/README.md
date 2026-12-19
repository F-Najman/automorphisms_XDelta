# Automorphisms of X₀(96) and Table 1, entry 37

The [main theorem](../../Paper60/X0Aut/Grid96/Result.lean) is
`Paper60.X0Aut.X0_96_full_aut`. It proves genus 9, full automorphism
order 64 and modularity of every biholomorphism on the compact curve
for `gammaDelta 96 ⊤`.

The separate [companion](../../companions/ogg-port/Grid96Orders.lean)
applies this theorem to the unramified double cover in [CheckRow96](../../companions/ogg-port/CheckRow96.lean).
Here 37 is the zero-based Lean index. The cover has genus 17 and
automorphism order 128. The analytic and Fourier conclusions have
no remaining base-curve premise.

| Declaration in Paper60 | Realization |
|---|---|
| `X0Aut.X0_96_full_aut` | Analytic base |
| `X0_96_fourier_full_aut` | Base Fourier function field over the algebraic closure of ℚ |
| `table1_row37_genus_full_aut` | Analytic cover |
| `table1_row37_fourier_full_aut` | Cover Fourier function field over the algebraic closure of ℚ |

## Argument

[Poles](../../Paper60/X0Aut/Grid96/Poles.lean) descends the nine plus eta
forms of row 37 to the base. Divide by the form η₄η₈η₁₂η₂₄ of order
two at every cusp. The resulting functions have at most simple poles
along the 16 cusps. [Forms](../../Paper60/X0Aut/Grid96/Forms.lean)
checks an integral change of basis, independence and seven quadratic
identities by the weight-four Sturm bound through degree 64.

In [Model](../../Paper60/X0Aut/Grid96/Model.lean), setting
$x=r_3/r_0$ and $y=r_1/r_0$ gives the canonical sections
$r_{3i+j}=r_0 x^i y^j$ for $0\le i,j\le 2$. They satisfy

$$
(x^2-1)^2 y^2+x(x^2+1)(y^4-1)=0.
$$

The 24 independent products prove both generation of the full
function field and [uniqueness of the relation](../../Paper60/X0Aut/Grid96/Complete.lean)
in bidegree at most $(4,4)$. Generation also uses $r_1-r_7=4$ to
recover $r_0$. Multiplication by either coordinate gives 12
independent sections of the canonical divisor plus the poles of that
coordinate. Riemann–Roch bounds each projection degree below by four.

[The pencil lemma](../../Paper60/X0Aut/Grid96/Pencil.lean) shows
that if $a,b$ generate the field and the nine monomials $a^i b^j$
span at most three dimensions over an intermediate field of index
at least four, one coordinate belongs to that intermediate field.
Apply this after a projective change of canonical coordinates over
each of $\mathbb C(x)$ and $\mathbb C(y)$. [Action](../../Paper60/X0Aut/Grid96/Action.lean)
proves that an automorphism whose cube is the identity preserves
both pencils and acts on each by a Möbius map.

[Transform](../../Paper60/X0Aut/Grid96/Transform.lean) and
[Invariant](../../Paper60/X0Aut/Grid96/Invariant.lean) apply the
polarization of the binary quartic invariant $12ae-3bd+c^2$ in the
first variable. This forces the second map to be an inversion times
a scalar or a scaling by an eighth root of unity. Either must be the
identity if its cube is the identity. With $y$ fixed, $x+1/x$ and
then $x$ satisfy successive quadratics with fixed coefficients.
Thus there is no automorphism of order three. Cauchy's theorem
eliminates 192 from the [previously proved alternatives](../../Paper60/X0Aut/Exclude320.lean).
The earlier work on conjugacy classes in the core is independent of this proof.

## Replay

From the repository's `lean/` directory, using the project's pinned toolchain and dependencies, run

```bash
lake build Paper60.X0Aut.Grid96.Result
LEAN_NUM_THREADS=2 lake env leanchecker -v Paper60.X0Aut.Grid96
```

[The generator](generate_grid.py) uses SymPy. The two generated Lean files
are included. Lean checks the Euler products, Fourier coefficients,
matrix inverses and convolutions with the kernel. To compare the
files with a fresh calculation without writing, run

```bash
python3 -B certificates/grid96/generate_grid.py --check
```

The companion is intentionally separate from the shared audit.
After the [FLT companion replay](../../companions/ogg-port/README.md)
has produced `CheckRow96.olean`, run the following in the same joint
Lean environment, with the audit output directory in `LEAN_PATH`.

```bash
out=$(mktemp -d)
lean -j2 -s65536 --root=companions/ogg-port -o "$out/Grid96Orders.olean" companions/ogg-port/Grid96Orders.lean
LEAN_PATH="$out:$LEAN_PATH" LEAN_NUM_THREADS=2 leanchecker -v Grid96Orders
```

For later integration, import `Paper60.X0Aut.Grid96.Result` in the
main library and register the companion with the existing audit.
The two order entries are separate from the two independent
prime-5 trace certificates at level 96 and their three consequences.
