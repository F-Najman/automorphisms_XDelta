// The 2-dimensional part S of Sigma_5 (points with >= 5 singular quadrics), with the canonical curve removed.
// usage (via mrun.sh): ./mrun.sh surf.m N p:=97
SetColumns(0);
if Type(p) eq MonStgElt then p := StringToInteger(p); end if;
F := GF(p);
P, Q := Quads(F);
n := #Q;
H := [Matrix(F, g, g, [MonomialCoefficient(q, P.i*P.j) * (i eq j select 2 else 1) : i, j in [1..g]]) : q in Q];
V := Matrix(P, g, 1, [P.i : i in [1..g]]);
M := HorizontalJoin([ChangeRing(Hk, P) * V : Hk in H]);
t0 := Cputime();
I := ideal<P | Minors(M, 6)>;
IC := ideal<P | Q>;
IS := Saturation(I, IC);
printf "N=%o: S = Sigma_5 minus C: Hilbert polynomial %o  (%o s)\n", N, HilbertPolynomial(IS), Cputime(t0);
J := Radical(IS);
printf "  radical Hilbert polynomial %o; degrees of generators %o\n", HilbertPolynomial(J), {Degree(f) : f in Basis(J)};
printf "  #generators of each degree: %o\n", [#[f : f in MinimalBasis(J) | Degree(f) eq d] : d in [1..6]];
L := [f : f in MinimalBasis(J) | Degree(f) eq 1];
printf "  linear span of S: codim %o\n", #L;
X := Scheme(ProjectiveSpace(P), J);
printf "  singular locus dimension %o\n", Dimension(SingularSubscheme(X));
quit;
