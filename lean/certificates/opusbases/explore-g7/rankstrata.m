// Rank strata of the space of quadrics through the canonical curve, over GF(p).
// usage: magma -b N:=98 p:=97 R:=3 rankstrata.m      (locus of members of rank <= R)
SetColumns(0);
if Type(N) eq MonStgElt then N := StringToInteger(N); end if;
if Type(p) eq MonStgElt then p := StringToInteger(p); end if;
if Type(R) eq MonStgElt then R := StringToInteger(R); end if;
F := GF(p);
P, Q := Quads(F);
n := #Q;
H := [Matrix(F, g, g, [MonomialCoefficient(q, P.i*P.j) * (i eq j select 2 else 1) : i, j in [1..g]]) : q in Q];
T := PolynomialRing(F, n);
M := &+[T.k * ChangeRing(H[k], T) : k in [1..n]];
t0 := Cputime();
I := ideal<T | Minors(M, R+1)>;
X := Scheme(ProjectiveSpace(T), I);
d := Dimension(X);
printf "N=%o p=%o rank<=%o: projective dimension %o", N, p, R, d;
if d ge 0 then printf ", degree %o", Degree(X); end if;
printf "  (%o s)\n", Cputime(t0);
if d eq 0 then
  pts := Points(X);
  printf "  rational points over GF(%o): %o\n", p, #pts;
  for pt in pts do printf "    %o  rank %o\n", Eltseq(pt), Rank(&+[pt[k]*H[k] : k in [1..n]]); end for;
  RI := RadicalDecomposition(I);
  printf "  components (degree of each point field): %o\n", [Degree(Scheme(ProjectiveSpace(T), c)) : c in RI];
elif d gt 0 then
  comps := IrreducibleComponents(X);
  printf "  components: %o\n", [<Dimension(c), Degree(c)> : c in comps];
end if;
quit;
