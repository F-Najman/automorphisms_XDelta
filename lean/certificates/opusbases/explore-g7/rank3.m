// Rank <= R locus of the quadric space over GF(p): dimension, minimal primes with degree and rank.
// usage (via mrun.sh): ./mrun.sh rank3.m N p:=97 R:=3
SetColumns(0);
if Type(p) eq MonStgElt then p := StringToInteger(p); end if;
if Type(R) eq MonStgElt then R := StringToInteger(R); end if;
if Type(N) eq MonStgElt and N[1] ne "G" then N := StringToInteger(N); end if;
F := GF(p);
P, Q := Quads(F);
n := #Q;
H := [Matrix(F, g, g, [MonomialCoefficient(q, P.i*P.j) * (i eq j select 2 else 1) : i, j in [1..g]]) : q in Q];
T := PolynomialRing(F, n);
M := &+[T.k * ChangeRing(H[k], T) : k in [1..n]];
I := ideal<T | Minors(M, R+1)>;
printf "N=%o p=%o rank<=%o: affine dimension %o\n", N, p, R, Dimension(I);
t0 := Cputime();
mp := RadicalDecomposition(I);
for c in mp do
  X := Scheme(ProjectiveSpace(T), c);
  printf "  minimal prime: proj dim %o, degree %o", Dimension(X), Degree(X);
  if Dimension(X) eq 0 and Degree(X) eq 1 then
    pt := Points(X)[1];
    printf "  point %o rank %o", Eltseq(pt), Rank(&+[pt[k]*H[k] : k in [1..n]]);
  end if;
  printf "\n";
end for;
printf "  (%o s)\n", Cputime(t0);
quit;
