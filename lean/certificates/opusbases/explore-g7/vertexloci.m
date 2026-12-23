// Loci Sigma_k = { v in P^{g-1} : dim of the space of quadrics singular at v >= k } over GF(p).
// usage: magma -b N:=98 p:=97 K:=5 vertexloci.m
SetColumns(0);
if Type(N) eq MonStgElt then N := StringToInteger(N); end if;
if Type(p) eq MonStgElt then p := StringToInteger(p); end if;
if Type(K) eq MonStgElt then K := StringToInteger(K); end if;
F := GF(p);
P, Q := Quads(F);
n := #Q;
H := [Matrix(F, g, g, [MonomialCoefficient(q, P.i*P.j) * (i eq j select 2 else 1) : i, j in [1..g]]) : q in Q];
V := Matrix(P, g, 1, [P.i : i in [1..g]]);
M := HorizontalJoin([ChangeRing(Hk, P) * V : Hk in H]);    // g x n
t0 := Cputime();
I := ideal<P | Minors(M, n - K + 1)>;
X := Scheme(ProjectiveSpace(P), I);
d := Dimension(X);
printf "N=%o p=%o Sigma_%o (rank M(v) <= %o): dimension %o", N, p, K, n-K, d;
if d ge 0 then printf ", degree %o", Degree(X); end if;
printf "  (%o s)\n", Cputime(t0);
if d ge 0 then
  comps := IrreducibleComponents(ReducedSubscheme(X));
  for c in comps do
    printf "  component: dim %o degree %o", Dimension(c), Degree(c);
    if Dimension(c) le 1 and Degree(c) le 4 then printf "  eqs %o", DefiningEquations(c); end if;
    printf "\n";
  end for;
end if;
quit;
