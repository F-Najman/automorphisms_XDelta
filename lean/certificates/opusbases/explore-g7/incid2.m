// Sigma_{n-g+1} via the incidence variety {(u,v) : u^T H_k v = 0}, in the chart u_1 = v_1 = 1
// (random linear change of coordinates first), minimal primes and their projections to v.
// usage: ./mrun.sh incid2.m N p:=97
SetColumns(0);
if Type(p) eq MonStgElt then p := StringToInteger(p); end if;
F := GF(p);
P, Q := Quads(F);
n := #Q;
SetSeed(1);
T := Matrix(F, g, g, [Random(F) : i in [1..g^2]]);
H := [Transpose(T) * Matrix(F, g, g, [MonomialCoefficient(q, P.i*P.j) * (i eq j select 2 else 1) : i, j in [1..g]]) * T : q in Q];
A := PolynomialRing(F, 2*g - 2, "grevlex");
u := Matrix(A, 1, g, [A!1] cat [A.i : i in [1..g-1]]);
v := Matrix(A, g, 1, [A!1] cat [A.(g-1+i) : i in [1..g-1]]);
eqs := [ (u * ChangeRing(h, A) * v)[1,1] : h in H ];
t0 := Cputime();
I := ideal<A | eqs>;
printf "N=%o: incidence (chart) dimension %o  (%o s)\n", N, Dimension(I), Cputime(t0);
mp := RadicalDecomposition(I);
for c in mp do
  E := EliminationIdeal(c, {A.(g-1+i) : i in [1..g-1]});
  printf "  component dim %o, projection to v: dim %o\n", Dimension(c), Dimension(E);
end for;
printf "  (%o s)\n", Cputime(t0);
quit;
