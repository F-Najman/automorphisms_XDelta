// Rank-3 members of the quadric space over an extension of GF(p) and simple invariants of each:
// d1 = dim of the space of members singular along the vertex P^3, cC = #points of C on the vertex
// (over the field), and the multiset of dim(vertex cap vertex') over the other rank-3 members.
// usage (via mrun.sh): ./mrun.sh rank3inv.m N p:=97 e:=2
SetColumns(0);
if Type(p) eq MonStgElt then p := StringToInteger(p); end if;
if Type(e) eq MonStgElt then e := StringToInteger(e); end if;
F := GF(p, e);
P, Q := Quads(F);
n := #Q;
H := [Matrix(F, g, g, [MonomialCoefficient(q, P.i*P.j) * (i eq j select 2 else 1) : i, j in [1..g]]) : q in Q];
T := PolynomialRing(F, n);
M := &+[T.k * ChangeRing(H[k], T) : k in [1..n]];
I := ideal<T | Minors(M, 4)>;
X := Scheme(ProjectiveSpace(T), I);
pts := Points(X);
printf "N=%o: rank<=3 locus has %o points over GF(%o^%o); Degree(reduced) = %o\n", N, #pts, p, e, Degree(ReducedSubscheme(X));
Hs := [&+[pt[k]*H[k] : k in [1..n]] : pt in pts];
Vs := [Kernel(h) : h in Hs];   // row kernel (symmetric), dimension 4
P4 := PolynomialRing(F, 4);
inv := [];
for i in [1..#pts] do
  B := BasisMatrix(Vs[i]);
  // members singular along the vertex
  L := Matrix(F, n, 4*g, [Eltseq(B * H[k]) : k in [1..n]]);
  d1 := n - Rank(L);
  // points of C on the vertex
  sub := [ &+[B[j][l] * P4.j : j in [1..4]] : l in [1..g]];
  QQs := [Evaluate(q, sub) : q in Q];
  Z := Scheme(ProjectiveSpace(P4), QQs);
  dz := Dimension(Z);
  cC := dz lt 0 select 0 else (dz eq 0 select Degree(Z) else -1);
  meets := [Dimension(Vs[i] meet Vs[j]) : j in [1..#pts] | j ne i];
  Append(~inv, <d1, cC, Sort(meets)>);
end for;
// tally
keys := SetToSequence(Set([<t[1], t[2], Multiset(t[3])> : t in inv]));
for k in keys do
  printf "  #=%o  d1=%o  |C cap vertex|=%o  intersections %o\n", #[t : t in inv | <t[1], t[2], Multiset(t[3])> eq k], k[1], k[2], k[3];
end for;
quit;
