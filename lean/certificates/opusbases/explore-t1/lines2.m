// Row 9 (genus 6): the quintic del Pezzo S cut out by Q_S. Lines on S (Fano scheme in a random
// affine chart of G(2,6)), incidences, the two points of C on each line, and the absolute invariant
// I(l) = Res(u, v)^2 / (disc(u) disc(v)^3) of (u = the 3 points where other lines meet l,
// v = C meet l) on l = P^1. Also the 5 planes of rank-4 quadrics in P(Q_S) (conic bundles).
// usage: magma -b key:=r9 [k:=1] lines.m
SetColumns(0);
SetMemoryLimit(24*10^9);
if not assigned k then k := 1; elif Type(k) eq MonStgElt then k := StringToInteger(k); end if;
g, Nlev, modcount, Quads := eval (Read("model_" cat key cat ".m") cat " return g, Nlev, modcount, Quads;");
L := LCM(Nlev, 24);
p := L + 1;
while not IsPrime(p) do p +:= L; end while;
F := GF(p, k);
P := ProjectiveSpace(F, g - 1);
R := CoordinateRing(P);
Q := [R ! q : q in Quads];
nQ := #Q;
pts := [];
SetSeed(3);
while #pts lt 3*g do
  h := &+[Random(GF(p)) * R.i : i in [1..g]];
  for pt in Points(Scheme(P, Q cat [h])) do Append(~pts, Eltseq(pt)); end for;
end while;
V := VectorSpace(F, nQ);
span := sub<V | >;
for v in pts do
  M := Matrix(F, nQ, g, [[Evaluate(Derivative(q, i), v) : i in [1..g]] : q in Q]);
  span := span + Kernel(M);
end for;
QS := [&+[b[i] * Q[i] : i in [1..nQ]] : b in Basis(span)];
qC := Q[1];
for i in [1..nQ] do if not V.i in span then qC := Q[i]; break; end if; end for;
printf "KEY %o p %o k %o dim Q_S %o\n", key, p, k, #QS;
// random coordinate change
repeat T := Matrix(GF(p), g, g, [Random(GF(p)) : i in [1..g^2]]); until IsInvertible(T);
T := ChangeRing(T, F);
A<[u]> := PolynomialRing(F, 2 * (g - 2));
a := [A | 1, 0] cat [u[i] : i in [1..g-2]];
b := [A | 0, 1] cat [u[g-2+i] : i in [1..g-2]];
ta := Eltseq(Vector(a) * Transpose(ChangeRing(T, A)));
tb := Eltseq(Vector(b) * Transpose(ChangeRing(T, A)));
eqs := [];
for q in QS do
  Append(~eqs, Evaluate(q, ta)); Append(~eqs, Evaluate(q, tb));
  Append(~eqs, Evaluate(q, [ta[i] + tb[i] : i in [1..g]]) - Evaluate(q, ta) - Evaluate(q, tb));
end for;
I := ideal<A | eqs>;
printf "Fano scheme: dim %o, affine degree %o\n", Dimension(I), Dimension(quo<A | I>);
Fano := Scheme(AffineSpace(A), eqs);
lines := Points(Fano);
printf "lines over F_(p^%o): %o\n", k, #lines;
LL := [];
for l in lines do
  s := Eltseq(l);
  av := Eltseq(Vector(F, [F | 1, 0] cat s[1..g-2]) * Transpose(T));
  bv := Eltseq(Vector(F, [F | 0, 1] cat s[g-1..2*(g-2)]) * Transpose(T));
  Append(~LL, <Vector(F, av), Vector(F, bv)>);
end for;
B2<s, t> := PolynomialRing(F, 2);
inv := [];
for i in [1..#LL] do
  av, bv := Explode(LL[i]);
  // points on l_i where other lines meet it
  mt := [];
  for j in [1..#LL] do
    if j eq i then continue; end if;
    M := Matrix([av, bv, LL[j][1], LL[j][2]]);
    if Rank(M) eq 3 then
      K := Basis(Kernel(M))[1];    // K[1] av + K[2] bv = -(K[3] a' + K[4] b')
      Append(~mt, [K[1], K[2]]);
    end if;
  end for;
  u := &*[m[2] * s - m[1] * t : m in mt];
  v := Evaluate(qC, [s * av[r] + t * bv[r] : r in [1..g]]);
  ux := Evaluate(u, [PolynomialRing(F).1, 1]);
  vx := Evaluate(v, [PolynomialRing(F).1, 1]);
  ok := Degree(ux) eq 3 and Degree(vx) eq 2;
  if ok then
    I1 := Resultant(ux, vx)^2 / (Discriminant(ux) * Discriminant(vx)^3);
    Append(~inv, I1);
    printf "line %o: meets %o other lines; invariant %o\n", i, #mt, I1;
  else
    printf "line %o: meets %o other lines; degrees %o %o (point at infinity, skipped)\n", i, #mt, Degree(ux), Degree(vx);
  end if;
end for;
printf "distinct invariants: %o\n", {* x : x in inv *};
// rank profile of the pencil Q_P (quadrics of Q singular at P) at points of C on the lines vs. generic points
Sy := func<q | Matrix(F, g, g, [[(i eq j select 2 else 1) * MonomialCoefficient(q, R.i * R.j) : j in [1..g]] : i in [1..g]])>;
function profile(v)
  M := Matrix(F, nQ, g, [[Evaluate(Derivative(q, i), v) : i in [1..g]] : q in Q]);
  K := Basis(Kernel(M));
  if #K ne 2 then return <"dim", #K>; end if;
  H1 := &+[K[1][i] * Sy(Q[i]) : i in [1..nQ]];
  H2 := &+[K[2][i] * Sy(Q[i]) : i in [1..nQ]];
  Fx<x> := PolynomialRing(F);
  j0 := [j : j in [1..g] | v[j] ne 0][1];
  keep := [j : j in [1..g] | j ne j0];
  G1 := Submatrix(H1, keep, keep); G2 := Submatrix(H2, keep, keep);
  d := Determinant(ChangeRing(G1, Fx) + x * ChangeRing(G2, Fx));
  if d eq 0 then return <"det zero on complement", Rank(H1), Rank(H2)>; end if;
  rts := Roots(d);
  return <Degree(d), [<r[2], Rank(H1 + r[1] * H2)> : r in rts], [Degree(f[1]) : f in Factorization(d)]>;
end function;
Fx2<x> := PolynomialRing(F);
for i in [1..#LL] do
  av, bv := Explode(LL[i]);
  vx := Evaluate(Evaluate(qC, [Parent(s) ! 0 : r in [1..g]]) eq 0 select qC else qC, [x * av[r] + bv[r] : r in [1..g]]);
  for r in Roots(vx) do
    pt := [r[1] * av[j] + bv[j] : j in [1..g]];
    printf "line %o point: profile %o\n", i, profile(pt);
  end for;
end for;
for v in pts[1..5] do printf "generic point: profile %o\n", profile([F ! c : c in v]); end for;
quit;
