// Toric sextic del Pezzo analysis (as for X_0(80), X_0(100)): Q_S over Q (rational reconstruction
// from a large prime), Lie algebra L(Q_S) over Q, splitting field of the toric coordinates, weights,
// support of the curve quadric modulo Q_S and the torus kernel T_C.
// usage: magma -b key:=r12 dp6.m
SetColumns(0);
SetMemoryLimit(24*10^9);
g, Nlev, modcount, Quads := eval (Read("model_" cat key cat ".m") cat " return g, Nlev, modcount, Quads;");
L := LCM(Nlev, 24);
p := 10^9 - ((10^9) mod L) + 1;
while not IsPrime(p) do p +:= L; end while;
F := GF(p);
P := ProjectiveSpace(F, g - 1);
R := CoordinateRing(P);
QQR := Parent(Quads[1]);
Q := [R ! q : q in Quads];
nQ := #Q;
pts := [];
SetSeed(2);
while #pts lt 3*g do
  h := &+[Random(F) * R.i : i in [1..g]];
  for pt in Points(Scheme(P, Q cat [h])) do Append(~pts, Eltseq(pt)); end for;
end while;
V := VectorSpace(F, nQ);
span := sub<V | >;
for v in pts do
  M := Matrix(F, nQ, g, [[Evaluate(Derivative(q, i), v) : i in [1..g]] : q in Q]);
  span := span + Kernel(M);
end for;
printf "KEY %o p %o dim Q_S %o\n", key, p, Dimension(span);
// rational reconstruction of the echelon basis of span
E := EchelonForm(BasisMatrix(span));
Zp := Integers(p);
function RR(x) ok, r := RationalReconstruction(Zp ! (Integers() ! x)); assert ok; return r; end function;
EQ := Matrix(Rationals(), Nrows(E), Ncols(E), [RR(x) : x in Eltseq(E)]);
QSQ := [&+[EQ[r, i] * Quads[i] : i in [1..nQ]] : r in [1..Nrows(EQ)]];
// sanity: reduction mod a second prime p2 must be singular-quadric spanned (check Q_P inclusion at a point)
printf "max height in reconstructed basis: %o\n", Max([Max(Abs(Numerator(x)), Denominator(x)) : x in Eltseq(EQ)]);
// Lie algebra over Q
function Sym(q, RR, K)
  return Matrix(K, g, g, [[(i eq j select 2 else 1) * MonomialCoefficient(q, RR.i * RR.j) : j in [1..g]] : i in [1..g]]);
end function;
K := Rationals();
HS := [Sym(q, QQR, K) : q in QSQ];
idx := [<i, j> : j in [i..g], i in [1..g]];
vec := func<H | Vector(K, [H[t[1], t[2]] : t in idx])>;
Ann := Basis(Kernel(Transpose(Matrix([vec(H) : H in HS]))));
rows := [];
for a in [1..g] do for b in [1..g] do
  Eab := Matrix(K, g, g, [[(i eq a and j eq b) select 1 else 0 : j in [1..g]] : i in [1..g]]);
  r := [];
  for H in HS do
    T := vec(Transpose(Eab) * H + H * Eab);
    for f in Ann do Append(~r, InnerProduct(T, f)); end for;
  end for;
  Append(~rows, r);
end for; end for;
Lie := Kernel(Matrix(K, rows));
printf "dim L(Q_S) over Q: %o\n", Dimension(Lie);
Ds := [Matrix(K, g, g, Eltseq(b)) : b in Basis(Lie)];
Dg := &+[(i + 2) * Ds[i] : i in [1..#Ds]];
fac := Factorization(CharacteristicPolynomial(Dg));
printf "char poly of a generic element over Q factors as degrees %o\n", [<Degree(f[1]), f[2]> : f in fac];
for f in fac do printf "  factor %o\n", f[1]; end for;

// ---- over F_p: toric coordinates, integer weights, support of q_C mod Q_S, torus kernel
DsF := [ChangeRing(D, F) : D in Ds];
DgF := ChangeRing(Dg, F);
ev := [r[1] : r in Roots(CharacteristicPolynomial(DgF))];
assert #ev eq g;
Z := Matrix(F, g, g, &cat[Eltseq(Basis(Kernel(DgF - e * IdentityMatrix(F, g)))[1]) : e in ev]);   // rows: left eigenvectors
// z_i = <row_i, x>; x = Zinv z.  With left eigenvectors v D = e v, the linear forms v.x are eigen-coordinates.
wts := [[ (Z[i] * D)[k] / Z[i][k] where k := [j : j in [1..g] | Z[i][j] ne 0][1] : D in DsF] : i in [1..g]];
// centre: the index where Dg has the rational eigenvalue of the degree-one factor
c := [i : i in [1..g] | ev[i] eq F ! Roots(fac[1][1])[1][1]][1];
d := [[wts[i][k] - wts[c][k] : k in [1..#DsF]] : i in [1..g]];
others := [i : i in [1..g] | i ne c];
a := others[1];
bs := [j : j in others | j ne a and d[j] ne [-x : x in d[a]] and exists{k : k in others | d[k] eq [d[a][t] + d[j][t] : t in [1..#DsF]]}];
b := bs[1];
coords := AssociativeArray();
for i in [1..g] do
  found := false;
  for x in [-1..1] do for y in [-1..1] do
    if not found and d[i] eq [x * d[a][t] + y * d[b][t] : t in [1..#DsF]] then coords[i] := [x, y]; found := true; end if;
  end for; end for;
  assert found;
end for;
printf "integer weights (centre index %o): %o\n", c, [coords[i] : i in [1..g]];
// quadrics in z-coordinates: x = Zi z
Zi := Z^-1;
Rz<[z]> := PolynomialRing(F, g);
xs := [&+[Zi[i][j] * z[j] : j in [1..g]] : i in [1..g]];
QSz := [Evaluate(ChangeRing(q, F), xs) : q in QSQ];
Qz := [Evaluate(ChangeRing(q, F), xs) : q in Quads];
wt := func<m | [&+[Degree(m, i) * coords[i][t] : i in [1..g]] : t in [1, 2]]>;
classes := {@ wt(Monomial(Rz, [ (k eq i select 1 else 0) + (k eq j select 1 else 0) : k in [1..g]])) : j in [i..g], i in [1..g] @};
printf "weight classes of quadratic monomials: %o\n", #classes;
mons := [Monomial(Rz, [ (k eq i select 1 else 0) + (k eq j select 1 else 0) : k in [1..g]]) : j in [i..g], i in [1..g]];
VV := VectorSpace(F, #mons);
tov := func<q | VV ! [MonomialCoefficient(q, m) : m in mons]>;
QSsp := sub<VV | [tov(q) : q in QSz]>;
qC := [q : q in Qz | not tov(q) in QSsp][1];
supp := [];
for m in classes do
  ids := [k : k in [1..#mons] | wt(mons[k]) eq m];
  pr := func<v | Vector(F, [v[k] : k in ids])>;
  sub_m := sub<VectorSpace(F, #ids) | [pr(b) : b in Basis(QSsp)]>;
  if not pr(tov(qC)) in sub_m then Append(~supp, m); end if;
end for;
printf "support of q_C mod Q_S (%o weights): %o\n", #supp, supp;
diffs := Matrix(Integers(), [[supp[k][t] - supp[1][t] : t in [1, 2]] : k in [2..#supp]]);
printf "Smith form of differences: %o\n", ElementaryDivisors(diffs);
printf "TORUS KERNEL order %o (if rank 2)\n", &*ElementaryDivisors(diffs);
quit;
