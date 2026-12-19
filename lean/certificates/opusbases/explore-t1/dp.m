// Surface S cut out by Q_S = span of the Q_P: singular locus, lines, and the Lie algebra
// L(Q_S) = {D : D^T H + H D in Q_S for H in Q_S} (dimension includes the scalars).
// usage: magma -b key:=r12 dp.m
SetColumns(0);
SetMemoryLimit(24*10^9);
g, Nlev, modcount, Quads := eval (Read("model_" cat key cat ".m") cat " return g, Nlev, modcount, Quads;");
L := LCM(Nlev, 24);
p := L + 1;
while not IsPrime(p) do p +:= L; end while;
F := GF(p);
P := ProjectiveSpace(F, g - 1);
R := CoordinateRing(P);
Q := [R ! q : q in Quads];
nQ := #Q;
pts := [];
SetSeed(1);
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
QS := [&+[b[i] * Q[i] : i in [1..nQ]] : b in Basis(span)];
printf "KEY %o p %o dim Q_S %o\n", key, p, #QS;
S := Scheme(P, QS);
Sing := SingularSubscheme(S);
printf "dim Sing(S) %o", Dimension(Sing);
if Dimension(Sing) ge 0 then printf ", degree %o, points over F_p %o", Degree(ReducedSubscheme(Sing)), #Points(Sing); end if;
printf "\n";
// symmetric matrices
function Sym(q)
  return Matrix(F, g, g, [[(i eq j select 2 else 1) * MonomialCoefficient(q, R.i * R.j) : j in [1..g]] : i in [1..g]]);
end function;
HS := [Sym(q) : q in QS];
// annihilator of Q_S inside Sym^2: vectors of upper-triangular coordinates
idx := [<i, j> : j in [i..g], i in [1..g]];
W := VectorSpace(F, #idx);
vec := func<H | W ! [H[t[1], t[2]] : t in idx]>;
SS := sub<W | [vec(H) : H in HS]>;
Ann := Basis(Kernel(Transpose(Matrix([vec(H) : H in HS]))));   // linear functionals vanishing on SS
// unknowns D_{ab}; build linear map D -> (ann(D^T H + H D))_{H, ann}
rows := [];
for a in [1..g] do for b in [1..g] do
  E := Matrix(F, g, g, [[(i eq a and j eq b) select 1 else 0 : j in [1..g]] : i in [1..g]]);
  r := [];
  for H in HS do
    T := vec(Transpose(E) * H + H * E);
    for f in Ann do Append(~r, InnerProduct(T, f)); end for;
  end for;
  Append(~rows, r);
end for; end for;
Lie := Kernel(Matrix(F, rows));
printf "dim L(Q_S) %o (scalars included)\n", Dimension(Lie);
Ds := [Matrix(F, g, g, Eltseq(b)) : b in Basis(Lie)];
for D in Ds do printf "  char poly factors %o\n", [<Degree(f[1]), f[2]> : f in Factorization(CharacteristicPolynomial(D))]; end for;
// generic element
Dg := &+[Random(F) * D : D in Ds];
printf "generic element: char poly factorisation degrees %o, nilpotent part rank %o\n", [<Degree(f[1]), f[2]> : f in Factorization(CharacteristicPolynomial(Dg))], Rank(Dg * 0);
// derived algebra dimension
br := sub<VectorSpace(F, g * g) | [Vector(Eltseq(A * B - B * A)) : A in Ds, B in Ds]>;
printf "dim [L, L] %o\n", Dimension(br);
quit;
