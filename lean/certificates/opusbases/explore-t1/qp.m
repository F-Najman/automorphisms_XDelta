// Q_P = {q in Q : q singular at P} for points P of the canonical curve, and the span of the Q_P.
// If the span is a proper subspace Q_S, it is Aut-invariant (it is defined intrinsically) and
// cuts out a surface S containing C; we print its Hilbert polynomial.
// usage: magma -b key:=r27 [npts:=30] qp.m
SetColumns(0);
SetMemoryLimit(24*10^9);
if not assigned npts then npts := 30; elif Type(npts) eq MonStgElt then npts := StringToInteger(npts); end if;
g, Nlev, modcount, Quads := eval (Read("model_" cat key cat ".m") cat " return g, Nlev, modcount, Quads;");
L := LCM(Nlev, 24);
p := L + 1;
while not IsPrime(p) do p +:= L; end while;
F := GF(p);
P := ProjectiveSpace(F, g - 1);
R := CoordinateRing(P);
Q := [R ! q : q in Quads];
C := Curve(P, Q);
pts := [];
SetSeed(1);
tries := 0;
while #pts lt npts and tries lt 400 do
  tries +:= 1;
  h := &+[Random(F) * R.i : i in [1..g]];
  Z := Scheme(P, Q cat [h]);
  for pt in Points(Z) do
    v := Eltseq(pt);
    if not v in pts then Append(~pts, v); end if;
  end for;
end while;
printf "KEY %o p %o points %o (tries %o)\n", key, p, #pts, tries;
nQ := #Q;
// gradient matrix: rows = quadrics, columns = partial derivatives at v
function QP(v)
  M := Matrix(F, nQ, g, [[Evaluate(Derivative(q, i), v) : i in [1..g]] : q in Q]);
  return Kernel(M);   // row space of coefficient vectors c with sum c_i grad q_i (v) = 0
end function;
V := VectorSpace(F, nQ);
span := sub<V | >;
dims := [];
for v in pts do
  K := QP(v);
  Append(~dims, Dimension(K));
  span := span + K;
end for;
printf "dim Q_P at the points: %o\n", dims;
printf "dim span of Q_P: %o of %o\n", Dimension(span), nQ;
if Dimension(span) lt nQ then
  QS := [&+[b[i] * Q[i] : i in [1..nQ]] : b in Basis(span)];
  I := ideal<R | QS>;
  printf "Hilbert polynomial of Q_S: %o\n", HilbertPolynomial(I);
  S := Scheme(P, QS);
  printf "dim S %o\n", Dimension(S);
end if;
quit;
