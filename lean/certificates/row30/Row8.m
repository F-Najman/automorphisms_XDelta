// Run from the repository's code directory with Magma.
// Rational canonical quadrics for Table 1, zero-based row 8.
load "lib.m";
N := 30;
Delta := SubgroupList(N, [19,11]);
mu := MuDelta(N,Delta);
prec := Ceiling(4*mu/12) + 32;
M, Bq := QBasis(N,Delta,prec);
K := Rationals();
Q, R := Relations(Bq, 2, K);
assert #Bq eq 5 and #Q eq 3;
printf "mu=%o, precision=%o, dimension=%o\n", mu,prec,#Bq;
Q;
// Candidate eta basis. Divisors are 1,2,3,5,6,10,15,30.
// Rows 4 and 5 have order zero only at denominator 15, and rows
// 6 and 7 only at infinity. Compare their differences with the q-basis.
dd := Divisors(N);
W0 := Matrix(K,8,8,[K!(N*GCD(c,d)^2)/(c*d) : c,d in dd]);
pw := PowerSeriesRing(K,prec);
qq := pw.1;
P := [ &*[pw| 1-qq^(n*d) : n in [1..((prec-1) div d)]] : d in dd ];
exps := [
 [3,-1,-1,-1,1,1,3,-1],
 [1,1,0,0,0,0,1,1],
 [-1,3,1,1,-1,-1,-1,3],
 [5,-2,-1,1,1,0,-1,1],
 [-1,1,1,7,0,-3,-3,2],
 [1,-1,0,-3,1,7,2,-3],
 [-2,5,1,0,-1,1,1,-1]
];
fs := [];
for i in [1..#exps] do
 e := exps[i];
 assert &+e eq 4;
 o := Vector(K,e)*W0/24;
 assert &and[Denominator(t) eq 1 and t ge 0 : t in Eltseq(o)];
 zeros := {j : j in [1..8] | o[j] eq 0};
 if i le 3 then assert IsEmpty(zeros);
 elif i le 5 then assert zeros eq {7};
 else assert zeros eq {8}; end if;
 sq := &*[Integers() | dd[a] : a in [1..8] | IsOdd(e[a])];
 if i le 3 then assert IsSquare(sq); else assert IsSquare(5*sq); end if;
 Append(~fs, qq^(Integers()!o[8])*&*[P[a]^e[a] : a in [1..8]]);
end for;
ff := [fs[1],fs[2],fs[3],fs[4]-fs[5],fs[6]-fs[7]];
basisrows := Matrix(K,[[K!Coefficient(b,t) : t in [0..prec-1]] : b in Bq]);
etarows := Matrix(K,[[K!Coefficient(b,t) : t in [0..prec-1]] : b in ff]);
assert Rank(etarows) eq 5;
change := Solution(etarows,basisrows);
assert Determinant(change) ne 0 and change*etarows eq basisrows;
print "Echelon forms from the 5 eta combinations",change;
C := Scheme(ProjectiveSpace(R),Q);
assert Dimension(C) eq 1 and IsNonsingular(C);
printf "smooth intersection, genus %o\n", Genus(Curve(C));
T<a,b,c> := PolynomialRing(K,3);
hs := [Matrix(K,5,5,[K!Derivative(Derivative(q,i),j) : i,j in [1..5]]) : q in Q];
F := Determinant(&+[T.i * ChangeRing(hs[i],T) : i in [1..3]]);
// Determine the discriminant without relying on the factor ordering.
q1 := a-b+c;
q2 := a^2+a*b+3*a*c-b^2-b*c+c^2;
q3 := 3*a^2+2*a*b+a*c+b^2+b*c;
assert F eq Determinant(hs[1])/3*q1*q2*q3;
print "Discriminant factors over Q",q1,q2,q3;
v := Matrix(K,3,3,[K!Derivative(Derivative(q3,i),j) : i,j in [1..3]]);
assert Rank(v) eq 3;
// The other conic splits over the real quadratic field.
K5<t> := QuadraticField(5);
x := (1+t)/2;
y := (1-t)/2;
U := Matrix(K5,3,3,[1,-1,1,1,x,1+x,1,y,1+y]);
T5<A,B,C> := PolynomialRing(K5,3);
assert Evaluate(q2,[A,B,C]) eq (A+x*B+(1+x)*C)*(A+y*B+(1+y)*C);
assert Determinant(U) ne 0;
W := Transpose(U^-1)*ChangeRing(v,K5)*U^-1;
print "Smooth conic matrix in line coordinates",W;
assert &and[w ne 0 : w in Eltseq(W)];
invs := [W[i,j]^2/(W[i,i]*W[j,j]) : i in [1..3],j in [1..3]|i lt j];
assert invs eq [125/128,125/128,49/64];
print "Normalized pair invariants",invs;
// A projectivity acting trivially on the net may be rescaled to
// preserve every form. It must commute with these two matrices.
h,h2,h3 := Explode(hs);
assert Determinant(h) ne 0;
D := h^-1*h2; E := h^-1*h3;
bas := Basis(MatrixAlgebra(K,5));
lin := Matrix(K,[ Eltseq(X*D-D*X) cat Eltseq(X*E-E*X) : X in bas ]);
assert Rank(lin) eq 21;
printf "Joint commutant dimension %o\n", Dimension(Kernel(lin));
for z in Basis(Kernel(lin)) do
 X := Matrix(K,5,5,Eltseq(z));
 assert Transpose(X)*h eq h*X;
end for;
print "Every member is self-adjoint for H1.";
gens := [Matrix(K,5,5,Eltseq(z)) : z in Basis(Kernel(lin))];
Z := 3*gens[2];
if Degree(MinimalPolynomial(Z)) ne 4 or not IsSquarefree(MinimalPolynomial(Z)) then
 Z := 3*gens[4];
end if;
assert Degree(MinimalPolynomial(Z)) eq 4 and IsSquarefree(MinimalPolynomial(Z));
print "Generator",Z;
print "Minimal polynomial factors",Factorization(MinimalPolynomial(Z));
print "All checks passed.";
quit;
