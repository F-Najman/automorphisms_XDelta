// Run from code/. The first three forms have trivial diamond character.
// The two additional forms are the rational echelon basis of the other eigenspace.
load "lib.m";
N := 33;
Delta := SubgroupList(N,[29]);
mu:=MuDelta(N,Delta);
prec:=110;
assert mu eq 96;
K:=Rationals();
A:=CuspForms([c:c in CharsTrivialOn(N, Delta)|Order(c) eq 2],2);
Aq:=qExpansionBasis(A,prec);
printf "anti %o\n",[[Coefficient(f,i): i in [0..prec-1]]:f in Aq];
PW<qq>:=PowerSeriesRing(K,prec);
P:=[&*[PW|1-qq^(i*d) : i in [1..((prec-1) div d)]]: d in Divisors(N)];
V:=[PW|qq*P[1]^2*P[3]^2,qq^2*&*P,qq^3*P[2]^2*P[4]^2] cat [PW|f:f in Aq];
printf "coords %o\n",[[Coefficient(f,i):i in [0..5]]:f in V];
Q,R:=Relations(V,2,K); assert #Q eq 3; Q;
T<a,b,c>:=PolynomialRing(K,3);
hs:=[Matrix(K,5,5,[K!Derivative(Derivative(q,i),j):i,j in [1..5]]) : q in Q];hs;
F:=Determinant(&+[T.i*ChangeRing(hs[i],T):i in [1..3]]);
Factorization(F);
quit;
