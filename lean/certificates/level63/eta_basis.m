// Run from any directory with magma -b eta_basis.m.
Q := Rationals();
Z := Integers();
N := 63;
D := [1,3,7,9,21,63];
weights := Vector(Q,[1,2,1,1,2,1]);
L := Matrix(Q,[[Q!(N*GCD(c,d)^2)/(24*GCD(c,N div c)*c*d) : d in D] : c in D]);
assert weights*L eq Vector(Q,[4 : d in D]);

function valParity(r)
    return [&+[Valuation(D[j],p)*r[j] : j in [1..6]] mod 2 : p in [3,7]];
end function;

function cuspOrders(r)
    return Eltseq(Vector(Q,r)*Transpose(L));
end function;

// Positive integral cusp orders exhaust the eligible eta quotients.
// The two characters are trivial on the stabilizers of all cusps.
found := [];
for a,b,c,d,e in [1..9] do
    f := 16-(a+2*b+c+d+2*e);
    if f lt 1 then continue; end if;
    rat := Eltseq(Vector(Q,[a,b,c,d,e,f])*Transpose(L^-1));
    if exists{x : x in rat | Denominator(x) ne 1} then continue; end if;
    r := [Z!x : x in rat];
    parity := valParity(r);
    if parity[1] eq parity[2] then Append(~found,r); end if;
end for;

exponents := [
    [-1,4,1,-1,0,1],
    [0,2,0,0,2,0],
    [1,0,-1,1,4,-1],
    [0,1,0,0,0,3],
    [0,0,0,3,1,0],
    [0,1,3,0,0,0],
    [3,0,0,0,1,0]
];
assert Seqset(found) eq Seqset(exponents);
for j in [1..7] do
    r := exponents[j];
    assert &+r eq 4;
    assert (&+[D[i]*r[i] : i in [1..6]]) mod 24 eq 0;
    assert (&+[(N div D[i])*r[i] : i in [1..6]]) mod 24 eq 0;
    assert Min(cuspOrders(r)) gt 0;
    p := j gt 3 select 1 else 0;
    assert valParity(r) eq [p,p];
end for;

H := [0,-1,3,3,-1,0];
R := [1,0,-1,-1,0,1];
summands := [[H[i]+k*R[i] : i in [1..6]] : k in [0..2]];
for r in summands do
    assert &+r eq 4;
    assert (&+[D[i]*r[i] : i in [1..6]]) mod 24 eq 0;
    assert (&+[(N div D[i])*r[i] : i in [1..6]]) mod 24 eq 0;
    assert valParity(r) eq [0,0];
    assert Min(cuspOrders(r)) eq 0;
    assert [D[i] : i in [1..6] | cuspOrders(r)[i] eq 0] eq [3,21];
end for;
assert cuspOrders(R) eq [2,0,-2,-2,0,2];

function sawtooth(x)
    return Denominator(x) eq 1 select Q!0 else x-Floor(x)-1/2;
end function;

function dedekind(h,k)
    return &+[Q|sawtooth(Q!j/k)*sawtooth(Q!(h*j)/k) : j in [1..k-1]];
end function;

function phaseAtCusp(a,c,r)
    // sigma = [a,0;c,a] for a=+-1. In diag(delta,1)*sigma = gamma*[A,B;0,D0],
    // the normalized cusp value has squared magnitude product D0^(-r_delta).
    // The phase receives one Dedekind multiplier and one eta translation per delta.
    phase := Q!0;
    modulusSquared := Q!1;
    for i in [1..6] do
        if r[i] eq 0 then continue; end if;
        delta := D[i];
        A := GCD(delta,c);
        D0 := delta div A;
        c0 := c div A;
        one,x,y := XGCD(D0,c0);
        assert one eq 1 and D0*x+c0*y eq 1;
        a0 := D0*a;
        d0 := x*a;
        B := y*a;
        assert a0*d0+y*c0 eq 1;
        phase +:= r[i]*((Q!(a0+d0))/(24*c0)-dedekind(d0,c0)/2-1/8
                       +(Q!(A*B))/(24*delta));
        modulusSquared *:= (Q!D0)^(-r[i]);
    end for;
    return phase-Floor(phase),modulusSquared;
end function;

for c in [3,21] do
    for a in [1,-1] do
        phase,modulusSquared := phaseAtCusp(a,c,R);
        assert modulusSquared eq 1;
        assert phase eq ((a eq 1) eq (c eq 3) select 2/3 else 1/3);
    end for;
end for;

bound := 65;
PS<q> := PowerSeriesRing(Q,3*bound+1);
function etaSeries(r)
    shift := (&+[D[i]*r[i] : i in [1..6]]) div 24;
    return q^shift * &*[
        (1-q^n)^(&+[r[i] : i in [1..6] | n mod D[i] eq 0])
        : n in [1..3*bound]] + O(q^(3*bound+1));
end function;

E := [etaSeries(r) : r in exponents];
U3 := &+[Coefficient(E[1],3*n)*q^n : n in [0..bound]];
S := &+[etaSeries(r) : r in summands];
forms := E[1..3] cat [U3,S] cat E[4..7];
rows := Matrix(Q,[[Coefficient(f,n) : n in [0..bound]] : f in forms]);

U,unit := UnitGroup(Integers(N));
Delta := sub<U | [(Integers(N)!u) @@ unit : u in [-1,37,59]]>;
assert #Delta eq 18;
assert &and[((Integers(N)!u) @@ unit in Delta) eq (KroneckerSymbol(21,u) eq 1) :
    u in [1..N] | GCD(u,N) eq 1];
chars := [c : c in Elements(FullDirichletGroup(N)) |
    &and[Evaluate(c,Integers()!unit(u)) eq 1 : u in Delta]];
assert #chars eq 2;
B := qExpansionBasis(CuspForms(chars,2),bound+1);
B0 := qExpansionBasis(CuspForms(Gamma0(N),2),bound+1);
assert #B eq 9 and #B0 eq 5;
basis := Matrix(Q,[[Coefficient(f,n) : n in [0..bound]] : f in B]);
baseBasis := Matrix(Q,[[Coefficient(f,n) : n in [0..bound]] : f in B0]);

T := Matrix(Q, [
    [0,0,1,1,2,1,-1,-4,-1],
    [0,1,0,0,-2,0,-1,0,1],
    [1,-1,-1,0,0,0,2,-2,0],
    [1,-1,1,-1,-2,-1,3,2,1],
    [1,0,1,0,0,0,0,-2,0],
    [0,0,0,0,0,0,1,0,-1],
    [0,1,0,0,0,0,0,0,0],
    [1,0,0,-1,0,-1,-3,0,3],
    [1,-3,0,5,0,-7,0,0,0]
]);
T0 := Matrix(Q, [
    [0,0,1,1,1],
    [0,1,0,0,-1],
    [1,-1,-1,0,0],
    [1,-1,1,-1,-1],
    [1,0,1,0,0]
]);
assert rows eq T*basis and Determinant(T) eq 288;
assert RowSubmatrix(rows,1,5) eq T0*baseBasis and Determinant(T0) eq 3;
assert Submatrix(baseBasis,1,2,5,5) eq
    DiagonalMatrix(Q,[1,1,1,1,2]);
print "Seven eta cusp quotients, one U_3 translate, and one eta sum give the canonical basis.";
print "Exact basis changes verified through q^65, with determinants 288 upstairs and 3 downstairs.";

// A second basis uses only the seven individual eta quotients and two filters.
// Translation by 1/3 normalizes the level. The residue projectors are discrete
// Fourier averages of its powers, so both filtered series are cusp forms.
projection := [ &+[Coefficient(E[1],n)*q^n : n in [0..bound] | n mod 3 eq r]
                : r in [0,1] ];
filtered := E[1..3] cat projection cat E[4..7];
filteredRows := Matrix(Q,[[Coefficient(f,n) : n in [0..bound]] : f in filtered]);
P := Matrix(Q, [
    [0,0,1,1,2,1,-1,-4,-1],
    [0,1,0,0,-2,0,-1,0,1],
    [1,-1,-1,0,0,0,2,-2,0],
    [0,0,1,0,0,0,0,0,0],
    [0,0,0,1,0,1,0,-4,0],
    [0,0,0,0,0,0,1,0,-1],
    [0,1,0,0,0,0,0,0,0],
    [1,0,0,-1,0,-1,-3,0,3],
    [1,-3,0,5,0,-7,0,0,0]
]);
P0 := Matrix(Q, [
    [0,0,1,1,1],
    [0,1,0,0,-1],
    [1,-1,-1,0,0],
    [0,0,1,0,0],
    [0,0,0,1,0]
]);
assert filteredRows eq P*basis and Determinant(P) eq -96;
assert RowSubmatrix(filteredRows,1,5) eq P0*baseBasis and Determinant(P0) eq -1;
print "The simpler basis uses the n = 0 and n = 1 mod 3 projections of the first eta quotient.";
print "Its changes of basis through q^65 have determinants -96 upstairs and -1 downstairs.";

// The pure Hecke orbit cannot replace both supplementary basis forms.
M0 := CuspForms(Gamma0(N),2);
raw := Matrix(Q,[[Coefficient(qExpansion(f,bound+1),n) : n in [0..bound]] : f in Basis(M0)]);
vectors := RowSubmatrix(rows,1,4);
rawCoords := [];
for i in [1..4] do
    ok,t := IsConsistent(raw,vectors[i]);
    assert ok;
    Append(~rawCoords,t);
end for;
V := sub<VectorSpace(Q,5) | rawCoords>;
assert Dimension(V) eq 4;
for n in [1..16] do
    A := ChangeRing(HeckeOperator(M0,n),Q);
    assert &and[(v*A) in V : v in rawCoords];
end for;
for d in [7,9,63] do
    A := ChangeRing(AtkinLehnerOperator(M0,d),Q);
    assert &and[(v*A) in V : v in rawCoords];
end for;
print "The eta cusp quotients and U_3 generate a four-dimensional T_n-invariant base subspace.";
