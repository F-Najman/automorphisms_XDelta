// Run in this directory with magma -b verify.m.
load "generators.m";
Q := Rationals();
U,m := UnitGroup(Integers(63));
Delta := sub<U | [(Integers(63)!i) @@ m : i in [-1,37,59]]>;
chars := [c : c in Elements(FullDirichletGroup(63)) |
    &and[Evaluate(c,Integers()!m(u)) eq 1 : u in Delta]];
chi := [c : c in chars | Order(c) eq 2][1];
M := CuspForms(chars,2);
prec := 200;
B := qExpansionBasis(M,prec);
g := #B;
assert g eq 9;
// The index is 192. The weight-four Sturm bound is 64.
assert (63*(1+1/Q!3)*(1+1/Q!7)*#U/#Delta) eq 192;
R := PolynomialRing(Q,g);
mons := MonomialsOfDegree(R,2);
T := Matrix(Q,[[Coefficient(Evaluate(v,B),i): i in [0..prec-1]] : v in mons]);
quadrics := [&+[v[i]*mons[i] : i in [1..#mons]] : v in Basis(Kernel(T))];
assert #quadrics eq 21;
C := Curve(ProjectiveSpace(R),quadrics);
assert Dimension(C) eq 1 and Degree(C) eq 16;
P<t> := PolynomialRing(Q);
K<z> := NumberField(t^8-3*t^7+4*t^6-3*t^5+3*t^4-3*t^3+4*t^2-3*t+1);
A := ExceptionalGenerators(K,z);
S := PolynomialRing(K,g);
V := VectorSpace(K,#mons);
function coefficients(f)
    return V![MonomialCoefficient(f,S!v) : v in mons];
end function;
span := sub<V | [coefficients(S!f) : f in quadrics]>;
for a in A do
    assert Determinant(a) ne 0;
    images := [&+[S.i*a[i,j] : i in [1..g]] : j in [1..g]];
    assert &and[coefficients(Evaluate(S!f,images)) in span : f in quadrics];
end for;
function canonical(a)
    return a/[v : v in Eltseq(a) | v ne 0][1];
end function;
autos := [IdentityMatrix(K,g)];
i := 1;
while i le #autos do
    for a in A do
        h := canonical(autos[i]*a);
        if h notin autos then Append(~autos,h); end if;
    end for;
    assert #autos le 96;
    i +:= 1;
end while;
assert #autos eq 96;
print "96 distinct projective transformations in characteristic zero preserve the full canonical net.";

// Compute the actual diamond matrix from the two character eigenspaces.
Fourier := Matrix(Q,[[Coefficient(b,n):n in [1..prec-1]] : b in B]);
function coords(f)
    b := qExpansion(f,prec);
    ok,v := IsConsistent(Fourier,Vector(Q,[Coefficient(b,n):n in [1..prec-1]]));
    assert ok;
    return Eltseq(v);
end function;
plus := Basis(CuspForms(Gamma0(63),2));
minus := Basis(CuspForms(chi,2));
assert #plus eq 5 and #minus eq 4;
T := Matrix([coords(f) : f in plus] cat [coords(f) : f in minus]);
signs := DiagonalMatrix(Q,[1 : f in plus] cat [-1 : f in minus]);
delta := canonical(ChangeRing(Transpose(T^-1*signs*T),K));
assert delta in autos and delta ne autos[1] and canonical(delta^2) eq autos[1];
assert &and[canonical(delta*a) eq canonical(a*delta) : a in A];
function perm(a)
    return Sym(96)![Index(autos,canonical(x*a)):x in autos];
end function;
G := sub<Sym(96) | [perm(a):a in A]>;
assert #G eq 96;
H := quo<G | perm(delta)>;
assert IsIsomorphic(H,DirectProduct(Sym(4),CyclicGroup(GrpPerm,2)));
print "The diamond is central in the generated group and its quotient is S4 x C2.";

// The second generator moves the cusp at infinity outside the maximal abelian field.
// The canonical q-expansion basis is echelon and its first coefficient row is (1,0,...,0).
assert [Coefficient(b,1): b in B] eq [1,0,0,0,0,0,0,0,0];
ratio := A[2][1,2]/A[2][1,1];
f := MinimalPolynomial(ratio);
assert f eq t^4 + 16/291*t^3 + 83/291*t^2 + 28/2619*t + 49/7857;
Gal := GaloisGroup(f);
assert Degree(f) eq 4 and #Gal eq 8 and not IsAbelian(Gal);
print "The image of infinity has a coordinate ratio whose normal closure is nonabelian.";
