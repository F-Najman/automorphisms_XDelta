// Run from this directory with magma -b geometric_upper.m.
load "verify.m";

if not assigned upperCharacteristic then
    upperCharacteristic := 0;
end if;
assert upperCharacteristic in [0,127];
if upperCharacteristic eq 0 then
    F := K;
    X := C;
    coordinateRing := S;
    matrices := A;
    words := autos;
    subgroup := G;
else
    F := GF(127^2);
    coordinateRing := PolynomialRing(F,9);
    X := Curve(ProjectiveSpace(coordinateRing),[coordinateRing!q : q in quadrics]);
    root := Roots(PolynomialRing(F)!(t^8-3*t^7+4*t^6-3*t^5+3*t^4-3*t^3+4*t^2-3*t+1))[1][1];
    matrices := ExceptionalGenerators(F,root);
    words := [IdentityMatrix(F,9)];
    i := 1;
    while i le #words do
        for a in matrices do
            h := canonical(words[i]*a);
            if h notin words then
                Append(~words,h);
            end if;
        end for;
        assert #words le 96;
        i +:= 1;
    end while;
    assert #words eq 96;
    subgroup := sub<Sym(96) | [
        Sym(96)![Index(words,canonical(w*a)) : w in words] : a in matrices
    ]>;
    assert #subgroup eq 96;
end if;

assert Dimension(X) eq 1 and Degree(X) eq 16;
assert IsIrreducible(X) and IsReduced(X) and IsAbsolutelyIrreducible(X);
// Equality of the normalization genus and arithmetic genus certifies smoothness.
assert Genus(X) eq 9 and ArithmeticGenus(X) eq 9;

// Two degree-six sections whose ratio generates the invariant field.
fnum,fden := Explode([
    R.1^6 + 12*R.2^6 + 356*R.2^3*R.3^3 - 396*R.3^6 - 2850*R.3^3*R.4^3 + 
        9020*R.4^6 - 30486*R.4^3*R.5^3 + 42102*R.5^6 - 211104*R.5^5*R.7 + 
        571401*R.5^3*R.6^3 - 2647572*R.5^2*R.6^3*R.7 + 3680726*R.6^6 - 
        8060358*R.6^3*R.7^3 - 4120472697/16*R.6^2*R.8^4 - 
        50988777*R.6*R.7^3*R.8^2 - 531874673/2*R.6*R.7^2*R.8^2*R.9 + 
        30152702959/16*R.6*R.7*R.8^2*R.9^2 + 5072375015/8*R.6*R.8^5 - 
        6303111457/4*R.6*R.8^2*R.9^3 - 25408299*R.7^6 + 453195333/4*R.7^5*R.9 - 
        297775415*R.7^4*R.9^2 + 2453503461/16*R.7^3*R.8^3 + 
        4084454041/4*R.7^3*R.9^3 - 1569293601/8*R.7^2*R.8^3*R.9 - 
        3280271286*R.7^2*R.9^4 - 23970305125/16*R.7*R.8^3*R.9^2 + 
        15263290057/4*R.7*R.9^5 - 948240103/2*R.8^6 + 15593980451/8*R.8^3*R.9^3 
        - 5813309399/4*R.9^6,
    R.1^3*R.2^3 - 3*R.2^6 - 3*R.2^3*R.3^3 - 10*R.3^6 + 6*R.3^3*R.4^3 + 147*R.4^6
        - 658*R.4^3*R.5^3 + 726*R.5^6 - 3372*R.5^5*R.7 + 8963*R.5^3*R.6^3 - 
        39267*R.5^2*R.6^3*R.7 + 46017*R.6^6 - 81057*R.6^3*R.7^3 - 
        51549165/16*R.6^2*R.8^4 - 735873*R.6*R.7^3*R.8^2 - 
        13755699/4*R.6*R.7^2*R.8^2*R.9 + 377310071/16*R.6*R.7*R.8^2*R.9^2 + 
        63458595/8*R.6*R.8^5 - 19694764*R.6*R.8^2*R.9^3 - 353064*R.7^6 + 
        1564485*R.7^5*R.9 - 16278821/4*R.7^4*R.9^2 + 31568093/16*R.7^3*R.8^3 + 
        57481087/4*R.7^3*R.9^3 - 17654165/8*R.7^2*R.8^3*R.9 - 
        87348603/2*R.7^2*R.9^4 - 300624117/16*R.7*R.8^3*R.9^2 + 
        98780591/2*R.7*R.9^5 - 11863707/2*R.8^6 + 194996463/8*R.8^3*R.9^3 - 
        74041211/4*R.9^6
]);
assert IsHomogeneous(fnum) and IsHomogeneous(fden) and TotalDegree(fnum) eq 6 and
    TotalDegree(fden) eq 6;
BR := [PowerSeriesRing(Q)!b : b in B];
assert Valuation(Evaluate(fnum,BR)) eq 6 and Valuation(Evaluate(fden,BR)) eq 9;
quadricsF := [coordinateRing!q : q in quadrics];
I := Ideal(quadricsF);
gb := GroebnerBasis(I);
if upperCharacteristic eq 127 then
    // A point of Jacobian rank below seven would annihilate every compressed
    // 7-by-7 determinant. The cone defined by these four and the quadrics
    // is zero-dimensional, so it contains no projective point.
    SetSeed(1987);
    jac := Matrix([[Derivative(q,i) : i in [1..9]] : q in quadricsF]);
    minors := [];
    for k in [1..4] do
        left := ChangeRing(RandomMatrix(F,7,21),coordinateRing);
        right := ChangeRing(RandomMatrix(F,9,7),coordinateRing);
        Append(~minors,NormalForm(Determinant(left*jac*right),gb));
    end for;
    assert Dimension(Ideal(quadricsF cat minors)) eq 0;
end if;
irrelevant := Ideal([coordinateRing.i : i in [1..9]]);
saturated := GroebnerBasis(Saturation(I,irrelevant));
assert &and[TotalDegree(f) ge 2 : f in saturated];
invariantSections := [coordinateRing!fnum,coordinateRing!fden];
fnum,fden := Explode(invariantSections);
dn := NormalForm(fnum,gb);
dd := NormalForm(fden,gb);
assert dn ne 0;
for a in matrices do
    assert Determinant(a) ne 0;
    coords := [&+[coordinateRing.i*a[i,j] : i in [1..9]] : j in [1..9]];
    assert &and[NormalForm(Evaluate(q,coords),gb) eq 0 : q in quadricsF];
    an := NormalForm(Evaluate(fnum,coords),gb);
    ad := NormalForm(Evaluate(fden,coords),gb);
    lambda := MonomialCoefficient(an,LeadingMonomial(dn))/LeadingCoefficient(dn);
    assert lambda ne 0 and an eq lambda*dn and ad eq lambda*dd;
end for;

classes := Classes(subgroup);
// Compute the geometric fixed loci by restricting the quadrics to
// each eigenspace. Irreducible eigenvalue factors account for conjugates.
classdata := [];
branch := [];
for cc in classes do
    o,k,g := Explode(cc);
    if o eq 1 then continue; end if;
    a := words[1^g];
    nfix := 0;
    vals := {};
    for pp in Factorization(CharacteristicPolynomial(a)) do
        h := pp[1];
        e := Degree(h);
        if e eq 1 then
            E := F;
            l := -Coefficient(h,0);
        else
            E<l> := ext<F|h>;
        end if;
        U := Nullspace(ChangeRing(a,E)-l*IdentityMatrix(E,9));
        RU := PolynomialRing(E,Dimension(U));
        VU := Basis(U);
        coords := [&+[RU.i*VU[i][j] : i in [1..#VU]] : j in [1..9]];
        polys := [Evaluate(q,coords) : q in quadrics];
        fixed := Scheme(ProjectiveSpace(RU),polys);
        if not IsEmpty(fixed) then
            assert Dimension(fixed) eq 0;
            nfix +:= e*Degree(fixed);
            irr := Ideal([RU.i : i in [1..Rank(RU)]]);
            fi := GroebnerBasis(Saturation(Ideal(polys),irr));
            fa := NormalForm(Evaluate(fnum,coords),fi);
            fb := NormalForm(Evaluate(fden,coords),fi);
            assert fa ne 0 or fb ne 0;
            if fb eq 0 then
                Include(~vals,<F!1,F!0>);
            else
                c := MonomialCoefficient(fa,LeadingMonomial(fb))/LeadingCoefficient(fb);
                assert fa eq c*fb;
                ok,v := IsCoercible(F,c);
                assert ok;
                Include(~vals,<v,F!1>);
            end if;
        end if;
    end for;
    if nfix gt 0 then
        assert #vals eq 1;
        v := Rep(vals);
        Append(~branch,<o,k,v[1],v[2]>);
    end if;
    Append(~classdata,<o,k,nfix>);
end for;

assert Multiset(classdata) eq {*
    <2,1,0>, <2,6,8>, <2,12,4>, <2,12,4>, <3,8,8>,
    <4,2,0>, <4,6,0>, <6,8,0>, <8,12,0>, <8,12,0>, <12,8,0>, <12,8,0>
*};
assert #branch eq 4;
assert <3,8,F!1,F!0> in branch and <2,6,F!20,F!1> in branch;
pair := [v[3] : v in branch | v[1] eq 2 and v[2] eq 12 and v[4] eq 1];
assert #pair eq 2 and pair[1] ne pair[2];
u := PolynomialRing(F).1;
assert (u-pair[1])*(u-pair[2]) eq u^2+12*u+144;
assert &and[v ne 20 : v in pair];
lambda := (pair[1]-20)/(pair[2]-20);
j := 256*(1-lambda+lambda^2)^3 / (lambda^2*(1-lambda)^2);
expectedJ := F!(-2725888)/64827;
assert j eq expectedJ;
if upperCharacteristic eq 127 then
    assert j eq 72;
end if;

load "branch_squares.m";
load "septic_obstruction.m";
print "Smooth genus-nine model, geometric signature (0; 2,2,2,3) and quotient j verified.";
printf "j in characteristic %o equals %o.\n", upperCharacteristic, j;
